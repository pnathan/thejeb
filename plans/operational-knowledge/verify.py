"""Check the merged dispatch graph and the local Lean evidence, from any directory."""

import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def table(name, key="id"):
    with (HERE / name).open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE))
    index = {r[key]: r for r in rows}
    assert len(index) == len(rows) and all(None not in r and None not in r.values() for r in rows), name
    return index


def audits(run):
    reports = {}
    if run:
        subprocess.run(["lake", "build"], cwd=ROOT / "lean", check=True)
    for suffix in ("", "R02", "Next", "R21", "R22", "R23", "TaskData", "Operators", "R39", "Contexts", "Operators2", "Prediction", "Sufficiency", "Channels", "Shared", "Thresholds", "LowDegree"):
        source = HERE / (f"{suffix}.lean" if suffix in {"R22", "R23", "TaskData"} else f"Audit{suffix}.lean")
        output = HERE / ("declarations" + ("-" if suffix else "") + suffix + ".txt")
        text = output.read_text()
        if run:
            result = subprocess.check_output(["lake", "env", "lean", source], cwd=ROOT / "lean")
            assert result.decode() == text, f"Changed Lean output in {source.name}"
        names = re.findall(r"^#print axioms (\S+)", source.read_text(), re.M)
        found = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", text, re.M)
        assert names == [n for n, _ in found], source
        for n, axioms in found:
            assert n not in reports, n
            reports[n] = set(axioms.replace(",", "").split())
            assert reports[n] <= {"propext", "Classical.choice", "Quot.sound"}, n
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="Rebuild and reproduce all reports")
    opts = parser.parse_args()
    reports = audits(opts.lean)
    fixed, queue, checked = map(table, ("obligations.tsv", "proof-queue.tsv", "checked.tsv"))
    claims = table("source-claims.tsv", "item_id")
    assert fixed.keys() <= queue.keys() and checked.keys() <= queue.keys()
    deps = {}
    for i, row in queue.items():
        if i in fixed:
            assert row["original_dependencies"] == fixed[i]["dependencies"], i
            assert all(row[k] == v for k, v in fixed[i].items() if k != "dependencies"), i
        else:
            assert i.startswith(("R02.", "OD.", "V.")) and set(row["sources"].split()) <= claims.keys(), i
        deps[i] = set(row["dependencies"].split()) - {"-"}
        assert deps[i] <= queue.keys(), i
        missing = deps[i] - checked.keys()
        assert set(row["waiting_on"].split()) == missing, i
        if i not in checked:
            assert row["status"] == ("waiting" if missing else "unblocked"), i
            continue
        record = checked[i]
        assert not missing and row["status"] == "checked", i
        assert record["file"] == row["actual_file"] and record["declarations"] == row["declarations"], i
        digest = hashlib.sha256((ROOT / record["file"]).read_bytes()).hexdigest()
        assert digest == record["file_sha256"], i
        names = record["declarations"].split()
        assert names and set(names) <= reports.keys(), i
        observed = set().union(*(reports[n] for n in names))
        assert observed == set(record["axiom_union"].split()) - {"none"}, i
    # Each operator and Vigneaux audit entry must appear in the queue.
    used = {n for r in checked.values() for n in r["declarations"].split()}
    for n in reports:
        if n.startswith(("STE.Operational.Task", "STE.Operational.R21.",
                         "STE.Operational.R22.", "STE.Operational.R23.")):
            assert n in used, n
    manifests = {}
    for path in (ROOT / "sources/operational-knowledge").glob("*/source.json"):
        record = json.loads(path.read_text())
        manifests[record["work"]] = record
    for key, claim in claims.items():
        if not key.endswith(".comparison") and not key.startswith("R21.v4."):
            continue
        src = manifests[claim["work"]]
        assert src["sha256"] == claim["asset_sha256"], key
        consumers = {i for i, r in queue.items() if key in r["sources"].split()}
        assert consumers and consumers == set(claim["consumer_ids"].split()), key
    done = set()
    while len(done) < len(queue):
        ready = {i for i, ds in deps.items() if ds <= done} - done
        assert ready, f"Dependency cycle among {queue.keys() - done}"
        done |= ready
    print(f"{len(checked)}/{len(queue)} cards checked, {len(reports)} audited declarations")
    print("Unblocked", *(i for i, r in queue.items() if r["status"] == "unblocked"))


if __name__ == "__main__":
    main()
