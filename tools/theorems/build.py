"""Generate the STE theorem directory and its self-contained dependency browser."""
import argparse
from collections import Counter, defaultdict
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LEAN = ROOT / "lean"
PLAN = ROOT / "plans/operational-knowledge"
OUT = ROOT / "build/theorems"


def inputs():
    # Other writers can finish proofs while a local build is running. Never
    # pair an old .olean with the hash (or commit URL) of a newer source.
    paths = [*LEAN.glob("*.lean"), *(LEAN / "Ste").rglob("*.lean"),
             LEAN / "lean-toolchain", LEAN / "lakefile.toml", LEAN / "lake-manifest.json",
             PLAN / "proof-queue.tsv", *PLAN.glob("declarations*.txt"),
             HERE / "Extract.lean", HERE / "viewer.html"]
    return (subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT),
            {path: hashlib.sha256(path.read_bytes()).digest() for path in paths})


def extract():
    subprocess.run(["lake", "build"], cwd=LEAN, check=True)
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "lean.jsonl"
        subprocess.run(["lake", "env", "lean", HERE / "Extract.lean"], cwd=LEAN,
                       env=dict(os.environ, STE_INDEX=str(path)), check=True)
        return path.read_text()


def records(raw):
    modules, decls = set(), {}
    for line in raw.splitlines():
        row = json.loads(line)
        if "imported" in row:
            modules.add(row["imported"])
            continue
        name = row["id"]
        mod = row.pop("module")
        for field in ("body", "statement", "axioms"):
            row[field] = sorted(set(row[field]))
        if name in decls:
            # Equation and congruence lemmas can be emitted by more than one module.
            if row != {k: v for k, v in decls[name].items() if k != "modules"}:
                raise ValueError(f"Conflicting declarations for {name}")
            decls[name]["modules"].append(mod)
        else:
            decls[name] = dict(row, modules=[mod])
    files = {m: 'lean/' + m.replace('.', '/') + '.lean' for m in sorted(modules)}
    tracked = set(subprocess.check_output(["git", "ls-files", "lean/*.lean"],
                                           cwd=ROOT, text=True).splitlines())
    if tracked - set(files.values()):
        raise ValueError(f"Missing imports: {sorted(tracked - set(files.values()))}")
    known = set(decls)
    for row in decls.values():
        row["modules"].sort()
        missing = set(row["body"] + row["statement"]) - known
        if missing:
            raise ValueError(f"Unresolved project references from {row['id']}: {missing}")
        if row["line"] and row["end"] < row["line"]:
            raise ValueError(f"Bad location for {row['id']}")
    return files, dict(sorted(decls.items()))


def enrich(raw):
    files, nodes = records(raw)
    with (PLAN / 'proof-queue.tsv').open() as f:
        queue = list(csv.DictReader(f, delimiter='\t', quoting=csv.QUOTE_NONE))
    cards = {}
    for row in queue:
        key = row['id']
        cards[key] = {k: row[k] for k in ("goal", "status", "sources")}
        cards[key]["requires"] = [x for x in row["dependencies"].split() if x != "-"]
        cards[key]["declarations"] = row["declarations"].split()
        if row['status'] == 'checked' and not cards[key]['declarations']:
            raise ValueError(f"Missing evidence on {key}")
        for name in cards[key]["declarations"]:
            if name not in nodes:
                raise ValueError(f"Unknown Lean declaration on {key}: {name}")
            nodes[name].setdefault("cards", []).append(key)
    seen = set()
    for path in sorted(PLAN.glob("declarations*.txt")):
        for name in re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:)", path.read_text(), re.M):
            if name not in nodes:
                raise ValueError(f"Unknown Lean declaration in {path.name}: {name}")
            nodes[name]["report"] = path.name
            seen.add(name)
    missing = {n for card in cards.values() for n in card["declarations"]} - seen
    if missing:
        raise ValueError(f"Missing reports for {sorted(missing)}")
    print(f"{len(files)} modules · {len(nodes)} declarations · {len(seen)} in focused audits")
    # Use the checkout itself, including the synthesized merge commit on PRs.
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    base = f"https://github.com/pnathan/thejeb/blob/{revision}/"
    return dict(base=base, files=files, sha256={m: hashlib.sha256((ROOT / f).read_bytes()).hexdigest()
                for m, f in files.items()}, cards=cards, nodes=list(nodes.values()))


def markdown(data):
    files, rows = data["files"], data["nodes"]
    thms = {r["id"]: r for r in rows if r["kind"] == "theorem"}
    located = {n for n, r in thms.items() if r["line"]}
    by_module = defaultdict(list)
    deps = {}
    for n in located:
        by_module[thms[n]["modules"][0]].append(n)
        deps[n] = located.intersection(thms[n]["body"])
    users = Counter(d for ds in deps.values() for d in ds)
    print(f"{len(located)} located theorems · {sum(users.values())} direct proof links")
    intro = f"""# STE theorem index

[Interactive graph](index.html) · [Graph data](theorems.json) · [Proof queue]({data['base']}plans/operational-knowledge/Queue.md) · [Rebuild and check]({data['base']}tools/theorems/README.md)

Open the downloaded HTML locally. Search by name, type, module, proof card or source ID. Follow a proof in either direction, inspect its statement and axioms, or export the complete graph as JSON.

Across **{len(files)} modules**, Lean records **{len(thms):,} distinct theorem constants**. The directory below includes **{len(located):,} with source locations**, including {sum(thms[n]['private'] for n in located)} private results and proposition-valued field projections. The graph also includes {len(thms)-len(located):,} unlocated theorems (such as generated equations and helper proofs) and {len(rows)-len(thms):,} other project declarations.

**Uses** counts direct references in a proof body to other listed theorems. **Used by** reverses those {sum(users.values()):,} links. A zero can still mean a proof uses definitions, generated helpers or Mathlib. The graph keeps type references and planning prerequisites separate. A field projection retrieves a hypothesis from a structure. It does not establish the hypothesis for arbitrary inputs.

Try `conditional_info_bridge` in Synthesis. Its proof uses `information_bridge` and `entropy_slack`. Follow the latter to see where Shannon entropy enters, or go forward to `scope_info_bridge` for the additional overlap and gluing conditions.

## Modules
"""
    lines = [intro]
    for mod in sorted(by_module):
        group = sorted(by_module[mod], key=lambda n: (thms[n]['line'], n))
        src = data['base'] + files[mod]
        lines += [f"<details><summary>{mod} ({len(group)})</summary>", "",
                  "| Theorem · source | Uses | Used by | Cards |", "|---|---:|---:|---|"]
        for n in group:
            r = thms[n]
            tag = ' (private)' if r['private'] else ''
            lines.append(f"| [`{r['name']}`]({src}#L{r['line']}){tag} | {len(deps[n])} | {users[n]} | {' '.join(r.get('cards', []))} |")
        lines += ["", "</details>", ""]
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    before = inputs()
    graph = enrich(extract())
    if inputs() != before:
        raise SystemExit("Graph inputs changed mid-build. Rerun after the edits finish.")
    write(graph, args.check)


def write(data, check=False):
    encoded = json.dumps(data, ensure_ascii=False, separators=(',', ':'))
    # No HTML closing tags from a Lean statement or docstring can end the data script.
    page = (HERE / "viewer.html").read_text().replace("/*DATA*/", encoded.replace("<", r"\u003c"))
    OUT.mkdir(parents=True, exist_ok=True)
    for name, content in [("README.md", markdown(data)), ("index.html", page),
                          ("theorems.json", encoded + "\n")]:
        path = OUT / name
        if check:
            if not path.exists() or path.read_bytes() != content.encode():
                raise SystemExit(f"Stale {path}. Run python3 tools/theorems/build.py")
        else:
            path.write_text(content)


if __name__ == "__main__":
    main()
