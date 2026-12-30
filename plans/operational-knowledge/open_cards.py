"""List open work by program and proposed Lean module. Read the live queue."""
from collections import defaultdict
import csv
from pathlib import Path


def groups():
    path = Path(__file__).with_name("proof-queue.tsv")
    with path.open() as f:
        queue = list(csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
    for prefix, label in [("S", "S · Action menus and repair"),
                          ("T", "T · Certificates and Dowker complexes"),
                          ("L", "L · Cohomology and obstructions"),
                          ("R02.", "R02 · Shannon processes"),
                          ("OD.", "OD · Operators and data"),
                          ("V.", "V · Vigneaux cohomology")]:
        by_module = defaultdict(list)
        for card in queue:
            if card["id"].startswith(prefix) and card["status"] != "checked":
                by_module[Path(card["file"]).stem].append(card)
        yield label, by_module


if __name__ == "__main__":
    total = ready = 0
    for label, modules in groups():
        print(f"\n{label} ({sum(map(len, modules.values()))})")
        for module, rows in modules.items():
            ids = [r["id"] for r in rows if r["status"] == "unblocked"]
            print(f"  {module:20} {len(rows):3}   Ready: {', '.join(ids) or '—'}")
            total += len(rows)
            ready += len(ids)
    print(f"\n{total} open, {ready} ready, {total-ready} waiting")
