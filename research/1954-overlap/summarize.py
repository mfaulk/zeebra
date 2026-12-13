"""Check the two schedules and tabulate one copy of each trajectory."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file

path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "runs.jsonl.gz"
runs = list(iter_jsonl(path))
names = ["eco", "bilinear", "mq"]
assert len(runs) == 2 * len(names)
print("# Early availability across consecutive symbolic batches\n")
print(f"Record SHA-256 `{sha256_file(path)}`\n")
print("One and eight workers agree. Counts exclude input generators from pairs and targets.")
print("Terms count reducer entries. A dash means an empty denominator.\n")


def share(num, den):
    return f"{num / den:.2%}" if den else "–"


def header():
    print("| Batch (degree) | Added | Queued / pairs | Known / selected | Seeds | Reducers | Same | Clean | Stable | Reached | Regular | Stable terms | Reached terms | Regular terms |")
    print("|---|" + "---|" * 13)


def line(label, b):
    print(f'| {label} | {b["current"] - b["prior"]:,} | {b["queued"]:,} / {b["pairs"]:,} | '
          f'{b["known"]:,} / {b["selected"]:,} | {b["seeds"]:,} | {b["reducers"]:,} | '
          + " | ".join(f'{b[k]:,}' for k in ("unchanged", "clean", "stable", "reachable", "regular"))
          + " | " + " | ".join(share(b[k], b["entries"]) for k in
                                ("stable_entries", "reached_terms", "regular_terms")) + " |")


for name in names:
    serial, team = sorted((r for r in runs if r["name"] == name), key=lambda r: r["workers"])
    assert (serial["workers"], team["workers"]) == (1, 8)
    for field in ("input_sha256", "basis_sha256", "batches"):
        assert serial[field] == team[field]
    batches = team["batches"]
    assert len(batches) > 1
    print(f"## {name}\n")
    header()
    prior = 0
    for index, b in enumerate(batches, 1):
        assert b["prior"] == prior <= b["current"]
        prior = b["current"]
        assert 0 <= b["seeds"] <= b["known"] <= b["selected"] <= b["pairs"]
        assert b["known"] <= b["queued"] <= b["pairs"]
        assert (0 <= b["regular"] <= b["reachable"] <= b["stable"]
                <= b["clean"] <= b["unchanged"] <= b["reducers"])
        assert 0 <= b["regular_terms"] <= b["reached_terms"] <= b["stable_entries"] <= b["entries"]
        if not b["seeds"]:
            assert not b["reachable"]
        line(f'{index} ({b["degree"]})', b)
    assert batches[0]["pairs"] == batches[0]["reducers"] == 0
    total = {k: sum(b[k] for b in batches[1:]) for k in batches[0]}
    line("Total", total)
    print()
    repeats = [b for a, b in zip(batches, batches[1:]) if a["degree"] == b["degree"]]
    if repeats:
        print(f'At repeated degrees, {sum(b["known"] for b in repeats)} of '
              f'{sum(b["selected"] for b in repeats)} selected pairs were known early '
              f'and {sum(b["regular_terms"] for b in repeats)} terms were regular.\n')
    print("Shares of all reducer rows for stable, reached and regular paths are "
          + ", ".join(share(total[k], total["reducers"]) for k in ("stable", "reachable", "regular"))
          + ".\n")

archive = here.parent / "1733-stage-table/records.jsonl.gz"
print("## M41 comparison at 32 workers\n")
for name in ("babybear/bilinear-4x12-s1", "babybear/mq-full-14-s0"):
    samples = [r["reply"] for r in iter_jsonl(archive)
               if r["kind"] == "sig" and r["workers"] == 32 and r["instance"] == name
               and not r["flagged"] and r["complete"]]
    assert len(samples) == 2
    print(f'- `{name}` symbolic shares were '
          + " and ".join(share(a["counters"]["symbolic_ns"], a["call_ns"]) for a in samples) + ".")
