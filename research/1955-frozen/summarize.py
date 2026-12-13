"""Verify selections, surviving pair sets and queue counts before reporting."""
import sys
from pathlib import Path
from collect import ROWS

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def choose2(n):
    return n * (n - 1) // 2


def check(group, team):
    timed, many, one = group
    assert [(r["workers"], r["trace"]) for r in group] == [(team, False), (team, True), (1, True)]
    assert not timed["events"] and many["events"] == one["events"]
    for k in "system basis batches considered reduced updates lcms added".split():
        assert timed[k] == many[k] == one[k], k
    events = many["events"]
    selected = [e for e in events if e["kind"] == "select"]
    updates = [e for e in events if e["kind"] == "update"]
    assert sum(e["considered"] for e in selected) == timed["considered"]
    assert sum(e["reduced"] for e in selected) == timed["reduced"]
    assert len(updates) == timed["batches"] == sum(e["reduced"] > 0 for e in selected)
    initial = timed["updates"] - timed["added"]
    old = initial
    for e in updates:
        assert old == e["old"]
        n = e["added"]
        old += n
        assert 0 <= e["internal"] <= choose2(n)
        assert 0 <= e["lost"] <= e["independent"] <= n * e["old"]
        assert 0 <= e["gained"] <= e["actual"] <= n * e["old"]
        assert e["independent"] - e["lost"] == e["actual"] - e["gained"]
        assert n > 1 or e["lost"] + e["gained"] == 0
    assert old == timed["updates"]
    assert choose2(initial) + sum(e["old"] * e["added"] + choose2(e["added"])
                                  for e in updates) == timed["lcms"]
    return updates


def share(n, d):
    return f"{n/d:.3%}" if d else "–"


def counts(e):
    n = e["added"]
    return [n, n * e["old"], choose2(n), e["independent"], e["actual"],
            e["lost"], e["gained"], e["internal"]]


def cells(values):
    return " | ".join(f"{x:,}" for x in values)


path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "runs.jsonl.gz"
runs = list(iter_jsonl(path))
assert len(runs) == 3 * len(ROWS)
print("# Conventional F4 pair updates\n")
print(f"Record SHA-256 `{sha256_file(path)}`\n")
team = runs[0]["workers"]
assert team > 1
print(f"## {team} workers, trace off\n")
print("| Row | Wall (s) | Update (ms) | Select (ms) | Combined share | Criteria (ms) |")
print("|---|" + "---|" * 5)
tables = {}
for row in ROWS:
    group = [r for r in runs if r["row"] == row]
    tables[row] = check(group, team)
    r = group[0]
    print(f'| {row} | {r["wall"]/1e9:.4f} | {r["update"]/1e6:.3f} | {r["selection"]/1e6:.3f} | '
          f'{share(r["update"] + r["selection"], r["wall"])} | {r["criteria"]/1e6:.3f} |')
print("\n## Pair decisions\n")
print("Old–new and new–new count candidates. Frozen and actual count surviving old–new pairs. "
      "Lost and gained are relative to frozen. Internal counts surviving new–new pairs.")
for row, updates in tables.items():
    print(f"\n### {row}\n")
    print("| Batch | Degree | Added | Old–new | New–new | Frozen | Actual | Lost | Gained | Internal |")
    print("|---|" + "---|" * 9)
    for i, e in enumerate(updates, 1):
        print(f'| {i} | {e["degree"]} | {cells(counts(e))} |')
    totals = list(map(sum, zip(*map(counts, updates))))
    print(f"| Total | – | {cells(totals)} |")
    print(f"\nChanged old–new decisions per old–new candidate "
          f"{share(totals[5] + totals[6], totals[1])}.")
