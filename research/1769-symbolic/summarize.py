"""Check the historical charge bound and summarize the local replay."""
import sys
from pathlib import Path
from statistics import median

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file

archive = here.parent / "1733-stage-table/records.jsonl.gz"
assert sha256_file(archive) == "f1d79047ca8a97b94e17929dd1043c8735f98b6959d082a5c1fcfab80fa9394a"
forced = [r for r in iter_jsonl(archive) if r["kind"] == "sig" and r["workers"] == 8
          and r["instance"] == "goldilocks/poseidon2-rf2-rp3-s0" and not r["flagged"]]
assert sorted(r["rep"] for r in forced) == [0, 1]
print("# Forced signature route, eight workers\n")
print("M41 package C, seconds per attempt\n")
print("| Rep | Call | Symbolic | Reducers | Team pieces |")
print("|---|---|---|---|---|")
for record in forced:
    a = record["reply"]
    s = a["counters"]
    assert (s["batches"], s["targets"], s["reducer_rows"]) == (17, 2052, 17615144)
    assert (a["max_matrix_rows"], a["max_matrix_columns"]) == (5500867, 5517159)
    assert a["error"] == "Budget(TooManyLiveBytes { bytes: 126598896160, limit: 68720000000 })"
    print(f'| {record["rep"]} | {a["call_ns"]/1e9:.3f} | {s["symbolic_ns"]/1e9:.3f} | '
          f'{s["reducer_rows"]:,} | {a["symbolic_pieces"]:,} |')

# Z0, Goldilocks, no lane or reuse. Even one full-width row per worker cannot
# bridge the gap from the limit to the recorded charge.
columns = a["max_matrix_columns"]
charge = 126598896160
assert 68720000000 + record["workers"] * columns * 16 < charge
overhead = 16 * columns + 8 * ((columns + 63) // 64)
lower = (charge - overhead + 15) // 16
print(f"\nRejected batch, between {lower:,} and {charge//16:,} sparse entries.\n")

runs = list(iter_jsonl(sys.argv[1] if len(sys.argv) > 1 else here / "runs.jsonl.gz"))
assert [r["rep"] for r in runs] == [0, 1, 2]
for r in runs:
    assert r["input_sha256"] == "9b8c281716e01099289c128364fb94b1d36fc15f2167d618dad6b3d9d4bb7eb9"
    assert r["command"][1:] == ["rp3", "sig", "8", "120", "6000000000"]
    assert "TooManyColumns" in r["stop"]
    assert len(r["phases"]) == 12 and all(p["columns"] <= 600000 for p in r["phases"][:-1])
    assert r["phases"][-1]["columns"] > 600000
    for p in r["phases"]:
        assert 0 <= p["team_ns"] <= p["build_ns"]
        assert p["build_ns"] + p["search_ns"] + p["order_ns"] <= p["symbolic_ns"]

print("M4 Pro prefix, independent medians in milliseconds. Team is part of build.\n")
print("| Batch | Targets | Reducers | Columns | Entries | Pieces | Build | Team | Search | Order | Symbolic |")
print("|---|" + "---|" * 10)
counts = "targets reducers columns entries pieces".split()
clocks = "build_ns team_ns search_ns order_ns symbolic_ns".split()
for i, group in enumerate(zip(*(r["phases"] for r in runs), strict=True), 1):
    values = [f"{i}"]
    for k in counts:
        assert len({p[k] for p in group}) == 1
        values.append(f"{group[0][k]:,}")
    values.extend(f"{median(p[k] for p in group)/1e6:.3f}" for k in clocks)
    print("| " + " | ".join(values) + " |")

print("\n| Rep | Entries | Build | Team | Search | Order | Symbolic (ms) |")
print("|---|" + "---|" * 6)
for r in runs:
    entries = sum(p["entries"] for p in r["phases"])
    times = [sum(p[k] for p in r["phases"]) / 1e6 for k in clocks]
    print(f'| {r["rep"]} | {entries:,} | ' + " | ".join(f"{t:.3f}" for t in times) + " |")
