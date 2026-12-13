"""Validate stage counts, output equality and timings, then render the census."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file

path = Path(sys.argv[1]) if len(sys.argv) > 1 else here / "runs.jsonl.gz"
width = int(sys.argv[2]) if len(sys.argv) > 2 else 8
assert width > 1
rows = ("small", "bilinear", "mq", "eco")
stages = ("pairs", "symbolic", "renumber", "cascade", "prereduce", "interreduce")
runs = list(iter_jsonl(path))
assert len(runs) == 2 * len(rows)
print("# Signature team launches\n")
print(f"Raw record SHA-256 `{sha256_file(path)}`\n")
print("| Row | Workers | Call (s) | Launches | Threads | Caller (ms) | Caller / call | Helper sum (ms) |")
print("|---|" + "---|" * 7)
for row in rows:
    pair = sorted((r for r in runs if r["row"] == row), key=lambda r: r["workers"])
    assert [r["workers"] for r in pair] == [1, width]
    for key in ("input_sha256", "basis_sha256"):
        assert len(pair[0][key]) == 64 and pair[0][key] == pair[1][key]
    for r in pair:
        workers = r["workers"]
        groups = r["groups"]
        if workers == 1:
            assert not groups
        assert sum(g["stage"] == "pairs" for g in groups) == r["pairs_team_blocks"]
        for g in groups:
            assert g["stage"] in stages and 1 <= g["threads"] <= workers
            assert 0 < g["max_helper_ns"] <= g["helper_ns"] <= g["threads"] * g["max_helper_ns"]
            assert g["caller_ns"] > 0
        call = r["call_ns"]
        caller = sum(g["caller_ns"] for g in groups)
        assert 0 <= caller < call
        threads = sum(g["threads"] for g in groups)
        helpers = sum(g["helper_ns"] for g in groups)
        print(f"| {row} | {workers} | {call/1e9:.6f} | {len(groups)} | {threads} | "
              f"{caller/1e6:.3f} | {caller/call:.4%} | {helpers/1e6:.3f} |")

print(f"\n## {width} workers by stage\n")
print("| Row | Stage | Launches | Threads | Caller (ms) | Helper sum (ms) | Mean per helper (µs) | Max (µs) |")
print("|---|" + "---|" * 7)
for r in runs:
    if r["workers"] != width:
        continue
    for stage in stages:
        groups = [g for g in r["groups"] if g["stage"] == stage]
        if not groups:
            continue
        threads = sum(g["threads"] for g in groups)
        caller = sum(g["caller_ns"] for g in groups)
        helpers = sum(g["helper_ns"] for g in groups)
        slowest = max(g["max_helper_ns"] for g in groups)
        print(f'| {r["row"]} | {stage} | {len(groups)} | {threads} | {caller/1e6:.3f} | '
              f'{helpers/1e6:.3f} | {helpers/threads/1e3:.2f} | {slowest/1e3:.2f} |')
