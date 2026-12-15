#!/usr/bin/env python3
"""#1939: per row and worker count, medians of the off and on arms and the median of the per-repetition
off/on ratios (with their range), for the pair update, the selection-time criteria and the call.

    python3 summarize.py read.jsonl[.gz] > ratios.md
"""
import gzip
import json
import statistics
import sys
from collections import defaultdict

path = sys.argv[1]
opener = gzip.open if path.endswith(".gz") else open
cells = defaultdict(dict)
digests = defaultdict(set)
for line in opener(path, "rt"):
    run = json.loads(line)
    reply = run["reply"]
    key = (run["row"], run["workers"])
    digests[key].add(reply["basis_sha256"])
    rep = cells[key].setdefault(run["rep"], {})
    if run["staged"]:
        stages = reply["remainder_stages"]
        rep[(run["arm"], "pairs")] = stages["pairs_ns"] / 1e9
        rep[(run["arm"], "criteria")] = stages["criteria_ns"] / 1e9
        rep[(run["arm"], "lcms")] = reply["counters"]["pair_lcms"]
        rep[(run["arm"], "staged_call")] = reply["call_ns"] / 1e9
    else:
        rep[(run["arm"], "call")] = reply["call_ns"] / 1e9


def med(values):
    return statistics.median(values)


print("| Row | Workers | Reps | Pair update off → on (s) | Ratio | Criteria off → on (s) |"
      " Call off → on (s) | Ratio (range) | Full-width lcms off → on | Bases |")
print("|---|--:|--:|---|--:|---|---|---|---|---|")
for (row, workers), reps in sorted(cells.items(), key=lambda kv: (kv[0][0].startswith("poseidon") is False, kv[0])):
    complete = [r for r in reps.values() if all((a, m) in r for a in ("on", "off") for m in ("pairs", "call"))]
    if not complete:
        continue
    pick = lambda arm, metric: [r[(arm, metric)] for r in complete]
    pair_ratio = [r[("off", "pairs")] / r[("on", "pairs")] for r in complete]
    call_ratio = [r[("off", "call")] / r[("on", "call")] for r in complete]
    print(
        f"| {row} | {workers} | {len(complete)} "
        f"| {med(pick('off', 'pairs')):.3f} → {med(pick('on', 'pairs')):.3f} | {med(pair_ratio):.2f}× "
        f"| {med(pick('off', 'criteria')):.3f} → {med(pick('on', 'criteria')):.3f} "
        f"| {med(pick('off', 'call')):.3f} → {med(pick('on', 'call')):.3f} "
        f"| {med(call_ratio):.3f}× ({min(call_ratio):.3f}–{max(call_ratio):.3f}) "
        f"| {complete[0][('off', 'lcms')]:,} → {complete[0][('on', 'lcms')]:,} "
        f"| {'one' if len(digests[(row, workers)]) == 1 else 'DIFFER'} |"
    )
