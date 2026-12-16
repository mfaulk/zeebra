#!/usr/bin/env python3
"""#1939: per row and worker count, medians of the off and on arms and the median of the
per-repetition off/on ratios (with their range), for the symbolic stage, the staged total and the
unstaged call; and whether every reply agrees on the basis digest, and every staged reply (the
only ones that carry them) on the work counters outside elimination.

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
counters = defaultdict(set)
# Counters of elimination's pivot discovery, which a parallel forward pass varies run to run
# within one arm at eight workers; the rest (batches, pairs, matrix shapes, reducer rows, initial
# nonzeros, the pair update) are fixed by the closure and the pair queue.
ELIMINATION = {"row_operations", "pivot_inversions", "final_nonzeros", "max_live_nonzeros",
               "candidate_reserved_entries", "max_estimated_bytes", "backward_products"}
for line in opener(path, "rt"):
    run = json.loads(line)
    reply = run["reply"]
    if reply is None:
        continue
    key = (run["row"], run["workers"])
    digests[key].add(reply["basis_sha256"])
    if run["staged"]:
        fixed = {k: v for k, v in reply["counters"].items() if k not in ELIMINATION}
        counters[key].add(json.dumps(fixed, sort_keys=True))
    rep = cells[key].setdefault(run["rep"], {})
    if run["staged"]:
        stages = reply["stages"]
        rep[(run["arm"], "symbolic")] = stages["symbolic_ns"] / 1e9
        rep[(run["arm"], "construction")] = stages["construction_ns"] / 1e9
        rep[(run["arm"], "staged_call")] = reply["call_ns"] / 1e9
    else:
        rep[(run["arm"], "call")] = reply["call_ns"] / 1e9
        rep[(run["arm"], "rss")] = reply["call_peak_rss_bytes"] / 1e9

med = statistics.median
print("| Row | Workers | Reps | Symbolic off → on (s) | Ratio (range) | Share of staged call, off |"
      " Call off → on (s) | Call ratio (range) | Peak RSS off → on (GB) | Bases | Counters |")
print("|---|--:|--:|---|---|--:|---|---|---|---|---|")
for (row, workers), reps in sorted(
        cells.items(), key=lambda kv: (not kv[0][0].startswith("poseidon"), kv[0])):
    complete = [r for r in reps.values()
                if all((a, m) in r for a in ("on", "off") for m in ("symbolic", "call"))]
    if not complete:
        continue
    pick = lambda arm, metric: [r[(arm, metric)] for r in complete]
    ratio = lambda metric: [r[("off", metric)] / r[("on", metric)] for r in complete]
    sym, call = ratio("symbolic"), ratio("call")
    share = med([r[("off", "symbolic")] / r[("off", "staged_call")] for r in complete])
    print(
        f"| {row} | {workers} | {len(complete)} "
        f"| {med(pick('off', 'symbolic')):.3f} → {med(pick('on', 'symbolic')):.3f} "
        f"| {med(sym):.2f}× ({min(sym):.2f}–{max(sym):.2f}) | {share:.1%} "
        f"| {med(pick('off', 'call')):.3f} → {med(pick('on', 'call')):.3f} "
        f"| {med(call):.3f}× ({min(call):.3f}–{max(call):.3f}) "
        f"| {med(pick('off', 'rss')):.2f} → {med(pick('on', 'rss')):.2f} "
        f"| {'one' if len(digests[(row, workers)]) == 1 else 'DIFFER'} "
        f"| {'identical' if len(counters[(row, workers)]) == 1 else 'DIFFER'} |"
    )
