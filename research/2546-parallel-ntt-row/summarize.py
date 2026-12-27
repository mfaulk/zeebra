#!/usr/bin/env python3
"""Median across runs of `ntt_workers`' per-run ratio, before -> after (#2546).

    python3 research/2546-parallel-ntt-row/summarize.py research/2546-parallel-ntt-row
"""
import collections
import glob
import statistics
import sys

d = sys.argv[1]
r = collections.defaultdict(list)
for arm in ["before", "after"]:
    for f in sorted(glob.glob(f"{d}/workers.{arm}-*.tsv")):
        for line in open(f).read().splitlines():
            if line.startswith("#") or line.startswith("field"):
                continue
            fld, size, k, dirn, _s, _p, ratio = line.split("\t")
            r[(arm, fld, size, dirn, k)].append(float(ratio))
for dirn in ["forward", "inverse"]:
    print(f"\n{dirn}: parallel / serial, median of runs; before -> after")
    print("| field | n | 2 | 4 | 8 |")
    print("|---|--:|--:|--:|--:|")
    for fld in ["babybear", "koalabear", "goldilocks"]:
        for s in [f"2^{i}" for i in range(12, 21)]:
            cells = []
            for k in ["2", "4", "8"]:
                b = statistics.median(r[("before", fld, s, dirn, k)])
                a = statistics.median(r[("after", fld, s, dirn, k)])
                cells.append(f"{b:.2f} → {a:.2f}")
            print(f"| {fld} | {s} | " + " | ".join(cells) + " |")
after = [(statistics.median(v), key) for key, v in r.items() if key[0] == "after"]
print("\nworst after (median of runs):", max(after))
