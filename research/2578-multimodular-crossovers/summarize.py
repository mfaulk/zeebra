#!/usr/bin/env python3
"""Each arm's median time over the first arm's, per cell, from ab.sh's records.

    python3 research/2578-multimodular-crossovers/summarize.py records/ab.txt

Prints one table per (field, primitive, workers): rows are sizes, columns the arms after the
first, cells `median(arm) / median(first arm)` with the range of per-round ratios.
"""
import collections
import statistics
import sys

times = collections.defaultdict(list)
arms = []
for line in open(sys.argv[1]):
    field, primitive, n, arm, workers, rnd, ns = line.split()
    if arm not in arms:
        arms.append(arm)
    times[(field, primitive, int(workers), int(n), arm)].append((int(rnd), int(ns)))

first, rest = arms[0], arms[1:]
groups = sorted({k[:3] for k in times})
for field, primitive, workers in groups:
    print(f"\n### {field} `{primitive}`, {workers} worker(s)\n")
    print(f"| n | {first} ms | " + " | ".join(f"{a} / {first} (round range)" for a in rest) + " |")
    print("|---:|---:|" + "---:|" * len(rest))
    sizes = sorted({k[3] for k in times if k[:3] == (field, primitive, workers)})
    for n in sizes:
        base = dict(times[(field, primitive, workers, n, first)])
        b = statistics.median(base.values())
        cells = []
        for a in rest:
            arm = dict(times[(field, primitive, workers, n, a)])
            ratios = [arm[r] / base[r] for r in arm if r in base]
            m = statistics.median(arm.values()) / b
            cells.append(f"{m:.3f} ({min(ratios):.2f}–{max(ratios):.2f})")
        print(f"| {n} | {b / 1e6:.3f} | " + " | ".join(cells) + " |")
