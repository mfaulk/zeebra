#!/usr/bin/env python3
"""Median per-round speed-up (base / new) per job from ab.sh's TSV, and a digest check."""
import statistics
import sys
from collections import defaultdict

times = defaultdict(lambda: defaultdict(dict))
digests = defaultdict(set)
for line in open(sys.argv[1]):
    arm, rnd, field, prim, deg, ns, digest = line.split()
    key = (field, prim, int(deg))
    times[key][int(rnd)][arm] = float(ns)
    digests[key].add(digest)

print("| field | primitive | degree | base µs | new µs | speed-up (median) | min | max | outputs |")
print("|:--|:--|--:|--:|--:|--:|--:|--:|:--|")
for key in sorted(times, key=lambda k: (k[0], k[1], k[2])):
    rounds = [v for v in times[key].values() if "base" in v and "new" in v]
    ratios = [v["base"] / v["new"] for v in rounds]
    base = statistics.median(v["base"] for v in rounds) / 1000
    new = statistics.median(v["new"] for v in rounds) / 1000
    same = "identical" if len(digests[key]) == 1 else "DIFFER"
    print(f"| {key[0]} | `{key[1]}` | {key[2]} | {base:.2f} | {new:.2f} | "
          f"{statistics.median(ratios):.2f}× | {min(ratios):.2f} | {max(ratios):.2f} | {same} |")
