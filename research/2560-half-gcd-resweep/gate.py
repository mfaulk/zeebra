#!/usr/bin/env python3
"""after / before per job from gate.sh's TSV: min over rounds of each arm, and the median of the
per-round ratios. usage: gate.py <results.tsv>"""
import statistics
import sys
from collections import defaultdict

times = defaultdict(lambda: defaultdict(dict))  # job -> arm -> round -> ns
mismatches = []
for line in open(sys.argv[1]):
    parts = line.split()
    if parts[0] == "MISMATCH":
        mismatches.append(parts[1])
        continue
    job, arm, rnd, ns = parts
    times[job][arm][int(rnd)] = int(ns)


def key(job):
    field, primitive, n = job.rsplit("-", 2)
    return (field, primitive, int(n))


print("| field | primitive | n | before (ms) | after (ms) | after ÷ before (median of rounds) | max round |")
print("|:--|:--|--:|--:|--:|--:|--:|")
for job in sorted(times, key=key):
    field, primitive, n = key(job)
    before, after = times[job]["before"], times[job]["after"]
    ratios = [after[r] / before[r] for r in before if r in after]
    print(
        f"| {field} | {primitive} | {n} | {min(before.values()) / 1e6:.3f} | "
        f"{min(after.values()) / 1e6:.3f} | {statistics.median(ratios):.3f} | {max(ratios):.3f} |"
    )
print(f"\nmismatches: {mismatches or 'none'}")
