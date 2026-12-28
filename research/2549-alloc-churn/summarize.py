#!/usr/bin/env python3
"""The #2549 table from ab.sh's TSV: medians over rounds, the paired per-round ratio, and the
counted call's allocations (identical in every round, so the first is shown).

    python3 research/2549-alloc-churn/summarize.py research/2549-alloc-churn/records/ab.tsv
"""
import collections
import statistics
import sys


def main(path):
    with open(path) as handle:
        rows = [line.rstrip("\n").split("\t") for line in handle][1:]
    runs = collections.defaultdict(lambda: collections.defaultdict(dict))
    for round_, job, arm, time, minimum, allocs, alloc_bytes, peak in rows:
        runs[job][arm][int(round_)] = (int(time), int(minimum), int(allocs), int(alloc_bytes), int(peak))
    print("| job | base ms | new ms | speed-up (paired) | base allocs | new allocs | fewer "
          "| base MiB allocated | new MiB allocated | base peak MiB | new peak MiB |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for job in sorted(runs):
        base, new = runs[job]["base"], runs[job]["new"]
        rounds = sorted(base.keys() & new.keys())
        paired = statistics.median(base[r][0] / new[r][0] for r in rounds)
        b_ms = statistics.median(base[r][0] for r in rounds) / 1e6
        n_ms = statistics.median(new[r][0] for r in rounds) / 1e6
        b, n = base[rounds[0]], new[rounds[0]]
        print(f"| {job} | {b_ms:.1f} | {n_ms:.1f} | {paired:.2f}× | {b[2]:,} | {n[2]:,} "
              f"| {b[2] / n[2]:.1f}× | {b[3] / 2**20:.0f} | {n[3] / 2**20:.0f} "
              f"| {b[4] / 2**20:.1f} | {n[4] / 2**20:.1f} |")


if __name__ == "__main__":
    main(sys.argv[1])
