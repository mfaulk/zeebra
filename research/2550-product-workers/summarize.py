#!/usr/bin/env python3
"""The #2550 tables from `run.sh`'s `ab.txt`: medians of the per-process medians.

    python3 research/2550-product-workers/summarize.py research/2550-product-workers/records/ab.txt
"""
import collections
import statistics
import sys


def main(path):
    cells = collections.defaultdict(list)
    with open(path) as lines:
        for line in lines:
            field, primitive, n, arm, workers, _round, ns = line.split()
            cells[(field, primitive, int(n), arm, int(workers))].append(int(ns) / 1e6)
    rows = sorted({key[:3] for key in cells})
    print("| field | primitive | n | base, 1 (ms) | head, 1 (ms) | head ÷ base at 1 "
          "| head 2 · 4 · 8 (ms) | 1 ÷ k, k = 2 · 4 · 8 |")
    print("|---|---|--:|--:|--:|--:|---|---|")
    for field, primitive, n in rows:
        def median(arm, workers):
            return statistics.median(cells[(field, primitive, n, arm, workers)])
        base, head = median("base", 1), median("head", 1)
        team = [median("head", k) for k in (2, 4, 8)]
        print(f"| {field} | {primitive} | {n} | {base:.3f} | {head:.3f} | {head / base:.3f} "
              f"| {' · '.join(f'{t:.3f}' for t in team)} "
              f"| {' · '.join(f'{head / t:.2f}' for t in team)} |")


if __name__ == "__main__":
    main(sys.argv[1])
