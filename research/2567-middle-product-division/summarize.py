#!/usr/bin/env python3
"""The #2567 table from `run.sh`'s `ab.txt`: medians of the per-process medians, base and head
at each worker count, and head over base.

    python3 research/2567-middle-product-division/summarize.py research/2567-middle-product-division/records/ab.txt
"""
import collections
import statistics
import sys


def main(path):
    cells = collections.defaultdict(list)
    with open(path) as lines:
        for line in lines:
            field, primitive, n, arm, workers, _round, ns = line.split()
            cells[(field, primitive, int(n), int(workers), arm)].append(int(ns) / 1e6)
    rows = sorted({key[:4] for key in cells})
    print("| field | primitive | n | workers | base (ms) | head (ms) | head ÷ base | spread head ÷ base |")
    print("|---|---|--:|--:|--:|--:|--:|---|")
    for field, primitive, n, workers in rows:
        base = cells[(field, primitive, n, workers, "base")]
        head = cells[(field, primitive, n, workers, "head")]
        ratios = sorted(h / b for h, b in zip(head, base))
        b, h = statistics.median(base), statistics.median(head)
        print(f"| {field} | {primitive} | 2^{n.bit_length() - 1} | {workers} | {b:.3f} | {h:.3f} "
              f"| {h / b:.3f} | {ratios[0]:.3f}–{ratios[-1]:.3f} |")


if __name__ == "__main__":
    main(sys.argv[1])
