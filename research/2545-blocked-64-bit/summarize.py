#!/usr/bin/env python3
"""#2545: Zeebra's time before -> after from the harness tables, median across runs.

    python3 summarize.py <records-dir>
"""
import collections
import glob
import statistics
import sys

d = sys.argv[1]


def table(prefix):
    z = collections.defaultdict(list)
    fl = collections.defaultdict(list)
    for arm in ["before", "after"]:
        for f in sorted(glob.glob(f"{d}/{prefix}-{arm}-*.md")):
            for line in open(f):
                c = [x.strip() for x in line.strip().strip("|").split("|")]
                if len(c) < 10 or not c[3].isdigit():
                    continue
                z[(arm, c[0], int(c[3]))].append(float(c[5]))
                if c[6] != "—":
                    fl[(arm, c[0], int(c[3]))].append(float(c[6]))
    return z, fl


for prefix in ["ntt", "mulfft"]:
    z, fl = table(prefix)
    keys = sorted({(k[1], k[2]) for k in z})
    print(f"\n{prefix}: Zeebra ms, median of runs")
    print("| field | n | before | after | after ÷ before | Zeebra ÷ FLINT before → after |")
    print("|---|--:|--:|--:|--:|--:|")
    for field, n in keys:
        b = statistics.median(z[("before", field, n)])
        a = statistics.median(z[("after", field, n)])
        flint = ""
        if fl[("before", field, n)]:
            fb = statistics.median(fl[("before", field, n)])
            fa = statistics.median(fl[("after", field, n)])
            flint = f"{b / fb:.2f} → {a / fa:.2f}"
        print(f"| {field} | {n} | {b:.3f} | {a:.3f} | {a / b:.2f} | {flint} |")
