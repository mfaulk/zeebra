#!/usr/bin/env python3
"""Summarize `transform_tree_ab mode=dispatch` runs of a base and a new build (#2595).

Each run prints, per n, `flat/route` for interpolation and evaluation, read within one process.
The flat tree is the same code in both builds, so each build's route is read against it, and the
gate compares the new route with the better of the flat tree and the base route:
`gate = max(1, base flat/route) / new flat/route`, which must not exceed 1.02.

usage: summarize.py <runs-dir> <field>
"""
import glob
import statistics
import sys


def read(path):
    rows = {}
    for line in open(path):
        cells = [c.strip() for c in line.split("|")]
        if len(cells) > 7 and cells[1].isdigit():
            rows[int(cells[1])] = (float(cells[4]), float(cells[7]))
    return rows


def main():
    runs, field = sys.argv[1], sys.argv[2]
    base = [read(p) for p in sorted(glob.glob(f"{runs}/base-{field}-r*.txt"))]
    new = [read(p) for p in sorted(glob.glob(f"{runs}/new-{field}-r*.txt"))]
    sizes = sorted(set().union(*base, *new))
    print(f"## {field}: medians over {len(base)} base and {len(new)} new runs (flat/route, >1 = route faster)\n")
    print("| n | interp base | interp new | interp gate | eval base | eval new | eval gate |")
    print("|---:|---:|---:|---:|---:|---:|---:|")
    worst = (0.0, None)
    for n in sizes:
        row = [f"| {n} |"]
        for k in (0, 1):
            b = statistics.median(r[n][k] for r in base if n in r)
            w = statistics.median(r[n][k] for r in new if n in r)
            gate = max(1.0, b) / w
            worst = max(worst, (gate, (n, "interp" if k == 0 else "eval")))
            row.append(f" {b:.3f} | {w:.3f} | {gate:.3f} |")
        print("".join(row))
    print(f"\nworst gate: {worst[0]:.3f} at {worst[1]}")


if __name__ == "__main__":
    main()
