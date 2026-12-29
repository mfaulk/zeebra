#!/usr/bin/env python3
"""#2598's gate table from ab.sh's records: medians over runs of flat/route per build, and
gate = max(1, base flat/route) / new flat/route, the new route against the better of the base
route and the flat tree (above 1 means the new route is slower)."""
import glob
import statistics
import sys

out = sys.argv[1]
for field in ["bn254", "bls12-381", "pallas"]:
    ratios = {}
    for build in ["base", "new"]:
        for path in sorted(glob.glob(f"{out}/{build}-{field}-r*.txt")):
            for line in open(path):
                cells = [c.strip() for c in line.strip().strip("|").split("|")]
                if len(cells) != 7 or not cells[0].isdigit():
                    continue
                n = int(cells[0])
                ratios.setdefault((build, n), []).append((float(cells[3]), float(cells[6])))
    sizes = sorted({n for (_, n) in ratios})
    print(f"\n## {field}\n")
    print("| n | interp: base route | new route | gate | eval: base route | new route | gate |")
    print("|---:|---:|---:|---:|---:|---:|---:|")
    for n in sizes:
        row = [str(n)]
        for column in (0, 1):
            base = statistics.median(r[column] for r in ratios[("base", n)])
            new = statistics.median(r[column] for r in ratios[("new", n)])
            row += [f"{base:.3f}", f"{new:.3f}", f"{max(1.0, base) / new:.3f}"]
        print("| " + " | ".join(row) + " |")
