#!/usr/bin/env python3
"""ratios.py <ab.json>...: after/base wall per cell, paired by round, whatever the arm order."""
import json
import statistics
import sys

for path in sys.argv[1:]:
    runs = json.load(open(path))
    loads = [r["load"] for r in runs]
    print(f"{path}: {sum(r['rc'] != 0 for r in runs)} failed runs, load {min(loads):.1f} to {max(loads):.1f}")
    for cell in dict.fromkeys(r["cell"] for r in runs):
        rounds = {}
        for r in runs:
            if r["cell"] == cell and r["rc"] == 0:
                rounds.setdefault(r["round"], {})[r["arm"]] = r["wall"]
        paired = [v for v in rounds.values() if len(v) == 2]
        ratios = [v["after"] / v["base"] for v in paired]
        base = statistics.median(v["base"] for v in paired)
        print(f"  {cell}: {statistics.median(ratios):.3f} [{min(ratios):.3f}, {max(ratios):.3f}] "
              f"over {len(ratios)} rounds, base median {base:.2f} s")
