"""Summarize the paired base/new reads: per row, the median Zeebra time of each arm, new/base, and
the median zeebra/ark ratio of the new arm."""
import glob
import statistics
import sys

raw = sys.argv[1]


def load(harness, arm):
    rows = {}
    for path in sorted(glob.glob(f'{raw}/{harness}-{arm}-*.tsv')):
        for line in open(path):
            f = line.rstrip('\n').split('\t')
            if f[0] == 'field' or len(f) < 5:
                continue
            if harness == 'field':
                key, z, a = (f[0], f[1]), float(f[2]), float(f[3])
            else:
                key, z, a = (f[0], f[1], f[2]), float(f[4]), float(f[5])
            rows.setdefault(key, []).append((z, a))
    return rows


for harness in ('field', 'poly'):
    base, new = load(harness, 'base'), load(harness, 'new')
    out = []
    for key in base:
        if key not in new:
            continue
        zb = statistics.median(z for z, _ in base[key])
        zn = statistics.median(z for z, _ in new[key])
        rb = statistics.median(z / a for z, a in base[key])
        rn = statistics.median(z / a for z, a in new[key])
        out.append((zn / zb, key, zb, zn, rb, rn))
    print(f'== {harness}: {len(out)} rows, runs per arm {len(next(iter(base.values())))}')
    ratios = sorted(r for r, *_ in out)
    print(f'new/base: min {ratios[0]:.3f} median {statistics.median(ratios):.3f} max {ratios[-1]:.3f}')
    show = out if harness == 'field' and '--all' in sys.argv else [o for o in out if abs(o[0] - 1) > 0.03]
    for r, key, zb, zn, rb, rn in sorted(show):
        print(f'{" ".join(key):32s} base {zb:10.3f} new {zn:10.3f} new/base {r:.3f}  vs ark: {rb:.3f} -> {rn:.3f}')
