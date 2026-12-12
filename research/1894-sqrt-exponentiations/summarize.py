"""Median Zeebra time and median zeebra/ark ratio per arm, for the rows the change can move.

usage: python3 summarize.py raw
"""
import glob
import statistics
import sys

for arm in ('base', 'new'):
    rows = {}
    for path in sorted(glob.glob(f'{sys.argv[1]}/sqrt-{arm}-*.tsv')):
        for line in open(path):
            f = line.rstrip('\n').split('\t')
            if len(f) > 4 and f[0] != 'field':
                rows.setdefault((f[0], f[1]), []).append((float(f[2]), float(f[3])))
    for key in sorted(rows):
        if key[1] in ('sqrt', 'pow', 'mul', 'inverse'):
            zeebra = statistics.median(z for z, _ in rows[key])
            ratio = statistics.median(z / a for z, a in rows[key])
            print(f'{arm}\t{key[0]}\t{key[1]}\t{zeebra:.1f} ns\tzeebra/ark {ratio:.3f}')
