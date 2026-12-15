#!/usr/bin/env python3
"""Zeebra ÷ grobx from `paired.sh` records, per repetition: ratios.py paired.jsonl[.gz]."""
import gzip
import json
import statistics
import sys
from collections import defaultdict


def main():
    path = sys.argv[1]
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as handle:
        rows = [json.loads(line) for line in handle if line.strip()]
    secs = defaultdict(dict)
    for r in rows:
        secs[(r['row'], r['workers'], r['rep'])][r['arm']] = r['secs']
    digests = {(r['row'], r['basis'][:8]) for r in rows if r['arm'] == 'zeebra'}
    print('Zeebra bases:', ', '.join(f'chain {row} {d}' for row, d in sorted(digests)))
    print()
    print('| Row | Workers | Zeebra (s) | grobx plain (s) | grobx default (s) | Zeebra ÷ plain | '
          'Zeebra ÷ default |')
    print('|---|--:|--:|--:|--:|--:|--:|')
    for row in (1, 2):
        for workers in (1, 8):
            cells = [v for (r, w, _), v in secs.items() if r == row and w == workers]
            if not cells:
                continue
            med = {arm: statistics.median(c[arm] for c in cells) for arm in cells[0]}
            plain = [c['zeebra'] / c['plain'] for c in cells]
            default = [c['zeebra'] / c['default'] for c in cells]
            print(f'| chain {row} | {workers} | {med["zeebra"]:.3f} | {med["plain"]:.4f} | '
                  f'{med["default"]:.4f} | {statistics.median(plain):.0f} '
                  f'({min(plain):.0f}–{max(plain):.0f}) | {statistics.median(default):.1f} '
                  f'({min(default):.1f}–{max(default):.1f}) |')


if __name__ == '__main__':
    main()
