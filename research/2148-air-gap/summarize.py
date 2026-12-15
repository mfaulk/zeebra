#!/usr/bin/env python3
"""Medians and stage shares of the #2148 m34_matrix records: summarize.py records.jsonl[.gz]."""
import gzip
import json
import statistics
import sys
from collections import defaultdict

REMAINDER = ['setup_ns', 'pairs_ns', 'update_ns', 'criteria_ns', 'selection_ns', 'other_ns']
NAMED = ['symbolic_ns', 'construction_ns', 'elimination_ns', 'extraction_ns', 'interreduction_ns']


def records(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as handle:
        return [json.loads(line) for line in handle if line.strip()]


def main():
    cells = defaultdict(list)
    for record in records(sys.argv[1]):
        cells[record['label']].append(record)
    print('| Cell | n | Call (s), median | Range (s) | Peak RSS (GB) | Basis |')
    print('|---|--:|--:|---|--:|---|')
    for label, rows in sorted(cells.items()):
        calls = [r['call_ns'] / 1e9 for r in rows]
        digests = {r['basis_sha256'][:8] for r in rows}
        rss = max(r['peak_rss_bytes'] for r in rows) / 1e9
        print(f'| {label} | {len(rows)} | {statistics.median(calls):.3f} | '
              f'{min(calls):.3f}–{max(calls):.3f} | {rss:.2f} | {",".join(sorted(digests))} |')
    print()
    staged = {k: v for k, v in sorted(cells.items()) if 'stages' in v[0]}
    print('| Stage, share of the staged call | ' + ' | '.join(staged) + ' |')
    print('|---|' + '--:|' * len(staged))
    for key in NAMED + REMAINDER:
        shares = []
        for rows in staged.values():
            values = []
            for r in rows:
                source = r['stages'] if key in NAMED else r['remainder_stages']
                values.append(source[key] / r['call_ns'])
            shares.append(f'{100 * statistics.median(values):.1f}%')
        print(f'| {key[:-3]} | ' + ' | '.join(shares) + ' |')


if __name__ == '__main__':
    main()
