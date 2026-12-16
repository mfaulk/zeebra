#!/usr/bin/env python3
"""Summarize x86.sh's records: equality across arms, heap peaks, the largest batch's reducer
block, and median wall ratios with their ranges. Usage: x86_summary.py <x86.jsonl[.gz]>"""
import gzip
import json
import statistics
import sys
from collections import defaultdict

KEYS = (
    'basis_sha256', 'elements', 'basis_terms', 'batches', 'lane_batches',
    'coefficient_products', 'reducer_rows', 'targets', 'signature_basis_terms',
    'peak_pending', 'interreduction_nonzeros', 'interreduction_columns',
)
MIB = 2**20

path = sys.argv[1]
opener = gzip.open if path.endswith('.gz') else open
with opener(path, 'rt') as f:
    text = f.read()
# The example prints its record across lines, so the file is a stream of objects.
records, at, decoder = [], 0, json.JSONDecoder()
while at < len(text):
    if text[at].isspace():
        at += 1
        continue
    r, at = decoder.raw_decode(text, at)
    records.append(r)
runs = defaultdict(list)
for r in records:
    rec = r['record']
    runs[(rec['row'], rec['workers'], r['arm'])].append((r['round'], rec))

cells = sorted({(row, w) for row, w, _ in runs}, key=lambda c: (c[1], c[0]))
print('| Row | Workers | Heap peak off (MiB) | on (MiB) | Cut | Largest serial lane block off → on (MiB) '
      '| head on ÷ off | head on ÷ base off | head off ÷ base off | base on ÷ off |')
print('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
for row, w in cells:
    arms = {a: runs[(row, w, a)] for a in ('base-off', 'base-on', 'head-off', 'head-on')}
    if not all(arms.values()):
        continue
    first = arms['base-off'][0][1]
    for arm, rs in arms.items():
        for _, rec in rs:
            bad = [k for k in KEYS if rec[k] != first[k]]
            if bad:
                raise SystemExit(f'{row} {w} {arm}: {bad} differ')
    peaks = {a: {rec['heap_peak_bytes'] for _, rec in rs} for a, rs in arms.items()}
    off, on = max(peaks['head-off']), max(peaks['head-on'])

    def block(rec):
        lane = [h for h in rec['held'] if h['lane']]
        return max((h['reducers'] for h in lane), default=0)

    b_off, b_on = block(arms['head-off'][0][1]), block(arms['head-on'][0][1])

    def ratio(num, den):
        by_round = {}
        for rnd, rec in arms[den]:
            by_round[rnd] = rec['call_ns']
        xs = sorted(rec['call_ns'] / by_round[rnd] for rnd, rec in arms[num] if rnd in by_round)
        return f'{statistics.median(xs):.3f} ({xs[0]:.2f}–{xs[-1]:.2f})'

    print(f'| `{row}` | {w} | {off / MIB:.1f} | {on / MIB:.1f} | {1 - on / off:.1%} '
          f'| {b_off / MIB:.1f} → {b_on / MIB:.1f} | {ratio("head-on", "head-off")} '
          f'| {ratio("head-on", "base-off")} | {ratio("head-off", "base-off")} '
          f'| {ratio("base-on", "base-off")} |')
loads = [float(r['load']) for r in records]
print(f'\nload average over the runs: {min(loads):.1f}–{max(loads):.1f}, median '
      f'{statistics.median(loads):.1f}')
