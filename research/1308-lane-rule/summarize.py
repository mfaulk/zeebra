#!/usr/bin/env python3
"""Prints every figure of docs/research/f4-lane-rule.md: paired medians of arm / base per row."""
import gzip
import json
import statistics as st
from pathlib import Path

HERE = Path(__file__).resolve().parent

for name in ('train.jsonl.gz', 'controls.jsonl.gz'):
    rows = {}
    with gzip.open(HERE / name, 'rt') as f:
        for line in f:
            r = json.loads(line)
            rows.setdefault(r['row'], {}).setdefault(r['arm'], []).append(r)
    print(name)
    for row, arms in rows.items():
        base = arms.pop('base')
        cells = []
        for arm, runs in arms.items():
            assert len({x['digest'] for x in base + runs}) == 1, (row, arm)
            ratios = [x['call_ns'] / y['call_ns'] for x, y in zip(runs, base)]
            cells.append(f'min {arm:>3} {st.median(ratios):.3f} [{min(ratios):.3f}, {max(ratios):.3f}]')
        median = st.median(x['call_ns'] for x in base) / 1e9
        print(f'  {row:27} n={len(base)} base {median:7.3f} s  ' + '  '.join(cells))
