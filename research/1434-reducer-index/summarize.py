#!/usr/bin/env python3
"""Prints every figure of docs/research/m37-reducer-index.md from counts.jsonl.gz and ab.jsonl.gz."""
import gzip
import json
import statistics as st
from pathlib import Path

HERE = Path(__file__).resolve().parent


def lines(name):
    with gzip.open(HERE / name, 'rt') as f:
        return [json.loads(line) for line in f]


counts = {(r['arm'], r['row']): r for r in lines('counts.jsonl.gz')}
rows = list(dict.fromkeys(row for _, row in counts))
print('Counts (usage build): masks or index entries examined per reducer lookup')
for row in rows:
    b, i = counts['base', row], counts['index', row]
    assert b['reducer_lookups'] == i['reducer_lookups']
    same = b['basis_m33'] == i['basis_m33'] and b['statistics'] == i['statistics']
    per_b = b['reducer_scanned'] / b['reducer_lookups']
    per_i = i['reducer_scanned'] / i['reducer_lookups']
    print(f'  {row:16} lookups {b["reducer_lookups"]:>10,}  per lookup {per_b:7.1f} -> {per_i:6.1f}'
          f'  ({per_b / per_i:4.1f}x fewer)  basis and statistics {"identical" if same else "DIFFER"}')

by = {}
for r in lines('ab.jsonl.gz'):
    by.setdefault(r['row'], {}).setdefault(r['arm'], []).append(r)
print('\nTimed A/B (index / base, paired by repetition, medians)')
for row, arms in by.items():
    b, i = arms['base'], arms['index']
    call = [x['call_ns'] / y['call_ns'] for x, y in zip(i, b)]
    sym = [x['symbolic_ns'] / y['symbolic_ns'] for x, y in zip(i, b)]
    assert len({x['digest'] for x in b + i}) == 1
    print(f'  {row:16} n={len(call)}  base {st.median(x["call_ns"] for x in b) / 1e9:7.3f} s'
          f'  call {st.median(call):.3f} [{min(call):.3f}, {max(call):.3f}]'
          f'  symbolic stage {st.median(sym):.3f}')
