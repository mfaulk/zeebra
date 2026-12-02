#!/usr/bin/env python3
"""Prints every figure of docs/research/m37-f4-accumulator-profile.md from this directory."""
import gzip
import json
import statistics as st
from pathlib import Path

HERE = Path(__file__).resolve().parent


def lines(name):
    with gzip.open(HERE / name, 'rt') as f:
        return [json.loads(line) for line in f]


print('Stage shares of conventional F4, one worker')
for r in lines('stages.jsonl.gz'):
    t = r['total_ns']
    print(f'  {r["row"]:28} total {t / 1e9:7.2f} s  elimination {100 * r["elimination_ns"] / t:5.1f}%'
          f'  forward {100 * r["forward_ns"] / t:5.1f}%  symbolic {100 * r["symbolic_ns"] / t:4.1f}%')

print('\nAccumulator share of samples (samples.txt): every linalg::dense::accumulator frame')
shares = {}
section = ''
for line in (HERE / 'samples.txt').read_text().splitlines():
    if line.startswith('## '):
        section = line[3:]
        shares[section] = 0.0
    elif 'linalg::dense::accumulator' in line:
        shares[section] += float(line.split()[1].rstrip('%'))
for section, share in shares.items():
    print(f'  {section:62} {share:5.1f}%')

by = {}
for r in lines('lane-ab.jsonl.gz'):
    by.setdefault(r['row'], {}).setdefault(r['arm'], []).append(r)
print('\nprime64_lane A/B (lane / base, paired, medians)')
for row, arms in by.items():
    b, lane = arms['base'], arms['lane']
    assert len({x['digest'] for x in b + lane}) == 1
    assert len({x['row_operations'] for x in b + lane}) == 1
    call = [x['call_ns'] / y['call_ns'] for x, y in zip(lane, b)]
    fwd = [x['forward_ns'] / y['forward_ns'] for x, y in zip(lane, b)]
    print(f'  {row:28} n={len(call)}  base {st.median(x["call_ns"] for x in b) / 1e9:6.2f} s'
          f'  call {st.median(call):.3f} [{min(call):.3f}, {max(call):.3f}]  forward {st.median(fwd):.3f}')
