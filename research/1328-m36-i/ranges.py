#!/usr/bin/env python3
"""#1328: the ranges the M36 report (§13) states, recomputed from the records. Run from the repo root."""
import gzip
import json
import statistics
from collections import defaultdict

I, A = 'research/1328-m36-i/', 'research/1321-m36-a/'


def medians(paths):
    times = defaultdict(list)
    for path in paths:
        for line in gzip.open(path, 'rt'):
            r = json.loads(line)
            if r['status'] == 'complete' and not r.get('contaminated'):
                times[(r['id'], r['arm'], r['workers'])].append((r['call_ns'] or r['process_wall_ns']) / 1e9)
    return {k: statistics.median(v) for k, v in times.items()}


def span(m, rows, a, b, label):
    v = sorted(m[(r, *a)] / m[(r, *b)] for r in rows if (r, *a) in m and (r, *b) in m)
    print(f'{label}: {v[0]:.2f}–{v[-1]:.2f} on {len(v)} rows')


def main():
    m = medians([I + 'r-5.jsonl.gz', I + 'long.jsonl.gz', I + 'comparands.jsonl.gz'])
    rows = sorted({k[0] for k in m})
    print('untouched rows at ZF')
    span(m, rows, ('zeebra-prob', 1), ('grobx', 1), 'probabilistic ÷ grobx default, 1 worker')
    span(m, rows, ('zeebra-prob', 16), ('zeebra-exact', 16), 'probabilistic ÷ exact, 16 workers')
    span(m, rows, ('groebner-jl-certified', 1), ('zeebra-exact', 1), 'Groebner.jl certified ÷ exact, 1')
    span(m, rows, ('groebner-jl-certified', 1), ('groebner-jl-certified', 16), 'Groebner.jl certified, 1 ÷ 16')
    span(m, rows, ('groebner-jl', 1), ('grobx', 1), 'Groebner.jl default ÷ grobx default, 1')
    under = {r: m[(r, 'groebner-jl', 16)] / m[(r, 'grobx', 1)] for r in rows if (r, 'groebner-jl', 16) in m}
    print('Groebner.jl default at 16 ÷ grobx at 1, below 1:',
          ', '.join(f'{r} {x:.2f}' for r, x in under.items() if x < 1))
    for family in ('eco', 'noon'):
        span(m, [r for r in rows if r.startswith(family)], ('zeebra-exact', 1), ('zeebra-exact', 16),
             f'exact, 1 ÷ 16 workers, {family}')
    m = medians([A + 'r-5.jsonl.gz', A + 'long.jsonl.gz', I + 'comparands-msolve.jsonl.gz'])
    rows = sorted({k[0] for k in m if k[0].endswith('@m31')})
    print('31-bit development rows (Zeebra and grobx at Z0)')
    span(m, rows, ('msolve-exact', 1), ('zeebra-exact', 1), 'msolve exact ÷ exact, 1')
    span(m, rows, ('msolve-prob-44', 1), ('grobx', 1), 'msolve -l 44 ÷ grobx default, 1')
    span(m, rows, ('msolve-prob-42', 1), ('grobx', 1), 'msolve -l 42 ÷ grobx default, 1')
    quick = {}
    for arm in ('zeebra-exact', 'grobx'):
        quick[arm] = sorted(m[(r.replace('@m31', '@w59'), arm, 1)] / m[(r, arm, 1)] for r in rows
                            if not r.startswith('noon') and (r, arm, 1) in m
                            and (r.replace('@m31', '@w59'), arm, 1) in m)
        print(f'{arm}: 2^64-59 time ÷ 2^31-1 time, off Noon: {quick[arm][0]:.2f}–{quick[arm][-1]:.2f}')


if __name__ == '__main__':
    main()
