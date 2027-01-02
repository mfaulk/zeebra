#!/usr/bin/env python3
"""Summarize ab-2767.py records: median ms per arm and median paired ratio lane4/main with a
95% bootstrap interval, for the pair update (pairs_ns) and the whole call (call_ns)."""
import json
import random
import statistics
import sys
from collections import defaultdict

recs = [json.loads(l) for l in open(sys.argv[1])]
cells = defaultdict(lambda: defaultdict(dict))
for r in recs:
    cells[(r['row'], r['workers'])][r['rep']][r['arm']] = r


def boot(ratios, n=4000):
    rng = random.Random(0)
    meds = sorted(statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(n))
    return meds[int(0.025 * n)], meds[int(0.975 * n) - 1]


bad = []
print('| Row | Workers | Pairs | Pair update main / four-lane (ms) | Ratio [95%] | Call main / four-lane (ms) | Ratio [95%] |')
print('|---|--:|--:|--:|--:|--:|--:|')
for (row, w), reps in cells.items():
    pairs = [(v['main'], v['lane4']) for v in reps.values() if 'main' in v and 'lane4' in v
             and v['main'].get('call_ns') and v['lane4'].get('call_ns')]
    for a, b in pairs:
        if a['basis'] != b['basis']:
            bad.append((row, w, 'basis'))
        ca = {k: v for k, v in (a['counters'] or {}).items() if not k.endswith('_ns') and k != 'pair_lcms'}
        cb = {k: v for k, v in (b['counters'] or {}).items() if not k.endswith('_ns') and k != 'pair_lcms'}
        diff = sorted(k for k in set(ca) | set(cb) if ca.get(k) != cb.get(k))
        if diff:
            bad.append((row, w, diff))
    out = []
    for key in ('pairs_ns', 'call_ns'):
        m = statistics.median(a[key] for a, _ in pairs) / 1e6
        l = statistics.median(b[key] for _, b in pairs) / 1e6
        ratios = [b[key] / a[key] for a, b in pairs]
        lo, hi = boot(ratios)
        out.append(f'{m:.2f} / {l:.2f} | {statistics.median(ratios):.3f} [{lo:.3f}, {hi:.3f}]')
    print(f'| {row} | {w} | {len(pairs)} | ' + ' | '.join(out) + ' |')
print()
print('differences:', sorted(set(map(str, bad))) or 'none')
