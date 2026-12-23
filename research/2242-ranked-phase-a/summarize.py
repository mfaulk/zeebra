#!/usr/bin/env python3
"""#2242: the table of `runs.jsonl.gz`: per row, each arm's median call and the median, least and
greatest of its per-repetition ratios to `main-off`. Fails unless a row has one basis digest."""
import gzip
import json
import pathlib
import statistics

HERE = pathlib.Path(__file__).resolve().parent
rows = {}
for line in gzip.open(HERE / 'runs.jsonl.gz', 'rt'):
    r = json.loads(line)
    assert r['status'] == 'complete', r
    rows.setdefault(r['id'], {}).setdefault(r['arm'], []).append(r)
print('| Row | Reps | Off (s) | On, `main` (s) | ÷ off | Band rows | On, fix (s) | ÷ off | Band rows |')
print('|---|--:|--:|--:|--:|--:|--:|--:|--:|')
for rid, arms in rows.items():
    assert len({r['basis_sha256'] for a in arms.values() for r in a}) == 1, rid
    off = sorted(arms['main-off'], key=lambda r: r['rep'])
    cells = [f'`{rid}`', str(len(off)), f"{statistics.median(r['call_ns'] for r in off) / 1e9:.3f}"]
    for name in ('main-on', 'fix-on'):
        arm = sorted(arms[name], key=lambda r: r['rep'])
        ratios = [a['call_ns'] / o['call_ns'] for a, o in zip(arm, off)]
        cells += [f"{statistics.median(r['call_ns'] for r in arm) / 1e9:.3f}",
                  f'{statistics.median(ratios):.3f} [{min(ratios):.3f}, {max(ratios):.3f}]',
                  f"{arm[0]['band_rows']:,}"]
    print('| ' + ' | '.join(cells) + ' |')
