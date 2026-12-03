#!/usr/bin/env python3
"""msolve's process walls straight from a bench-job journal (#1425), without parsing a basis.

    msolve_walls.py JOB_DIR r-5.jsonl.gz [r-3.jsonl.gz ...]

One attempt a cell. A cell is a timeout when the attempt's verdict is not `ok`. The Zeebra column is
the median `call_ns` of `zeebra-exact` at the same worker count in the given records.
"""
import collections
import gzip
import json
import statistics
import sys

job, score_files = sys.argv[1], sys.argv[2:]
rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
status = {r['exit_digest']: r['status'] for r in rows if r['kind'] == 'verdict'}
walls = {}
for e in (r for r in rows if r['kind'] == 'exit'):
    c = e['cell']
    ok = status.get(e['digest']) == 'ok'
    walls[(c['instance'], c['arm'], c['workers'])] = e['metadata']['wall_seconds'] if ok else None
zeebra = collections.defaultdict(list)
for path in score_files:
    for r in map(json.loads, gzip.open(path, 'rt')):
        if r['arm'] == 'zeebra-exact' and r['status'] == 'complete' and not r.get('contaminated'):
            zeebra[(r['id'], r['workers'])].append(r['call_ns'] / 1e9)


def cell(value):
    return 'timeout' if value is None else f'{value:.2f}'


print('| Row | w | Zeebra exact (s) | msolve exact (s) | msolve 2⁻⁴² (s) | msolve 2⁻⁴⁴ (s) | '
      'Zeebra ÷ msolve exact | Zeebra ÷ msolve 2⁻⁴⁴ |')
print('|---|--:|--:|--:|--:|--:|--:|--:|')
for inst in sorted({k[0] for k in walls}):
    field, row = inst.split('/')
    for w in (1, 16):
        arms = {a: walls.get((inst, a, w), 'unread') for a in ('msolve-exact', 'msolve-prob-42', 'msolve-prob-44')}
        if all(v == 'unread' for v in arms.values()):
            continue
        z = statistics.median(zeebra[(f'{row}@{field}', w)])

        def show(v):
            return 'not reached' if v == 'unread' else cell(v)

        def over(v):
            return '—' if v in (None, 'unread') else f'{z / v:.2f}'

        print(f"| `{row}@{field}` | {w} | {z:.2f} | {show(arms['msolve-exact'])} | {show(arms['msolve-prob-42'])} | "
              f"{show(arms['msolve-prob-44'])} | {over(arms['msolve-exact'])} | {over(arms['msolve-prob-44'])} |")
