#!/usr/bin/env python3
"""Package I's memory table (#1425): the library's peak at Z0 and ZF against grobx's at return.

    memory_table.py JOB_DIR GROBX_CALL_PEAK.jsonl

Reads each attempt's own record from a bench-job journal. Peaks are medians of
`call_peak_rss_bytes`; the time ratio is the median of `call_ns`, ZF arm over Z0. Contaminated
attempts are left out of the time medians.
"""
import collections
import gzip
import json
import statistics
import sys

MIB = 1 << 20
job, grobx_path = sys.argv[1], sys.argv[2]
rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
flagged = set()
for r in rows:
    if r['kind'] == 'stop':
        flagged = set(r['values'].get('contamination', {}).get('flagged', {}))
verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
cells = collections.defaultdict(list)
for e in (r for r in rows if r['kind'] == 'exit'):
    text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip().splitlines()
    rec = json.loads(text[-1])
    rec['flagged'] = verdict.get(e['digest']) in flagged
    c = e['cell']
    cells[(c['instance'], c['arm'])].append(rec)
grobx = collections.defaultdict(list)
for line in open(grobx_path):
    r = json.loads(line)
    grobx[r['id']].append(r['call_peak_rss_bytes'])


def peak(inst, arm):
    return statistics.median(r['call_peak_rss_bytes'] for r in cells[(inst, arm)]) / MIB


def time(inst, arm):
    clean = [r['call_ns'] for r in cells[(inst, arm)] if not r['flagged']]
    return statistics.median(clean) / 1e9, len(clean)


print('| Row | grobx at return | Z0 | ZF | ZF, column basis | M at Z0 | M at ZF | M, column basis | '
      'Call ZF ÷ Z0 | Column basis ÷ Z0 | Digests |')
print('|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|')
for inst in sorted({k[0] for k in cells}):
    field, row = inst.split('/')
    g = statistics.median(grobx[f'{row}@{field}']) / MIB
    p = {a: peak(inst, a) for a in ('z0', 'zf', 'zf-columns')}
    t = {a: time(inst, a)[0] for a in p}
    n = min(time(inst, a)[1] for a in p)
    digests = {r['digest'] for a in p for r in cells[(inst, a)]}
    print(f"| `{row}@{field}` | {g:.0f} | {p['z0']:.0f} | {p['zf']:.0f} | {p['zf-columns']:.0f} | "
          f"{p['z0'] / g:.2f} | {p['zf'] / g:.2f} | {p['zf-columns'] / g:.2f} | "
          f"{t['zf'] / t['z0']:.3f} | {t['zf-columns'] / t['z0']:.3f} | {len(digests)} (n ≥ {n}) |")
