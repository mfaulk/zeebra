#!/usr/bin/env python3
"""Tables for the grobx 0.155.1 against 0.202.1 read (#1549).

    table.py extract JOB_DIR records.jsonl.gz    one line per attempt, from the job's journal
    table.py tables records.jsonl.gz             the tables in tables.md

A cell's figure is the median of the in-process solve time over its attempts that completed and
were not flagged contaminated: `solve_ns` for a grobx arm, `call_ns` for Zeebra. A ratio is a ratio
of medians. "Best" is the smaller of an engine's medians at 1 and at 16 threads.
"""
import collections
import gzip
import json
import statistics
import sys

GROBX = ('grobx-0155', 'grobx-0202', 'grobx-0155-gated', 'grobx-0202-exact', 'grobx-0202-t16',
         'grobx-0202-exact-t16')
ARMS = GROBX + ('zeebra-exact@1', 'zeebra-exact@16')


def extract(job, out):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged = set()
    for r in rows:
        if r['kind'] == 'stop':
            flagged |= set(r['values'].get('contamination', {}).get('flagged', {}))
    verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
    with gzip.open(out, 'wt') as sink:
        for e in (r for r in rows if r['kind'] == 'exit'):
            c = e['cell']
            zeebra = c['arm'] == 'zeebra-exact'
            record = dict(instance=c['instance'], workers=c['workers'],
                          arm=f"zeebra-exact@{c['workers']}" if zeebra else c['arm'],
                          attempt=verdict.get(e['digest']),
                          flagged=verdict.get(e['digest']) in flagged)
            try:
                text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
                rec = json.loads(text.splitlines()[-1])
            except (OSError, ValueError, IndexError):
                rec = {}
            if zeebra:
                record.update(ns=rec.get('call_ns'), digest=rec.get('basis_sha256'), stopped=None)
            else:
                record.update(ns=rec.get('solve_ns'), digest=rec.get('basis_reduced_v1'),
                              stopped=rec.get('stopped'), version=rec.get('version'),
                              stats=rec.get('stats'))
            record['call_peak_rss_bytes'] = rec.get('call_peak_rss_bytes')
            sink.write(json.dumps(record, sort_keys=True) + '\n')


def tables(path):
    cells = collections.defaultdict(list)
    dropped = collections.Counter()
    for line in gzip.open(path, 'rt'):
        r = json.loads(line)
        if r['flagged']:
            dropped['contaminated'] += 1
        elif r['ns'] is None or r['digest'] is None or r['stopped']:
            dropped['stopped or incomplete'] += 1
        else:
            cells[(r['instance'], r['arm'])].append(r)
    instances = sorted({k[0] for k in cells}, key=lambda i: i.split('/'))

    def med(inst, arm, key='ns'):
        values = [r[key] for r in cells.get((inst, arm), []) if r[key] is not None]
        return statistics.median(values) if values else None

    def seconds(inst, arm):
        m = med(inst, arm)
        return None if m is None else m / 1e9

    def best(inst, one, many):
        both = [s for s in (seconds(inst, one), seconds(inst, many)) if s is not None]
        return min(both) if both else None

    def show(x, digits=2):
        return '–' if x is None else f'{x:.{digits}f}'

    def over(x, y):
        return None if x is None or y is None else x / y

    def name(inst):
        field, row = inst.split('/')
        return f'`{row}@{field}`'

    def table(title, heads, line):
        print(f'\n## {title}\n')
        print('| Row | ' + ' | '.join(heads) + ' |')
        print('|---|' + '--:|' * len(heads))
        for inst in instances:
            print(f'| {name(inst)} | ' + ' | '.join(line(inst)) + ' |')

    table('Seconds, median', [f'`{a}`' for a in ARMS] + ['n', 'Digests'],
          lambda i: [show(seconds(i, a)) for a in ARMS]
          + [str(min(len(cells.get((i, a), [])) for a in ARMS)),
             str(len({r['digest'] for a in ARMS for r in cells.get((i, a), [])}))])

    pairs = (('0.202 ÷ 0.155, default', 'grobx-0202', 'grobx-0155'),
             ('`exact_reduction` ÷ gated', 'grobx-0202-exact', 'grobx-0155-gated'),
             ('0.202 default, 16 ÷ 1', 'grobx-0202-t16', 'grobx-0202'),
             ('0.202 exact, 16 ÷ 1', 'grobx-0202-exact-t16', 'grobx-0202-exact'),
             ('Zeebra, 16 ÷ 1', 'zeebra-exact@16', 'zeebra-exact@1'))
    table('grobx against itself, and each engine across threads', [p[0] for p in pairs],
          lambda i: [show(over(seconds(i, a), seconds(i, b)), 3) for _, a, b in pairs])

    zeebra_best = lambda i: best(i, 'zeebra-exact@1', 'zeebra-exact@16')
    scores = (
        ('E: Zeebra@1 ÷ exact@1', lambda i: over(seconds(i, 'zeebra-exact@1'), seconds(i, 'grobx-0202-exact'))),
        ('D: Zeebra@1 ÷ default@1', lambda i: over(seconds(i, 'zeebra-exact@1'), seconds(i, 'grobx-0202'))),
        ('Zeebra@16 ÷ exact@16', lambda i: over(seconds(i, 'zeebra-exact@16'), seconds(i, 'grobx-0202-exact-t16'))),
        ('Zeebra@16 ÷ default@16', lambda i: over(seconds(i, 'zeebra-exact@16'), seconds(i, 'grobx-0202-t16'))),
        ('Best ÷ best, exact', lambda i: over(zeebra_best(i), best(i, 'grobx-0202-exact', 'grobx-0202-exact-t16'))),
        ('Best ÷ best, default', lambda i: over(zeebra_best(i), best(i, 'grobx-0202', 'grobx-0202-t16'))),
    )
    table('Zeebra ÷ grobx 0.202.1', [s[0] for s in scores],
          lambda i: [show(f(i), 3) for _, f in scores])

    peak_arms = ('grobx-0155', 'grobx-0202', 'grobx-0202-t16', 'grobx-0202-exact-t16',
                 'zeebra-exact@1', 'zeebra-exact@16')

    def mib(inst, arm):
        m = med(inst, arm, 'call_peak_rss_bytes')
        return None if m is None else m / (1 << 20)

    table('Peak resident memory at return, MiB, median', [f'`{a}`' for a in peak_arms],
          lambda i: [show(mib(i, a), 0) for a in peak_arms])

    print('\n## Ranges\n')
    for field in sorted({i.split('/')[0] for i in instances}):
        rows = [i for i in instances if i.startswith(field + '/')]
        for label, f in [(p[0], lambda i, p=p: over(seconds(i, p[1]), seconds(i, p[2]))) for p in pairs] + list(scores):
            values = [(f(i), i) for i in rows if f(i) is not None]
            low, high = min(values), max(values)
            print(f'- `{field}`, {label}: {low[0]:.3f} ({low[1].split("/")[1]}) to '
                  f'{high[0]:.3f} ({high[1].split("/")[1]})')
    print(f'\nAttempts: {sum(len(v) for v in cells.values())} read; left out: '
          f'{dict(dropped) or "none"}.')


if __name__ == '__main__':
    if sys.argv[1] == 'extract':
        extract(sys.argv[2], sys.argv[3])
    else:
        tables(sys.argv[2])
