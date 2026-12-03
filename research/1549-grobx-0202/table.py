#!/usr/bin/env python3
"""Tables for the grobx 0.155.1 against 0.202.1 read (#1549), from the job's journal.

    table.py JOB_DIR

Medians of the in-process solve time over the attempts that completed and were not flagged
contaminated: `solve_ns` for a grobx arm, `call_ns` for Zeebra. A ratio is a ratio of medians.
"""
import collections
import gzip
import json
import statistics
import sys

GROBX = ('grobx-0155', 'grobx-0202', 'grobx-0155-gated', 'grobx-0202-exact', 'grobx-0202-t16',
         'grobx-0202-exact-t16')


def load(job):
    rows = [json.loads(line) for line in open(f'{job}/journal/journal.jsonl')]
    flagged = set()
    for r in rows:
        if r['kind'] == 'stop':
            flagged = set(r['values'].get('contamination', {}).get('flagged', {}))
    verdict = {r['exit_digest']: r['details']['attempt_id'] for r in rows if r['kind'] == 'verdict'}
    cells = collections.defaultdict(list)
    dropped = collections.Counter()
    for e in (r for r in rows if r['kind'] == 'exit'):
        c = e['cell']
        arm = c['arm'] if c['arm'] != 'zeebra-exact' else f"zeebra-exact@{c['workers']}"
        if verdict.get(e['digest']) in flagged:
            dropped['contaminated'] += 1
            continue
        try:
            text = gzip.open(f"{job}/journal/blobs/{e['stdout']}.gz", 'rt').read().strip()
            rec = json.loads(text.splitlines()[-1])
        except (OSError, ValueError, IndexError):
            dropped['no record'] += 1
            continue
        if arm.startswith('zeebra'):
            seconds, digest = rec.get('call_ns'), rec.get('digest')
        else:
            seconds, digest = rec.get('solve_ns'), rec.get('basis_reduced_v1')
            if rec.get('stopped'):
                seconds = None
        if seconds is None or digest is None:
            dropped['stopped or incomplete'] += 1
            continue
        cells[(c['instance'], arm)].append((seconds / 1e9, digest, rec.get('call_peak_rss_bytes')))
    return cells, dropped


def main():
    cells, dropped = load(sys.argv[1])
    instances = sorted({k[0] for k in cells}, key=lambda i: (i.split('/')[0], i.split('/')[1]))
    arms = GROBX + ('zeebra-exact@1', 'zeebra-exact@16')

    def med(inst, arm, index=0):
        values = [v[index] for v in cells.get((inst, arm), []) if v[index] is not None]
        return statistics.median(values) if values else None

    def show(x, digits=2):
        return '–' if x is None else f'{x:.{digits}f}'

    def ratio(inst, a, b):
        x, y = med(inst, a), med(inst, b)
        return None if x is None or y is None else x / y

    print('## Seconds, median\n')
    print('| Row | ' + ' | '.join(f'`{a}`' for a in arms) + ' | n | Digests |')
    print('|---|' + '--:|' * (len(arms) + 2))
    for inst in instances:
        field, row = inst.split('/')
        n = min((len(cells.get((inst, a), [])) for a in arms), default=0)
        digests = {v[1] for a in arms for v in cells.get((inst, a), [])}
        print(f'| `{row}@{field}` | ' + ' | '.join(show(med(inst, a)) for a in arms)
              + f' | {n} | {len(digests)} |')

    pairs = (('0.202 ÷ 0.155, default', 'grobx-0202', 'grobx-0155'),
             ('`exact_reduction` ÷ gated', 'grobx-0202-exact', 'grobx-0155-gated'),
             ('0.202 default: 16 threads ÷ 1', 'grobx-0202-t16', 'grobx-0202'),
             ('0.202 exact: 16 threads ÷ 1', 'grobx-0202-exact-t16', 'grobx-0202-exact'),
             ('Zeebra@1 ÷ 0.202 exact@1', 'zeebra-exact@1', 'grobx-0202-exact'),
             ('Zeebra@16 ÷ 0.202 exact@16', 'zeebra-exact@16', 'grobx-0202-exact-t16'),
             ('Zeebra@1 ÷ 0.202 default@1', 'zeebra-exact@1', 'grobx-0202'),
             ('Zeebra@16 ÷ 0.202 default@16', 'zeebra-exact@16', 'grobx-0202-t16'))
    print('\n## Ratios of medians\n')
    print('| Row | ' + ' | '.join(p[0] for p in pairs) + ' |')
    print('|---|' + '--:|' * len(pairs))
    for inst in instances:
        field, row = inst.split('/')
        print(f'| `{row}@{field}` | ' + ' | '.join(show(ratio(inst, a, b), 3) for _, a, b in pairs)
              + ' |')

    print('\n## Peak resident memory at return, MiB, median\n')
    peak_arms = ('grobx-0155', 'grobx-0202', 'grobx-0202-t16', 'zeebra-exact@1', 'zeebra-exact@16')
    print('| Row | ' + ' | '.join(f'`{a}`' for a in peak_arms) + ' |')
    print('|---|' + '--:|' * len(peak_arms))
    for inst in instances:
        field, row = inst.split('/')
        print(f'| `{row}@{field}` | ' + ' | '.join(
            show(None if med(inst, a, 2) is None else med(inst, a, 2) / (1 << 20), 0)
            for a in peak_arms) + ' |')
    print(f'\nAttempts left out: {dict(dropped) or "none"}.')


if __name__ == '__main__':
    main()
