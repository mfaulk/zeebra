#!/usr/bin/env python3
"""tables.md for #1787's bench-host stage: `tables.py > tables.md`, run from this directory.

Paired ratios come from the `w<N>` files: inside one repetition the three arms run back to back,
so a ratio is taken per repetition and the table gives the median and the range. Elimination
throughput divides the census's one-worker work (Zeebra's coefficient products, grobx's
subtraction charges; neither is the other's unit) by the elimination clock: Zeebra's from the
`s<N>` files (`--stages`, one repetition), grobx's from its own report in the `g<N>` files (one
repetition; `timing.py` keeps the report only under `--stages`).
"""
from collections import defaultdict
from pathlib import Path
import runpy
import statistics

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE.parent / 'summarize.py'))
lines, load_census, parse_report = shared['lines'], shared['load_census'], shared['parse_report']
WORKERS = (1, 8, 32)
ARMS = ('zeebra', 'zeebra-lane16', 'grobx')


def attempts(prefix):
    return [a for w in WORKERS for a in lines(HERE / f'{prefix}{w}.jsonl.gz') if not a.get('header')]


def spread(values):
    return f'{statistics.median(values):.2f} ({min(values):.2f}–{max(values):.2f})'


def table(header, rows):
    print('| ' + ' | '.join(header) + ' |')
    print('|---|' + '---:|' * (len(header) - 1))
    for row in rows:
        print('| ' + ' | '.join(f'{v:.2f}' if isinstance(v, float) else str(v) for v in row) + ' |')
    print()


def grobx_elimination(reply):
    rounds = [r for run in parse_report(reply['report'])['runs'] for r in run['rounds']]
    return sum(r['stages_seconds']['reduce'] + r['stages_seconds']['backsub'] for r in rounds)


def main():
    census = load_census(HERE / 'census.jsonl.gz')
    work = {row['id']: (row['zeebra']['counters']['coefficient_products'],
                        parse_report(row['grobx']['report'])['totals']['subtracted_entry_charges'])
            for row in census}
    timed = attempts('w')
    cells, by_rep = defaultdict(list), defaultdict(dict)
    for a in timed:
        cells[(a['row'], a['workers'], a['arm'])].append(a)
        by_rep[(a['row'], a['workers'], a['repetition'])][a['arm']] = a['call_ns']
    digests = {(a['row'], a['reply'].get('digest') or a['reply'].get('basis_digest')) for a in timed}
    rows = list(dict.fromkeys(a['row'] for a in timed))
    print('<!-- generated: tables.py > tables.md -->\n')
    print(f'{len(timed)} timed attempts, {len(digests)} distinct (row, digest) pairs over '
          f'{len(rows)} rows.\n')

    print('## Paired ratios (median and range over five repetitions)\n')
    body = []
    for row in rows:
        for w in WORKERS:
            reps = [v for (r, ww, _), v in by_rep.items() if r == row and ww == w and len(v) == 3]
            med = {arm: statistics.median(a['call_ns'] for a in cells[(row, w, arm)]) / 1e9
                   for arm in ARMS}
            team = sorted({str(a['reply'].get('team')) for a in cells[(row, w, 'zeebra')]})
            body.append([row, w, len(reps), med['zeebra'], med['zeebra-lane16'], med['grobx'],
                         spread([v['zeebra'] / v['grobx'] for v in reps]),
                         spread([v['zeebra-lane16'] / v['grobx'] for v in reps]),
                         spread([v['zeebra'] / v['zeebra-lane16'] for v in reps]), ','.join(team)])
    table(['Row', 'Workers', 'Reps', 'Zeebra (s)', '`--lane16` (s)', 'grobx (s)', 'Zeebra ÷ grobx',
           'lane16 ÷ grobx', 'Zeebra ÷ lane16', 'team'], body)

    print('## Speedup over one worker (median call)\n')
    body = []
    for row in rows:
        med = {(arm, w): statistics.median(a['call_ns'] for a in cells[(row, w, arm)])
               for arm in ARMS for w in WORKERS}
        body.append([row] + [med[(arm, 1)] / med[(arm, w)] for arm in ARMS for w in WORKERS[1:]])
    table(['Row'] + [f'{arm} ×{w}' for arm in ARMS for w in WORKERS[1:]], body)

    print('## Peak resident memory (GiB, median)\n')
    body = [[row, w] + [statistics.median(a['peak_rss_bytes'] for a in cells[(row, w, arm)]) / 2**30
                        for arm in ARMS] for row in rows for w in WORKERS]
    table(['Row', 'Workers', 'Zeebra', '`--lane16`', 'grobx'], body)

    print('## Elimination clock and throughput\n')
    staged = {(a['row'], a['workers'], a['arm']): a for a in attempts('s')}
    reported = {(a['row'], a['workers'], a['arm']): a for a in attempts('g')}
    body = []
    for row in rows:
        for w in WORKERS:
            out = [row, w]
            for arm in ARMS[:2]:
                a = staged[(row, w, arm)]
                seconds = a['reply']['stages']['elimination_ns'] / 1e9
                out += [seconds, f"{seconds / (a['call_ns'] / 1e9):.0%}", work[row][0] / seconds / 1e9]
            a = reported[(row, w, 'grobx')]
            seconds, call = grobx_elimination(a['reply']), a['call_ns'] / 1e9
            out += [seconds, f'{seconds / call:.0%}', work[row][1] / seconds / 1e9]
            body.append(out)
    table(['Row', 'Workers', 'Zeebra elim (s)', 'share', 'G products/s', 'lane16 elim (s)', 'share',
           'G products/s', 'grobx elim (s)', 'share', 'G charges/s'], body)


if __name__ == '__main__':
    main()
