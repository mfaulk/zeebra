#!/usr/bin/env python3
"""Tabulate #1840's reads: counters equal across arms, and the interreduction's clocks.

    summarize.py FILE.jsonl[.gz] ...

For every (row, workers), each arm's digests must agree (run.py checked them against #1787's
census) and, on `--engine sig` lines, every count in the reply's `counters` must equal the
first arm's, `default` or `lane16`. Clocks and the team's scheduling-dependent `claim_*_waits`
are excepted. Times are medians over repetitions, in seconds, and are development figures.
"""
import argparse
from collections import defaultdict
import gzip
import json
from pathlib import Path
import statistics

# Clocks, and the team's spin counts (`claim_*_waits`), which depend on thread scheduling.
CLOCK_SUFFIXES = ('_ns', '_waits')


def lines(path):
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt') as handle:
        return [json.loads(line) for line in handle if line.strip()]


def counts(reply):
    counters = reply.get('counters') or {}
    return {k: v for k, v in counters.items()
            if not k.endswith(CLOCK_SUFFIXES) and not isinstance(v, (dict, list))}


def seconds(values):
    values = [v for v in values if v is not None]
    return f'{statistics.median(values) / 1e9:.2f}' if values else '—'


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('files', nargs='+', type=Path)
    args = parser.parse_args()
    for path in args.files:
        records = [r for r in lines(path) if not r.get('header')]
        header = next(r for r in lines(path) if r.get('header'))
        print(f"## {path.name}\n\nengine `{header['engine']}`, stages {header['stages']}, "
              f"revision `{header['zeebra_revision'][:8]}`\n")
        cells = defaultdict(list)
        for r in records:
            cells[(r['row'], r['workers'], r['arm'])].append(r)
        groups = sorted({(row, w) for row, w, _ in cells})
        if header['engine'] == 'sig':
            print('| Row | Workers | Arms | Digests | Counts compared | Equal |')
            print('|---|--:|---|---|--:|---|')
            for row, w in groups:
                arms = sorted(a for r, ww, a in cells if (r, ww) == (row, w))
                ref = cells[(row, w, arms[0])][0]
                same_digest = all(x['reply']['basis_sha256'] == ref['reply']['basis_sha256']
                                  for a in arms for x in cells[(row, w, a)])
                base = counts(ref['reply'])
                same_counts = all(counts(x['reply']) == base
                                  for a in arms for x in cells[(row, w, a)])
                print(f"| {row} | {w} | {', '.join(arms)} | "
                      f"{'equal' if same_digest else 'DIFFER'} | {len(base)} | "
                      f"{'yes' if same_counts else 'NO'} |")
                for key in ('interreduction_rows', 'interreduction_columns',
                            'interreduction_products', 'coefficient_products'):
                    if key in base:
                        print(f'|  | | `{key}` | | {base[key]:,} | |')
            print()
        print('| Row | Workers | Arm | Reps | Call (s) | Interreduction (s) | Elimination (s) |'
              ' Peak RSS (GiB) |')
        print('|---|--:|---|--:|--:|--:|--:|--:|')
        for row, w in groups:
            for arm in sorted(a for r, ww, a in cells if (r, ww) == (row, w)):
                runs = cells[(row, w, arm)]
                stages = [x['reply'].get('stages') or {} for x in runs]
                counters = [x['reply'].get('counters') or {} for x in runs]
                inter = [s.get('interreduction_ns') or c.get('interreduction_ns')
                         for s, c in zip(stages, counters)]
                elim = [s.get('elimination_ns') for s in stages]
                rss = [x['peak_rss_bytes'] for x in runs if x['peak_rss_bytes']]
                rss_gib = f'{statistics.median(rss) / 2**30:.2f}' if rss else '—'
                print(f"| {row} | {w} | {arm} | {len(runs)} | "
                      f"{seconds([x['call_ns'] for x in runs])} | {seconds(inter)} | "
                      f"{seconds(elim)} | {rss_gib} |")
        print()


if __name__ == '__main__':
    main()
