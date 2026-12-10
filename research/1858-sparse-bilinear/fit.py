#!/usr/bin/env python3
"""Score candidate (share, ratio) thresholds on #1858's records: fit.py runs.jsonl[.gz] [--set S]

A candidate moves a row to conventional F4 when its degree-two share is under `share` and its
generators per variable at least `ratio`. Per candidate: the cells (row, worker count) whose
regret is within 1.10 (the
route's median, the `adaptive` arm on the signature route, over the faster of `f4` and `sig`;
`f4` alone where every `sig` attempt stopped), the geometric mean regret, and the worst, at one worker and at eight.
"""
import argparse
import gzip
import json
import math
import statistics
from collections import defaultdict
from fractions import Fraction as Q

SHARES = (Q(1, 2), Q(3, 5), Q(2, 3), Q(3, 4), Q(4, 5), Q(9, 10), Q(19, 20))
RATIOS = (Q(6, 5), Q(5, 4), Q(4, 3), Q(3, 2), Q(7, 4))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('records', nargs='+')
    parser.add_argument('--set', default='fit')
    args = parser.parse_args()
    times, shape = defaultdict(list), {}
    for path in args.records:
        for line in (gzip.open(path, 'rt') if path.endswith('.gz') else open(path)):
            r = json.loads(line)
            if r.get('set') != args.set:
                continue
            if r['kind'] == 'features':
                shape[r['row']] = (Q(r['top_variables'], r['generators'] * r['variables']),
                                   Q(r['generators'], r['variables']))
            elif r['kind'] == 'attempt' and r['status'] == 'complete':
                times[(r['row'], r['workers'], r['arm'])].append(r['wall_s'])
    cells = sorted({(row, w) for row, w, _ in times})
    med = {k: statistics.median(v) for k, v in times.items()}
    candidates = [(None, None)] + [(s, r) for s in SHARES for r in RATIOS]
    print('| Share < | m/n ≥ | W | Cells within 1.10 | Geomean regret | Worst |')
    print('|--:|--:|--:|--:|--:|--:|')
    for s, r in candidates:
        for w in (1, 8):
            regrets = []
            for row, cw in cells:
                if cw != w or (row, w, 'f4') not in med or (row, w, 'adaptive') not in med:
                    continue
                share, ratio = shape[row]
                moved = s is not None and share < s and ratio >= r
                f4, ada = med[(row, w, 'f4')], med[(row, w, 'adaptive')]
                best = min(f4, med.get((row, w, 'sig'), f4))
                regrets.append((f4 if moved else ada) / best)
            good = sum(x <= 1.10 for x in regrets)
            geo = math.exp(sum(map(math.log, regrets)) / len(regrets))
            label = ('off', '') if s is None else (f'{float(s):.2f}', f'{float(r):.2f}')
            print(f'| {label[0]} | {label[1]} | {w} | {good}/{len(regrets)} | {geo:.2f} | '
                  f'{max(regrets):.2f} |')


if __name__ == '__main__':
    main()
