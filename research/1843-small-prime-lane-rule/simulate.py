#!/usr/bin/env python3
"""#1843: the reuse rule's admissions at a team, replayed on a one-worker split log.

    simulate.py COUNTS... [--workers 1,8,32] [--threshold 4]

The parallel cascade does not write the split log, so a count pass at 8 or 32 workers reports
`lane_batches` but not which batches, nor their products. This replays `LaneReuse::admits` on the
one-worker log of a `--engine sig --stages` record (the `lane` arm, which reduces every batch):
batch i is admitted when products[i-1] * targets[i] >= threshold * workers * targets[i-1] *
entries[i-1], and the first batch never is. It prints the admitted batches and their share of the
run's products for each worker count. The replay assumes the team does the serial run's products,
which `coefficient_products` confirms on every row read here; `lane_batches` from the team passes
checks it.
"""
import argparse
import gzip
import json


def lines(paths):
    for path in paths:
        opener = gzip.open if path.endswith('.gz') else open
        with opener(path, 'rt') as f:
            for line in f:
                r = json.loads(line)
                if not r.get('header'):
                    yield r


def admitted(split, min_reuse):
    out = []
    for i, b in enumerate(split):
        if i == 0 or min_reuse == 0:
            out.append(min_reuse == 0)
            continue
        p = split[i - 1]
        out.append(p['products'] * b['targets'] >= min_reuse * p['targets'] * p['entries'] > 0)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('files', nargs='+')
    ap.add_argument('--workers', default='1,8,32')
    ap.add_argument('--threshold', type=int, default=4)
    a = ap.parse_args()
    workers = [int(w) for w in a.workers.split(',')]
    print('| Row | Batches | ' + ' | '.join(f'{w} workers: batches, product share' for w in workers) + ' |')
    print('|---|--:|' + '--:|' * len(workers))
    for r in lines(a.files):
        if r['arm'] != 'lane' or r['workers'] != 1:
            continue
        split = r['reply']['counters']['split_batches']
        total = sum(b['products'] for b in split) or 1
        cells = []
        for w in workers:
            ok = admitted(split, a.threshold * w)
            share = sum(b['products'] for b, k in zip(split, ok) if k) / total
            cells.append(f'{sum(ok)}, {share:.3f}')
        print(f'| {r["row"]} | {len(split)} | ' + ' | '.join(cells) + ' |')


if __name__ == '__main__':
    main()
