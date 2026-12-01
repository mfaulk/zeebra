#!/usr/bin/env python3
"""#1438 step 1: the sparse arm's consecutive-column runs, from `run.sh`'s records.

    table.py records.jsonl[.gz] [research/1414-lane-conversion-count/records.jsonl.gz]

Counts only. With #1414's records, also checks that every work counter and basis digest is the one
#1414 counted, and bounds the call time runs of 8 or more could save, from #1414's `arms` shares.
"""
import gzip
import json
import statistics
import sys

GO = 0.5
BUCKETS = [1, 2, 3, 4, 8, 16, 32, 64]
ORDER = ['eco-12@m31', 'eco-13@m31', 'katsura-12@m31', 'gen-chandrasekhar-h-12@m31',
         'mq-full-11-s0@m31']
FAMILY = {'eco-12@m31': 'Eco', 'eco-13@m31': 'Eco', 'katsura-12@m31': 'Katsura',
          'gen-chandrasekhar-h-12@m31': 'Chandrasekhar-H', 'mq-full-11-s0@m31': 'dense MQ'}


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def work(counters):
    return {k: v for k, v in counters.items() if not k.endswith('_ns')}


def bucket_name(k):
    lo = BUCKETS[k]
    if k + 1 == len(BUCKETS):
        return f'≥ {lo}'
    hi = BUCKETS[k + 1] - 1
    return str(lo) if lo == hi else f'{lo}–{hi}'


def main():
    rows = {}
    for r in load(sys.argv[1]):
        assert r['status'] == 'complete', r['id']
        assert r['id'] not in rows, r['id']
        rows[r['id']] = r
    assert sorted(rows) == sorted(ORDER), sorted(rows)
    earlier = {}
    if len(sys.argv) > 2:
        for r in load(sys.argv[2]):
            if r.get('arm') == 'arms':
                earlier.setdefault(r['id'], []).append(r)

    shares = {}
    print('## Sparse-arm products by run length (deterministic)\n')
    print('| Row | Sparse ÷ lane products | Applications | Runs | Mean run | '
          + ' | '.join(bucket_name(k) for k in range(len(BUCKETS))) + ' |')
    print('|---|---:|---:|---:|---:|' + '---:|' * len(BUCKETS))
    for row in ORDER:
        r = rows[row]
        c, k = r['lane_census'], r['counters']
        assert k['coefficient_products'] == c['lane_products'] + c['field_products'], row
        assert c['dense_products'] + c['sparse_products'] == c['lane_products'], row
        products = [c[f'sparse_run_products_from_{b}'] for b in BUCKETS]
        runs = [c[f'sparse_runs_from_{b}'] for b in BUCKETS]
        sparse = c['sparse_products']
        assert sum(products) == sparse, row
        if row in earlier:
            for e in earlier[row]:
                assert work(e['counters']) == work(k), f'{row}: work differs from #1414'
                assert e['basis_sha256'] == r['basis_sha256'], f'{row}: basis differs from #1414'
        shares[row] = [sum(products[i:]) / sparse for i in range(len(BUCKETS))]
        print(f"| {row} | {sparse / c['lane_products']:.3f} | {c['sparse_applications']:,} |"
              f" {sum(runs):,} | {sparse / sum(runs):.2f} | "
              + ' | '.join(f'{100 * p / sparse:.1f}%' for p in products) + ' |')

    print('\n## Share of sparse-arm products in runs of at least 4, 8 and 16 columns\n')
    print('| Row | Family | ≥ 4 | ≥ 8 | ≥ 16 | ≥ 8 at least half |')
    print('|---|---|---:|---:|---:|---|')
    passing = set()
    for row in ORDER:
        s = shares[row]
        ok = s[4] >= GO
        if ok:
            passing.add(FAMILY[row])
        print(f'| {row} | {FAMILY[row]} | {100 * s[3]:.1f}% | {100 * s[4]:.1f}% |'
              f' {100 * s[5]:.1f}% | {"yes" if ok else "no"} |')
    print(f'\nGo rule (≥ 8 holds at least half on two families): families passing:'
          f' {", ".join(sorted(passing)) or "none"}; {"met" if len(passing) >= 2 else "not met"}.')

    if not earlier:
        return
    print('\n## What runs of 8 or more could save (#1414\'s `arms` shares, median of 3)\n')
    print('| Row | Sparse arm, of the call | Of it, products in runs ≥ 8 | Bound: runs free |'
          ' Bound: runs 4× faster |')
    print('|---|---:|---:|---:|---:|')
    for row in ORDER:
        arm = statistics.median(e['lane_census']['sparse_ticks'] / e['lane_census']['call_ticks']
                                for e in earlier[row])
        saved = arm * shares[row][4]
        print(f'| {row} | {100 * arm:.1f}% | {100 * shares[row][4]:.1f}% |'
              f' {1 / (1 - saved):.2f}× | {1 / (1 - 0.75 * saved):.2f}× |')


if __name__ == '__main__':
    main()
