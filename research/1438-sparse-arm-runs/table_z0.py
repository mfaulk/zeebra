#!/usr/bin/env python3
"""#1438: the sparse arm's consecutive-column runs on M37 scoreboard rows, from `run-z0.sh`.

    table_z0.py records-z0.jsonl[.gz] [research/1424-m37-z0/r-5.jsonl.gz]

Counts only. With the Z0 records (#1424), also checks every basis digest against the scoreboard's.
"""
import gzip
import json
import sys

GO = 0.5
BUCKETS = [1, 2, 3, 4, 8, 16, 32, 64]
# The histogram the note reports: the first index of each group in BUCKETS.
GROUPS = [('1', 0, 1), ('2–3', 1, 3), ('4–7', 3, 4), ('8–15', 4, 5), ('16–31', 5, 6),
          ('≥ 32', 6, 8)]
ROWS = ['katsura-12', 'eco-13', 'mq-full-12-s0', 'gen-chandrasekhar-h-12', 'noon-9']
FAMILY = {'katsura-12': 'Katsura', 'eco-13': 'Eco', 'mq-full-12-s0': 'dense MQ',
          'gen-chandrasekhar-h-12': 'Chandrasekhar-H', 'noon-9': 'Noon'}
FIELDS = {'m31': '2³¹ − 1', 'w59': '2⁶⁴ − 59'}


def load(path):
    opener = gzip.open if path.endswith('.gz') else open
    with opener(path, 'rt') as f:
        return [json.loads(line) for line in f if line.strip()]


def pct(part, whole):
    return f'{100 * part / whole:.1f}%' if whole else '–'


def histogram(census, arm):
    products = [census[f'{arm}_run_products_from_{b}'] for b in BUCKETS]
    runs = [census[f'{arm}_runs_from_{b}'] for b in BUCKETS]
    return products, runs


def table(rows, field, arm, total_key, title):
    print(f'\n## {title}\n')
    print('| Row | All products | Arm products | Arm ÷ all | Runs | Mean run | '
          + ' | '.join(name for name, _, _ in GROUPS)
          + ' | **Runs ≥ 8, of the arm** | Runs ≥ 8, of all products |')
    print('|---|---:|---:|---:|---:|---:|' + '---:|' * (len(GROUPS) + 2))
    shares = {}
    for row in ROWS:
        r = rows[f'{row}@{field}']
        c = r['lane_census']
        every = c['lane_products'] + c['field_products']
        products, runs = histogram(c, arm)
        arm_products = c[total_key]
        assert sum(products) == arm_products, (row, field, arm)
        long = sum(products[4:])
        shares[row] = long / arm_products if arm_products else None
        mean = f'{arm_products / sum(runs):.2f}' if sum(runs) else '–'
        print(f'| {row}@{field} | {every:,} | {arm_products:,} | {pct(arm_products, every)} |'
              f' {sum(runs):,} | {mean} | '
              + ' | '.join(pct(sum(products[a:b]), arm_products) for _, a, b in GROUPS)
              + f' | **{pct(long, arm_products)}** | {pct(long, every)} |')
    return shares


def main():
    rows = {}
    for r in load(sys.argv[1]):
        assert r['status'] == 'complete', r['id']
        assert r['id'] not in rows, r['id']
        c = r['lane_census']
        assert r['route'] == 'Signature' and r['workers'] == 1, r['id']
        assert c['dense_products'] + c['sparse_products'] == c['lane_products'], r['id']
        assert c['field_pivot_products'] == c['field_products'], r['id']
        rows[r['id']] = r
    assert sorted(rows) == sorted(f'{row}@{field}' for row in ROWS for field in FIELDS), sorted(rows)
    if len(sys.argv) > 2:
        seen = set()
        for z in load(sys.argv[2]):
            if z['id'] in rows and z['status'] == 'complete':
                assert z['basis_sha256'] == rows[z['id']]['basis_sha256'], f"{z['id']}: basis differs from Z0"
                seen.add(z['id'])
        assert seen == set(rows), sorted(set(rows) - seen)
        print(f'Every basis digest is the Z0 scoreboard\'s ({len(seen)} rows).')

    print('\n## Products by path (deterministic)\n')
    print('| Row | Batches on the lane | All products | Lane, dense arm | Lane, sparse arm |'
          ' Field rows |')
    print('|---|---:|---:|---:|---:|---:|')
    for field in FIELDS:
        for row in ROWS:
            r = rows[f'{row}@{field}']
            c = r['lane_census']
            every = c['lane_products'] + c['field_products']
            batches = c['lane_batches'] + c['field_batches']
            print(f"| {row}@{field} | {c['lane_batches']:,} of {batches:,} | {every:,} |"
                  f" {pct(c['dense_products'], every)} | {pct(c['sparse_products'], every)} |"
                  f" {pct(c['field_products'], every)} |")

    sparse = table(rows, 'm31', 'sparse', 'sparse_products',
                   f'Sparse-arm products by run length at {FIELDS["m31"]}')
    table(rows, 'm31', 'field', 'field_products',
          f'Field-row pivot products by run length at {FIELDS["m31"]} (batches off the lane)')
    table(rows, 'w59', 'field', 'field_products',
          f'Field-row pivot products by run length at {FIELDS["w59"]} (no lane)')

    passing = sorted(FAMILY[row] for row, share in sparse.items()
                     if share is not None and share >= GO)
    print(f'\nGo rule (runs of 8 or more hold at least half of the sparse arm\'s products on two'
          f' families, at {FIELDS["m31"]}): families passing: {", ".join(passing) or "none"};'
          f' {"met" if len(passing) >= 2 else "not met"}.')


if __name__ == '__main__':
    main()
