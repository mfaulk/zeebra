#!/usr/bin/env python3
"""#1184 item 2: joins `run.py`'s per-field outputs into `runs.jsonl.gz`, in table order.

    assemble.py m31.jsonl w59.jsonl > runs.jsonl

Keeps what the tables read: the identity, the status, the basis digest, the engine's own product
split and the row-sketch count.
"""
import json
import sys

ROWS = ['eco-12', 'eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-11-s0', 'mq-full-12-s0',
        'noon-9']
KEEP = ['id', 'commit', 'field', 'name', 'engine', 'status', 'basis_m33', 'basis_len']
STATISTICS = ['batches', 'targets', 'zero_rows', 'promoted_reducers', 'coefficient_products',
              'products_on_zero_rows', 'products_on_singular_rows', 'row_sketch']


def main():
    records = {}
    for path in sys.argv[1:]:
        with open(path) as f:
            for line in f:
                r = json.loads(line)
                slim = {k: r[k] for k in KEEP if k in r}
                slim['statistics'] = {k: r['statistics'][k] for k in STATISTICS}
                records[r['id']] = slim
    for row in ROWS:
        for field in ('m31', 'w59'):
            print(json.dumps(records[f'{row}@{field}'], sort_keys=True))


if __name__ == '__main__':
    main()
