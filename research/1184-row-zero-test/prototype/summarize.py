#!/usr/bin/env python3
"""Tables from `read.py` records: medians by row and arm, the ratio, memory, digests, products.

    summarize.py FILE.jsonl [FILE.jsonl ...]

`ratio` is the exact arm's median `call_ns` over the sketch arm's, so above 1 the sketch is faster.
`saved` is the share of the exact arm's coefficient products the sketch arm did not spend, the
sketch's own products charged; `count` is the count's net at the same strength
(`docs/research/m37-row-zero-test-count.md` §5, `-` where the count had no such row).
"""
import json
import statistics
import sys

# The count's net of elimination products, percent, at s = 2 (m31) and s = 1 (w59).
COUNT = {
    'eco-13': (52.1, 54.0), 'katsura-12': (32.9, 36.0), 'gen-chandrasekhar-h-12': (70.9, 73.9),
    'mq-full-12-s0': (42.4, 46.2), 'noon-9': (-117.5, -56.7),
}


def table(path):
    cells = {}
    for line in open(path):
        r = json.loads(line)
        cells.setdefault((r['workers'], r['id']), {}).setdefault(r['arm'], []).append(r)
    print(f'\n### `{path.split("/")[-1]}`\n')
    print('| workers | row | exact s | sketch s | ratio | exact MiB | sketch MiB | digests | '
          'saved | count | sketched batches | ruled / zero rows |')
    print('|---|---|---|---|---|---|---|---|---|---|---|---|')
    for (workers, rid), arms in cells.items():
        exact, sketch = arms['exact'], arms['sketch']
        med = lambda rs, k: statistics.median(r[k] for r in rs)
        te, ts = med(exact, 'call_ns'), med(sketch, 'call_ns')
        digests = {r['basis_sha256'] for r in exact + sketch}
        pe = exact[0]['coefficient_products']
        ps = sketch[0]['coefficient_products'] + sketch[0]['sketch']['products']
        row, field = rid.split('@')
        count = COUNT.get(row)
        count = f'{count[0 if field == "m31" else 1]:+.1f}%' if count else '-'
        sk = sketch[0]['sketch']
        print(f'| {workers} | {rid} | {te / 1e9:.2f} | {ts / 1e9:.2f} | {te / ts:.2f} | '
              f'{med(exact, "call_peak_rss_bytes") / 2**20:.0f} | '
              f'{med(sketch, "call_peak_rss_bytes") / 2**20:.0f} | '
              f'{"equal" if len(digests) == 1 else "DIFFER"} | {100 * (pe - ps) / pe:+.1f}% | '
              f'{count} | {sk["batches"]} / {sketch[0]["batches"]} | '
              f'{sk["rows_ruled_zero"]} / {exact[0]["zero_rows"]} |')


for path in sys.argv[1:]:
    table(path)
