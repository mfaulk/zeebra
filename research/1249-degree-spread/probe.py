#!/usr/bin/env python3
"""#1249: the development count read. One fresh `m34_matrix --stages` process per cell.

    probe.py --binary BIN --catalog development.json [--workers 1,16] [--wall-s 120] > probe-dev.jsonl
    probe.py table probe-dev.jsonl

Unpinned single runs beside other work: the counts are exact, the times are exploratory and decide
nothing (`--stages` alone costs 4-12% on the conventional arms). The deciding read is `campaign.py`.
"""
import argparse
import json
import subprocess
import sys

ENGINES = ['f4', 'adaptive', 'sig']
KEEP = ['id', 'engine', 'workers', 'status', 'error', 'route', 'call_ns', 'basis_sha256', 'peak_rss_bytes',
        'counters', 'stages']


def run(a):
    ids = [r['id'] for r in json.load(open(a.catalog))]
    for rid in ids:
        for workers in a.workers:
            for engine in ENGINES:
                argv = [a.binary, '--catalog', a.catalog, '--id', rid, '--engine', engine, '--workers',
                        str(workers), '--wall-s', str(a.wall_s), '--stages']
                try:
                    out = subprocess.run(argv, capture_output=True, text=True, timeout=a.wall_s + 60)
                    rec = json.loads(out.stdout.strip().splitlines()[-1])
                    rec = {k: rec[k] for k in KEEP if k in rec}
                except (subprocess.TimeoutExpired, ValueError, IndexError) as e:
                    rec = dict(id=rid, engine=engine, workers=workers, status='crashed', error=type(e).__name__)
                print(json.dumps(rec, sort_keys=True), flush=True)


def count(rec, key):
    value = (rec.get('counters') or {}).get(key)
    return f'{value:,}' if value is not None else '-'


def shape(rec):
    c = rec.get('counters') or {}
    rows, cols = c.get('max_matrix_rows'), c.get('max_matrix_columns')
    return f'{rows:,} x {cols:,}' if rows and cols else '-'


def ms(rec):
    if rec.get('status') == 'complete':
        return f'{rec["call_ns"] / 1e6:,.1f}'
    return (rec.get('error') or rec.get('status') or '-').split('{')[0].split('(')[-1].strip()[:24]


def table(path):
    cells = {}
    for line in open(path):
        r = json.loads(line)
        cells[r['id'], r['workers'], r['engine']] = r
    print('| row | w | f4 ms | adaptive ms | sig ms | sig / adaptive | f4 row operations | sig products | '
          'largest matrix f4 | largest matrix sig | f4 zero rows | sig zero rows | sig elements | digests |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|---:|---:|---|')
    for rid, w in sorted({(k[0], k[1]) for k in cells}, key=lambda k: (k[1], k[0])):
        f4, ad, sig = (cells.get((rid, w, e), {}) for e in ENGINES)
        both = ad.get('status') == sig.get('status') == 'complete'
        ratio = f'{sig["call_ns"] / ad["call_ns"]:.2f}' if both else '-'
        digests = {r.get('basis_sha256') for r in (f4, ad, sig) if r.get('status') == 'complete'}
        verdict = 'agree' if len(digests) == 1 else 'DIVERGENT' if digests else '-'
        print(f'| `{rid}` | {w} | {ms(f4)} | {ms(ad)} | {ms(sig)} | {ratio} | {count(f4, "row_operations")} | '
              f'{count(sig, "coefficient_products")} | {shape(f4)} | {shape(sig)} | {count(f4, "zero_rows")} | '
              f'{count(sig, "zero_rows")} | {count(sig, "signature_basis_elements")} | {verdict} |')


def main():
    if sys.argv[1:2] == ['table']:
        return table(sys.argv[2])
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--binary', required=True)
    p.add_argument('--catalog', required=True)
    p.add_argument('--workers', default='1,16', type=lambda s: [int(x) for x in s.split(',')])
    p.add_argument('--wall-s', default=120, type=int)
    run(p.parse_args())


if __name__ == '__main__':
    main()
