#!/usr/bin/env python3
"""#1249: the development read. One fresh `sig_f4_study` process per cell.

    probe.py run --binary BIN --catalog development.json [--only SUBSTR ...] >> probe-dev.jsonl
    probe.py table probe-dev.jsonl

Per row and worker count: conventional F4 (`f4`), the forced signature engine (`sigf4`, on the
team the dispatcher would give it: at most 8 workers under 10 variables, parallel cascade above
one), and a second `f4 --stages` run read for its counters only. Unpinned single runs beside other
work: the counts are exact, the times are exploratory and decide nothing. The deciding read is
`campaign.py`.
"""
import argparse
import json
import subprocess
import sys

FIELD = {'2147483647': 'm31', '18446744073709551557': 'w59', '18446744069414584321': 'goldilocks',
         '2013265921': 'babybear', '2130706433': 'koalabear'}
WORKERS = (1, 16)
F4_COUNTS = ('pairs_reduced', 'zero_rows', 'max_matrix_rows', 'max_matrix_columns')
STAGE_COUNTS = ('row_operations', 'backward_products', 'reducer_rows')
SIG_COUNTS = ('coefficient_products', 'reductions_to_zero', 'zero_rows', 'max_matrix_rows', 'max_matrix_columns',
              'signature_basis_elements', 'reducer_rows', 'pairs_singular')


def solve(a, record, engine, workers, extra=()):
    argv = [a.binary, '--catalog', a.catalog, '--name', record['id'], '--field',
            FIELD[record['field']['characteristic']], '--engine', engine, '--workers', str(workers),
            '--wall-s', str(a.wall_s), '--digest-only', *extra]
    try:
        out = subprocess.run(argv, capture_output=True, text=True, timeout=a.wall_s + 60)
        return json.loads(out.stdout)
    except (subprocess.TimeoutExpired, ValueError) as e:
        return dict(status='crashed', error=type(e).__name__)


def run(a):
    for record in json.load(open(a.catalog)):
        if a.only and not any(s in record['id'] for s in a.only):
            continue
        small = len(record['variables']) < 10
        for workers in WORKERS:
            team = min(workers, 8) if small else workers
            f4 = solve(a, record, 'f4', workers)
            sig = solve(a, record, 'sigf4', team, ['--claim'] if team > 1 else [])
            staged = solve(a, record, 'f4', workers, ['--stages']) if workers == 1 else {}
            for engine, reply in (('f4', f4), ('sigf4', sig)):
                st = reply.get('statistics') or {}
                counts = {k: st.get(k) for k in (F4_COUNTS if engine == 'f4' else SIG_COUNTS)}
                if engine == 'f4':
                    stages = (staged.get('statistics') or {}).get('stages') or {}
                    counts.update({k: stages.get(k) for k in STAGE_COUNTS})
                print(json.dumps(dict(
                    id=record['id'], role=record['read']['role'], workers=workers, engine=engine,
                    team=workers if engine == 'f4' else team, status=reply.get('status'),
                    error=reply.get('error'), call_ns=reply.get('call_ns'), basis=reply.get('basis_m33'),
                    basis_elements=reply.get('basis_elements'), peak_rss_bytes=reply.get('peak_rss_bytes'),
                    counters=counts), sort_keys=True), flush=True)


def ms(rec):
    if rec.get('status') == 'complete':
        return f'{rec["call_ns"] / 1e6:,.1f}'
    reason = rec.get('error') or rec.get('status') or '-'
    for limit in ('live entries', 'live nonzero', 'columns', 'rows'):
        if limit in reason:
            return f'stops ({limit})'
    return 'stops: ' + reason[:40]


def count(rec, key):
    value = (rec.get('counters') or {}).get(key)
    return f'{value:,}' if value is not None else '-'


def shape(rec):
    c = rec.get('counters') or {}
    rows, cols = c.get('max_matrix_rows'), c.get('max_matrix_columns')
    return f'{rows:,} x {cols:,}' if rows and cols else '-'


def table(path):
    cells, order = {}, []
    for line in open(path):
        r = json.loads(line)
        if r['id'] not in order:
            order.append(r['id'])
        cells[r['id'], r['workers'], r['engine']] = r
    print('| row | role | F4 ms, 1 w | sig ms, 1 w | sig / F4 | F4 ms, 16 w | sig ms, 16 w | sig / F4 | digests |')
    print('|---|---|---:|---:|---:|---:|---:|---:|---|')
    for rid in order:
        line, digests, compared = f'| `{rid}` | {cells[rid, 1, "f4"]["role"]} |', set(), False
        for w in WORKERS:
            f4, sig = cells.get((rid, w, 'f4'), {}), cells.get((rid, w, 'sigf4'), {})
            both = f4.get('status') == sig.get('status') == 'complete'
            compared |= both
            digests |= {r['basis'] for r in (f4, sig) if r.get('basis')}
            line += f' {ms(f4)} | {ms(sig)} | {sig["call_ns"] / f4["call_ns"]:.2f} |' if both \
                else f' {ms(f4)} | {ms(sig)} | - |'
        print(line + (' DIVERGENT |' if len(digests) > 1 else ' agree |' if compared else ' one route only |'
                      if digests else ' - |'))
    print()
    print('| row | F4 pairs | F4 zero rows | F4 row operations | F4 backward products | F4 largest matrix | '
          'sig products | sig zero reductions | sig largest matrix | sig elements | reduced basis | '
          'peak RSS F4 / sig, MiB |')
    print('|---|---:|---:|---:|---:|---|---:|---:|---|---:|---:|---|')
    for rid in order:
        f4, sig = cells.get((rid, 1, 'f4'), {}), cells.get((rid, 1, 'sigf4'), {})
        rss = ' / '.join(f'{r["peak_rss_bytes"] / 2**20:,.0f}' if r.get('peak_rss_bytes') else '-' for r in (f4, sig))
        print(f'| `{rid}` | {count(f4, "pairs_reduced")} | {count(f4, "zero_rows")} | {count(f4, "row_operations")} | '
              f'{count(f4, "backward_products")} | {shape(f4)} | {count(sig, "coefficient_products")} | '
              f'{count(sig, "reductions_to_zero")} | {shape(sig)} | {count(sig, "signature_basis_elements")} | '
              f'{f4.get("basis_elements") or "-"} | {rss} |')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--binary', required=True)
    r.add_argument('--catalog', required=True)
    r.add_argument('--only', nargs='*')
    r.add_argument('--wall-s', default=150, type=int)
    t = sub.add_parser('table')
    t.add_argument('path')
    a = p.parse_args()
    table(a.path) if a.cmd == 'table' else run(a)


if __name__ == '__main__':
    main()
