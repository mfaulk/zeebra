#!/usr/bin/env python3
"""#1421 step 2: each record in which a substitute is taken, solved as read and substituted.

    engines.py run --binary <m34_matrix> --as-read CATALOG --substituted CATALOG --out engines.jsonl
    engines.py table engines.jsonl

`run` solves every record of the substituted catalog on both arms with conventional F4 (`f4`) and
the signature engine (`sig`), one worker, and keeps only counts and the reduced-basis digest: no
clock is recorded. `table` prints the comparison and exits 1 if a digest differs between arms.
"""
import argparse
import json
import subprocess
import sys

ENGINES = ('f4', 'sig')
ARMS = ('as_read', 'substituted')


def counts(engine, reply):
    c = reply.get('counters') or {}
    if engine == 'f4':
        # Conventional F4 counts row operations in elimination and coefficient products in its
        # backward pass; their sum is its product count here.
        products = c.get('row_operations', 0) + c.get('backward_products', 0)
    else:
        products = c.get('coefficient_products', 0)
    return {'batches': c.get('batches'), 'products': products,
            'reducer_rows': c.get('reducer_rows'), 'zero_rows': c.get('zero_rows')}


def run(a):
    catalogs = {'as_read': a.as_read, 'substituted': a.substituted}
    ids = [r['id'] for r in json.load(open(a.substituted))]
    with open(a.out, 'w') as out:
        for rid in ids:
            for engine in ENGINES:
                for arm in ARMS:
                    argv = [a.binary, '--catalog', catalogs[arm], '--id', rid, '--engine', engine,
                            '--workers', '1', '--stages', '--wall-s', str(a.wall_s)]
                    reply = json.loads(subprocess.check_output(argv, text=True))
                    rec = {'id': rid, 'engine': engine, 'arm': arm, 'status': reply.get('status'),
                           'basis_sha256': reply.get('basis_sha256'),
                           'basis_elements': reply.get('basis_elements'), **counts(engine, reply)}
                    out.write(json.dumps(rec, sort_keys=True) + '\n')
                    out.flush()
                    print(rid, engine, arm, rec['status'], rec['batches'], rec['products'], file=sys.stderr)


def table(a):
    rows = {}
    for path in a.records:
        for line in open(path):
            r = json.loads(line)
            rows[(r['id'], r['engine'], r['arm'])] = r
    ok = True
    print('| Row | Engine | Batches | Batches, substituted | Products | Products, substituted | Ratio | Basis |')
    print('|---|---|---:|---:|---:|---:|---:|---|')
    for rid in dict.fromkeys(k[0] for k in rows):
        for engine in ENGINES:
            r, s = rows[(rid, engine, 'as_read')], rows[(rid, engine, 'substituted')]
            done = r['status'] == s['status'] == 'complete'
            same = done and r['basis_sha256'] == s['basis_sha256']
            ok &= same or not done
            ratio = f"{s['products'] / r['products']:.3f}" if done and r['products'] else ''
            basis = 'same' if same else ('DIFFERS' if done else f"{r['status']} / {s['status']}")
            print(f"| {rid} | {engine} | {r['batches']} | {s['batches']} | {r['products']} | {s['products']} | {ratio} | {basis} |")
    return 0 if ok else 1


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    r = sub.add_parser('run')
    r.add_argument('--binary', required=True)
    r.add_argument('--as-read', required=True)
    r.add_argument('--substituted', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--wall-s', type=int, default=300)
    t = sub.add_parser('table')
    t.add_argument('records', nargs='+')
    a = p.parse_args()
    sys.exit(run(a) if a.command == 'run' else table(a))


if __name__ == '__main__':
    main()
