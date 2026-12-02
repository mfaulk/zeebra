#!/usr/bin/env python3
"""#1184 item 2, the prototype's development read: exact signature engine against the sketch arm.

    read.py --bin M34_MATRIX --inputs DIR --cpus LIST --workers N --rounds R --out FILE
            [--rows a,b] [--fields m31,w59] [--min-reuse N]

One fresh `m34_matrix` process an attempt, pinned with `taskset -c LIST`. Each round runs both arms
on one row, in alternating order, so the two see the same machine state: `exact` is `--engine sig`
and `sketch` is `--engine sig-mc --seed <round + 1>`. `DIR/<field>/<row>/record.json` is the M37
scoreboard's input tree. A record keeps the call's clock, the process peak, the basis digest and the
counters, with the load average read before the attempt. Development mode: not a publication read.
"""
import argparse
import json
import os
import subprocess
import sys

ROWS = ['eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-12-s0', 'noon-9']
FIELDS = ['m31', 'w59']
ARMS = {'exact': ['--engine', 'sig'], 'sketch': ['--engine', 'sig-mc']}


def commit():
    return subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True,
                          check=True).stdout.strip()


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--bin', required=True)
    p.add_argument('--inputs', required=True)
    p.add_argument('--cpus', required=True)
    p.add_argument('--workers', type=int, default=1)
    p.add_argument('--rounds', type=int, default=5)
    p.add_argument('--out', required=True)
    p.add_argument('--rows', default=','.join(ROWS))
    p.add_argument('--fields', default=','.join(FIELDS))
    p.add_argument('--min-reuse', type=int)
    args = p.parse_args()
    head = commit()
    with open(args.out, 'a') as out:
        for field in args.fields.split(','):
            for row in args.rows.split(','):
                rid = f'{row}@{field}'
                for rnd in range(args.rounds):
                    order = ['exact', 'sketch'] if rnd % 2 == 0 else ['sketch', 'exact']
                    for arm in order:
                        argv = ['taskset', '-c', args.cpus, args.bin, '--catalog',
                                f'{args.inputs}/{field}/{row}/record.json', '--id', rid,
                                '--workers', str(args.workers), '--wall-s', '3600', '--stages']
                        argv += ARMS[arm]
                        if arm == 'sketch':
                            argv += ['--seed', str(rnd + 1)]
                            if args.min_reuse is not None:
                                argv += ['--sketch-min-reuse', str(args.min_reuse)]
                        load = os.getloadavg()[0]
                        done = subprocess.run(argv, capture_output=True, text=True)
                        if done.returncode != 0:
                            sys.exit(f'{rid} {arm}: exit {done.returncode}\n{done.stderr}')
                        reply = json.loads(done.stdout.strip().splitlines()[-1])
                        counters = reply.get('counters') or {}
                        record = {
                            'id': rid, 'field': field, 'arm': arm, 'round': rnd,
                            'workers': args.workers, 'cpus': args.cpus, 'commit': head,
                            'load_1m': load, 'argv': argv[3:],
                            'status': reply.get('status'),
                            'call_ns': reply.get('call_ns'),
                            'call_peak_rss_bytes': reply.get('call_peak_rss_bytes'),
                            'basis_sha256': reply.get('basis_sha256'),
                            'batches': reply.get('batches'),
                            'lane_batches': reply.get('lane_batches'),
                            'coefficient_products': counters.get('coefficient_products'),
                            'products_on_zero_rows': counters.get('products_on_zero_rows'),
                            'zero_rows': counters.get('zero_rows'),
                            'elimination_ns': counters.get('elimination_ns'),
                            'sketch': reply.get('sketch'),
                            'failure_bound': reply.get('failure_bound'),
                        }
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()
                        print(rid, arm, rnd, record['status'], record['call_ns'], file=sys.stderr)


if __name__ == '__main__':
    main()
