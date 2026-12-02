#!/usr/bin/env python3
"""#1496's laptop runs: the exact signature engine and the sketch arm's configurations.

    run.py --bin M34_MATRIX --commit SHA --inputs DIR --out FILE --arms a,b [--rows ..] [--fields ..]
           [--seeds 1,2,3] [--workers N]

One fresh `m34_matrix` process an attempt, one after another, unpinned. `DIR/<field>/<row>/record.json`
is the M37 scoreboard's input tree. The counts are deterministic for a seed; `call_ns` is a laptop
figure and a prior only.
"""
import argparse
import json
import subprocess
import sys

ROWS = ['eco-12', 'eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-11-s0',
        'mq-full-12-s0', 'noon-9']
MC = ['--engine', 'sig-mc']
UNGATED = MC + ['--sketch-min-reuse', '0', '--sketch-sample', '0']
ARMS = {
    'exact': ['--engine', 'sig'],
    'gated': MC,
    'prototype': MC,  # give the prototype's binary as --bin
    'ungated': UNGATED,
    **{f'window-{w}': UNGATED + ['--sketch-window', str(w)] for w in (2, 4, 8, 16, 32, 64, 128)},
}
COUNTERS = ['coefficient_products', 'products_on_zero_rows', 'zero_rows', 'nonzero_rows',
            'elimination_ns']


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--bin', required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--inputs', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--arms', required=True)
    p.add_argument('--rows', default=','.join(ROWS))
    p.add_argument('--fields', default='m31,w59')
    p.add_argument('--seeds', default='1')
    p.add_argument('--workers', type=int, default=1)
    a = p.parse_args()
    with open(a.out, 'a') as out:
        for field in a.fields.split(','):
            for row in a.rows.split(','):
                for arm in a.arms.split(','):
                    seeds = ['-'] if arm == 'exact' else a.seeds.split(',')
                    for seed in seeds:
                        argv = [a.bin, '--catalog', f'{a.inputs}/{field}/{row}/record.json',
                                '--id', f'{row}@{field}', '--workers', str(a.workers),
                                '--wall-s', '3600', '--stages'] + ARMS[arm]
                        if seed != '-':
                            argv += ['--seed', seed]
                        done = subprocess.run(argv, capture_output=True, text=True)
                        if done.returncode != 0:
                            sys.exit(f'{row}@{field} {arm}: exit {done.returncode}\n{done.stderr}')
                        reply = json.loads(done.stdout.strip().splitlines()[-1])
                        counters = reply.get('counters') or {}
                        record = {'row': row, 'field': field, 'arm': arm, 'seed': seed,
                                  'workers': a.workers, 'commit': a.commit,
                                  'argv': argv[5:],
                                  **{k: reply.get(k) for k in (
                                      'status', 'call_ns', 'basis_sha256', 'batches',
                                      'lane_batches', 'scan_batches', 'peak_live_bytes', 'sketch',
                                      'failure_bound')},
                                  **{k: counters.get(k) for k in COUNTERS}}
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()


if __name__ == '__main__':
    main()
