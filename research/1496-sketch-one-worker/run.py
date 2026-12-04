#!/usr/bin/env python3
"""#1496's one-worker runs after the rebase: the exact signature engine and the sketch arm, one binary.

    run.py --bin M34_MATRIX --commit SHA --out FILE --arms exact,gated --rows a,b
           [--inputs DIR] [--panel CATALOG] [--public CATALOG] [--fields m31,w59] [--seeds 1,2,3]
           [--wall-s S] [--attempts N]

One fresh `m34_matrix` process an attempt, one after another, at one worker; `--attempts N` runs
each arm N times, the arms alternating. A row in `UNTUNED_PUBLIC` is read from the public corpus
(`<row>@p31` and `<row>@p64`), one in `UNTUNED_PANEL` from the M37 panel's built catalog
(`catalog.py build`), and any other from the M37 scoreboard's input tree,
`DIR/<field>/<row>/record.json`. The counts are deterministic for a seed; a clock or a memory
figure is a prior unless the run is pinned on the bench host.
"""
import argparse
import json
import subprocess
import sys

TUNED = ['eco-13', 'katsura-12', 'gen-chandrasekhar-h-12', 'mq-full-12-s0', 'noon-9']
# Declared before any of them was run (README.md): rows the batch gate was not shaped on.
UNTUNED_PUBLIC = ['gen-chandrasekhar-h-11', 'gen-chandrasekhar-h-13', 'gen-phosphorylation-3',
                  'sd-hairer-2', 'sd-verschelde-chemkin', 'sd-signaltheory-f744',
                  'sd-singular-schwarz-11', 'sd-robot-romin']
UNTUNED_PANEL = ['mq-full-13-s0']
PUBLIC_FIELD = {'m31': 'p31', 'w59': 'p64'}
ARMS = {
    'exact': ['--engine', 'sig'],
    'gated': ['--engine', 'sig-mc'],
    # Every batch sketched and no row sampled: what the gate gave up, as a count.
    'ungated': ['--engine', 'sig-mc', '--sketch-min-reuse', '0', '--sketch-sample', '0'],
}
COUNTERS = ['coefficient_products', 'products_on_zero_rows', 'zero_rows', 'nonzero_rows',
            'elimination_ns']
KEYS = ['status', 'error', 'call_ns', 'basis_sha256', 'batches', 'lane_batches', 'scan_batches',
        'peak_live_bytes', 'call_peak_rss_bytes', 'peak_rss_bytes', 'sketch', 'failure_bound']


def source(a, row, field):
    if row in UNTUNED_PUBLIC:
        return a.public, f'{row}@{PUBLIC_FIELD[field]}'
    if row in UNTUNED_PANEL:
        return a.panel, f'{row}@{field}'
    return f'{a.inputs}/{field}/{row}/record.json', f'{row}@{field}'


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--bin', required=True)
    p.add_argument('--commit', required=True)
    p.add_argument('--inputs')
    p.add_argument('--panel')
    p.add_argument('--public', default='research/m34-public-corpus/catalog.json')
    p.add_argument('--out', required=True)
    p.add_argument('--arms', required=True)
    p.add_argument('--rows', default=','.join(TUNED))
    p.add_argument('--fields', default='m31,w59')
    p.add_argument('--seeds', default='1')
    p.add_argument('--wall-s', default='3600')
    p.add_argument('--attempts', type=int, default=1)
    a = p.parse_args()
    with open(a.out, 'a') as out:
        for field in a.fields.split(','):
            for row in a.rows.split(','):
                catalog, ident = source(a, row, field)
                for arm in [x for _ in range(a.attempts) for x in a.arms.split(',')]:
                    seeds = ['-'] if arm == 'exact' else a.seeds.split(',')
                    for seed in seeds:
                        argv = [a.bin, '--catalog', catalog, '--id', ident, '--workers', '1',
                                '--wall-s', a.wall_s, '--stages'] + ARMS[arm]
                        if seed != '-':
                            argv += ['--seed', seed]
                        done = subprocess.run(argv, capture_output=True, text=True)
                        lines = done.stdout.strip().splitlines()
                        if not lines:
                            sys.exit(f'{ident} {arm}: exit {done.returncode}\n{done.stderr}')
                        reply = json.loads(lines[-1])
                        counters = reply.get('counters') or {}
                        record = {'row': row, 'field': field, 'arm': arm, 'seed': seed,
                                  'workers': 1, 'commit': a.commit, 'argv': argv[5:],
                                  **{k: reply.get(k) for k in KEYS},
                                  **{k: counters.get(k) for k in COUNTERS}}
                        out.write(json.dumps(record, sort_keys=True) + '\n')
                        out.flush()


if __name__ == '__main__':
    main()
