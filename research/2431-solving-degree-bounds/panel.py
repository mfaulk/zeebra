#!/usr/bin/env python3
"""#2431: run `solving_degree_bounds` over the panel, one process a row, appending to a JSONL.

    panel.py run --example BIN --catalog poseidon2.json --output panel.jsonl [--wall-s 600] [--only PREFIX]
    panel.py rows

A row is (field, row, seed, field-equations); `rows` lists them. `run` skips a row the output
already holds, so an interrupted panel resumes. Each process is held to `--wall-s` by the example's
own engine limit and, as a backstop, by a subprocess timeout of twice that. Every attempt is
recorded, complete or not; the record gains `argv` and `exit`.
"""
import argparse
import json
import subprocess
import sys
import time

HOMOGENEOUS = ['mq-homogeneous-%d' % n for n in (6, 7, 8, 9)]
PANEL = (
    # The q <= D regime: the field equations are adjoined and R^h differs from the ring.
    [('gf7', r, s, 'auto') for r in HOMOGENEOUS[:3] for s in (0, 1)]
    + [('gf2', 'mq-dense-%d' % n, 0, 'auto') for n in (10, 12, 14)]
    # Dense homogeneous MQ, m = n, over three primes (#2479's rows).
    + [('gf31', r, s, 'auto') for r in HOMOGENEOUS for s in (0, 1)]
    + [('m31', r, s, 'auto') for r in HOMOGENEOUS for s in (0, 1)]
    + [('goldilocks', r, 0, 'auto') for r in HOMOGENEOUS]
    # One overdetermined family: #945's planted m = 2n dense MQ.
    + [('gf31', 'mq-dense-%d' % n, 0, 'auto') for n in (8, 10)]
    + [('m31', 'mq-dense-%d' % n, 0, 'auto') for n in (8, 10, 12)]
    # Structured rows.
    + [('m31', 'katsura-%d' % n, 0, 'auto') for n in (6, 7, 8, 9, 10, 11)]
    + [('goldilocks', 'poseidon2-rf2-rp%d-s0@goldilocks' % rp, 0, 'auto') for rp in (0, 1, 2)]
    # What adjoining x_i^q - x_i costs an engine when q > D, on one small row.
    + [('gf31', 'mq-homogeneous-6', 0, 'on')]
    # One rung further on each family, since every row above ran in seconds.
    + [(f, 'mq-homogeneous-10', 0, 'auto') for f in ('gf31', 'm31', 'goldilocks')]
    + [('gf7', 'mq-homogeneous-9', 0, 'auto'), ('m31', 'katsura-12', 0, 'auto')]
)


def key(field, row, seed, fe):
    return f'{field}/{row}/s{seed}/fe-{fe}'


def done(output):
    seen = set()
    try:
        with open(output) as handle:
            for line in handle:
                if line.strip():
                    r = json.loads(line)
                    seen.add(key(r.get('field'), r.get('row'), r.get('seed'), r.get('field_equations_arg')))
    except FileNotFoundError:
        pass
    return seen


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('rows')
    run = sub.add_parser('run')
    run.add_argument('--example', required=True)
    run.add_argument('--catalog', required=True)
    run.add_argument('--output', required=True)
    run.add_argument('--wall-s', type=int, default=600)
    run.add_argument('--workers', type=int, default=1)
    run.add_argument('--only', default='')
    args = parser.parse_args()
    if args.command == 'rows':
        for field, row, seed, fe in PANEL:
            print(key(field, row, seed, fe))
        return
    seen = done(args.output)
    for field, row, seed, fe in PANEL:
        k = key(field, row, seed, fe)
        if k in seen or not k.startswith(args.only):
            continue
        argv = [args.example, '--field', field, '--row', row, '--seed', str(seed),
                '--field-equations', fe, '--wall-s', str(args.wall_s), '--workers', str(args.workers),
                '--catalog', args.catalog]
        print(k, file=sys.stderr, flush=True)
        started = time.monotonic()
        try:
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=2 * args.wall_s * 3 + 60)
            stdout, code = proc.stdout.strip(), proc.returncode
            err = proc.stderr.strip()[-2000:]
        except subprocess.TimeoutExpired:
            stdout, code, err = '', 'timeout', ''
        record = json.loads(stdout.splitlines()[-1]) if stdout else {
            'schema': 'solving-degree-bounds-v1', 'field': field, 'row': row, 'seed': seed,
            'status': 'no record', 'stderr': err}
        record['field_equations_arg'] = fe
        record['argv'] = argv[1:]
        record['exit'] = code
        record['process_wall_s'] = round(time.monotonic() - started, 3)
        with open(args.output, 'a') as handle:
            handle.write(json.dumps(record, sort_keys=True) + '\n')
        seen.add(k)


if __name__ == '__main__':
    main()
