#!/usr/bin/env python3
"""#2480: run `resultant_recost` over the ladder, one process an arm, appending to a JSONL.

    run.py --example BIN --output records.jsonl [--fields m31,goldilocks,p32003]
           [--degrees 3,9,27,81] [--wall-s 600] [--strategies lex,fglm]
           [--direct-lex-max-degree 9] [--dense-max-degree 81] [--only ARM]

One process per (field, degree, arm, strategy) so that a Gröbner arm that runs out of its budget
cannot take the eliminant records with it. The Gröbner arms run under the example's own F4 wall
limit and, as a backstop, a subprocess timeout of twice that; a timed-out process is recorded as
a `status: timeout` line so the row's absence is a fact and not a gap. Direct lex runs only up to
`--direct-lex-max-degree` (it did not finish `d = 27` in 300 s on the laptop) and the dense kernel
only up to `--dense-max-degree`; above it the eliminant arm runs the Euclidean kernel alone, the
half-GCD kernel being the same kernel below its crossover. A task the output already holds is
skipped, so an interrupted ladder resumes. Every record gains `exit` and `process_wall_s`, a
development figure like every other timing here.
"""
import argparse
import json
import subprocess
import sys
import time

ARMS = ('eliminant', 'points', 'grobner')


def key_of(record):
    return (record['field'], record['degree'], record['arm'], record.get('strategy') or '',
            record.get('kernel_set') or '')


def existing(path):
    keys = set()
    try:
        with open(path) as handle:
            for line in handle:
                line = line.strip()
                if line:
                    keys.add(key_of(json.loads(line)))
    except FileNotFoundError:
        pass
    return keys


def tasks(args):
    fields = args.fields.split(',')
    degrees = [int(d) for d in args.degrees.split(',')]
    strategies = args.strategies.split(',')
    for degree in degrees:
        for field in fields:
            for arm in ARMS:
                if args.only and arm != args.only:
                    continue
                if arm == 'grobner':
                    for strategy in strategies:
                        if strategy == 'lex' and degree > args.direct_lex_max_degree:
                            continue
                        yield field, degree, arm, strategy, ''
                elif arm == 'eliminant':
                    kernel = 'all' if degree <= args.dense_max_degree else 'euclidean'
                    yield field, degree, arm, '', kernel
                else:
                    yield field, degree, arm, '', ''


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--example', required=True)
    parser.add_argument('--output', required=True)
    parser.add_argument('--fields', default='m31,goldilocks,p32003')
    parser.add_argument('--degrees', default='3,9,27,81')
    parser.add_argument('--wall-s', type=int, default=600)
    parser.add_argument('--strategies', default='lex,fglm')
    parser.add_argument('--direct-lex-max-degree', type=int, default=9)
    parser.add_argument('--dense-max-degree', type=int, default=81)
    parser.add_argument('--only', choices=ARMS)
    parser.add_argument('--seed', type=int, default=0)
    args = parser.parse_args()

    done = existing(args.output)
    for field, degree, arm, strategy, kernel in tasks(args):
        if (field, degree, arm, strategy, kernel) in done:
            print('skip', field, degree, arm, strategy, kernel, file=sys.stderr)
            continue
        argv = [args.example, '--field', field, '--degree', str(degree), '--arm', arm,
                '--wall-s', str(args.wall_s), '--seed', str(args.seed)]
        if strategy:
            argv += ['--strategy', strategy]
        if kernel:
            argv += ['--kernel', kernel]
        print('run ', field, degree, arm, strategy, kernel, file=sys.stderr, flush=True)
        started = time.monotonic()
        try:
            proc = subprocess.run(argv, capture_output=True, text=True, timeout=2 * args.wall_s + 60)
            stdout, code, err = proc.stdout, proc.returncode, proc.stderr
        except subprocess.TimeoutExpired:
            stdout, code, err = '', 'timeout', ''
        wall = round(time.monotonic() - started, 3)
        lines = [l for l in stdout.splitlines() if l.strip()]
        if not lines:
            lines = [json.dumps({'schema': 'resultant-recost-v1', 'arm': arm, 'field': field,
                                 'degree': degree, 'strategy': strategy or None,
                                 'status': 'timeout' if code == 'timeout' else 'crashed',
                                 'stderr_tail': err[-2000:]})]
        with open(args.output, 'a') as handle:
            for line in lines:
                record = json.loads(line)
                record['argv'] = argv[1:]
                record['exit'] = code
                record['process_wall_s'] = wall
                record['kernel_set'] = kernel
                if strategy:
                    record['strategy'] = strategy if record.get('strategy') is None else record['strategy']
                handle.write(json.dumps(record, sort_keys=True) + '\n')
        if err.strip() and code not in (0, 'timeout'):
            print(err[-2000:], file=sys.stderr)


if __name__ == '__main__':
    main()
