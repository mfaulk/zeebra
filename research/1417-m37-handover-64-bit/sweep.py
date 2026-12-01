#!/usr/bin/env python3
"""#1417 (M37-E): count the handover's coefficient products at 64-bit primes.

    sweep.py --matrix BIN --catalog CATALOG --out sweep.jsonl
             [--rows ID,...] [--degrees 2-9] [--seeds 1-3] [--jobs 12] [--wall-s 900]

Each attempt is a fresh `m34_matrix --stages` process, one worker, unpinned. Arms: `sig`, `mc` per
seed, and `handover` at `continue@D` per seed and degree. `--stages` makes every wall a staged
development figure; the counters and the basis digest are what this sweep is for.

Unlike #1324's sweep this one reads rows at 2^64 - 353, which M36's panel holds untouched: #1417
names that prime. It counts and chooses nothing from them.
"""
import argparse
import json
import subprocess
from concurrent.futures import ThreadPoolExecutor

ROWS = ['mq-full-11-s0@w59', 'mq-full-11-s0@wide64', 'mq-full-12-s0@w59', 'mq-full-12-s0@wide64',
        'eco-13@w59']


def span(text):
    low, _, high = text.partition('-')
    return list(range(int(low), int(high or low) + 1))


def arms(degrees, seeds):
    out = [('sig', ['--engine', 'sig'])]
    for seed in seeds:
        out.append((f'mc/s{seed}', ['--engine', 'mc', '--seed', str(seed)]))
        for degree in degrees:
            out.append((f'handover@{degree}/s{seed}',
                        ['--engine', 'handover', '--carry', f'continue@{degree}',
                         '--seed', str(seed)]))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--matrix', required=True)
    ap.add_argument('--catalog', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--rows', default=','.join(ROWS))
    ap.add_argument('--degrees', default='2-9')
    ap.add_argument('--seeds', default='1-3')
    ap.add_argument('--jobs', type=int, default=12)
    ap.add_argument('--wall-s', type=int, default=900)
    a = ap.parse_args()
    jobs = [(row, arm, flags) for row in a.rows.split(',')
            for arm, flags in arms(span(a.degrees), span(a.seeds))]

    def attempt(job):
        row, arm, flags = job
        argv = [a.matrix, '--catalog', a.catalog, '--id', row, *flags, '--workers', '1',
                '--wall-s', str(a.wall_s), '--stages']
        try:
            done = subprocess.run(argv, capture_output=True, text=True, timeout=a.wall_s + 120)
            reply = json.loads(done.stdout)
        except (subprocess.TimeoutExpired, json.JSONDecodeError) as e:
            reply = {'id': row, 'status': f'harness: {type(e).__name__}'}
        reply.pop('stages', None)
        return dict(reply, arm=arm)

    with ThreadPoolExecutor(a.jobs) as pool, open(a.out, 'a') as out:
        for reply in pool.map(attempt, jobs):
            out.write(json.dumps(reply, sort_keys=True) + '\n')
            out.flush()


if __name__ == '__main__':
    main()
