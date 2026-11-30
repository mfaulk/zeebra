#!/usr/bin/env python3
"""#1324 (M36-D): sweep the handover boundary on development rows.

    sweep.py --matrix BIN --catalog CATALOG --panel PANEL --out sweep.jsonl
             [--rows ID,...] [--degrees 2-9] [--seeds 1] [--cpus 40-47] [--wall-s 300]

Each attempt is a fresh `m34_matrix` process pinned to one CPU, one worker. Arms: `sig`, `mc`,
`adaptive`, and `handover` at `continue@D` for every D and at `continue@fall`. Development mode:
attempts run side by side on the CPUs given, so walls are comparable within a row and nothing more.
Untouched rows are refused.
"""
import argparse
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from queue import Queue

ROWS = ['eco-12@m31', 'eco-13@m31', 'eco-12@goldilocks', 'gen-chandrasekhar-h-11@m31',
        'gen-chandrasekhar-h-12@m31', 'gen-chandrasekhar-h-13@m31', 'katsura-12@m31',
        'mq-full-11-s0@m31']


def span(text):
    low, _, high = text.partition('-')
    return list(range(int(low), int(high or low) + 1))


def arms(degrees, seeds):
    out = [('sig', ['--engine', 'sig']), ('adaptive', ['--engine', 'adaptive'])]
    for seed in seeds:
        out.append((f'mc/s{seed}', ['--engine', 'mc', '--seed', str(seed)]))
        for boundary in [*map(str, degrees), 'fall']:
            out.append((f'handover@{boundary}/s{seed}',
                        ['--engine', 'handover', '--carry', f'continue@{boundary}',
                         '--seed', str(seed)]))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--matrix', required=True)
    ap.add_argument('--catalog', required=True)
    ap.add_argument('--panel', required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--rows', default=','.join(ROWS))
    ap.add_argument('--degrees', default='2-9')
    ap.add_argument('--seeds', default='1')
    ap.add_argument('--cpus', default='40-47')
    ap.add_argument('--wall-s', type=int, default=300)
    a = ap.parse_args()
    split = {r['id']: r['split'] for r in json.load(open(a.panel))['rows']}
    rows = a.rows.split(',')
    held = [r for r in rows if split.get(r) != 'development']
    if held:
        sys.exit(f'not development rows: {held}')
    cpus = Queue()
    for cpu in span(a.cpus):
        cpus.put(cpu)
    jobs = [(row, arm, flags) for row in rows
            for arm, flags in arms(span(a.degrees), span(a.seeds))]

    def attempt(job):
        row, arm, flags = job
        cpu = cpus.get()
        try:
            argv = ['taskset', '-c', str(cpu), a.matrix, '--catalog', a.catalog, '--id', row,
                    *flags, '--workers', '1', '--wall-s', str(a.wall_s)]
            done = subprocess.run(argv, capture_output=True, text=True, timeout=a.wall_s + 120)
            reply = json.loads(done.stdout)
        except (subprocess.TimeoutExpired, json.JSONDecodeError) as e:
            reply = {'id': row, 'status': f'harness: {type(e).__name__}'}
        finally:
            cpus.put(cpu)
        reply.pop('stages', None)
        reply.pop('counters', None)
        return dict(reply, arm=arm, cpu=cpu)

    with ThreadPoolExecutor(cpus.qsize()) as pool, open(a.out, 'a') as out:
        for reply in pool.map(attempt, jobs):
            out.write(json.dumps(reply, sort_keys=True) + '\n')
            out.flush()


if __name__ == '__main__':
    main()
