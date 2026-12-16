#!/usr/bin/env python3
"""Collect #1858's band records: conventional F4 forced (`f4`) and the signature route as the
dispatcher configures it (`adaptive`: every row here takes the signature route by default, so
this is the forced signature route with its team, budgets and size fallback), interleaved in one
process, on the seeded sparse bilinear family at m/n 1.17-1.5.

    run.py BINARY [--set band-fit|band-heldout ...] [--row NAME ...] [--lane K/N]
        [--workers 1,8] [--reps 3] [--arms f4,adaptive] [--wall-s 120] [--features-only] > runs.jsonl

BINARY is #1858's instrument (`research/1858-sparse-bilinear/rows.rs` built as an example;
README). Rows are named as there, `bilinear-<x>x<y>-s<seed>-m<equations>-d<support per mille>`,
at BabyBear. `--lane K/N` takes every N-th selected row from the K-th (0-based), so N processes
pinned to disjoint CPUs cover the set once.
"""
import argparse
import json
from pathlib import Path
import subprocess


def grid(kind, shape, seeds, equations, supports):
    return [(kind, f'bilinear-{shape}-s{s}-m{m}-d{d}')
            for s in seeds for m in equations for d in supports]


# Both sets were written down, and committed, before any row of either was timed. The band-fit
# set extends #1858's fitted grid (6x6, seeds 1 and 2) to 14 and 16 variables, where calls take
# seconds; the held-out set has a seed (6), a block split (6x8) and ratios (1.29, 1.43, 1.25,
# 1.44) that band-fit does not, and is read only after the refit's constants are committed.
ROWS = (
    # 7x7 (14 variables): m/n 1.21, 1.36, 1.50.
    grid('band-fit', '7x7', (4, 5), (17, 19, 21), (100, 200, 300))
    # 8x8 (16 variables): m/n 1.19, 1.375, 1.50.
    + grid('band-fit', '8x8', (4,), (19, 22, 24), (100, 200))
    + grid('band-heldout', '7x7', (6,), (18, 20), (150, 250))
    + grid('band-heldout', '6x8', (6,), (17, 19, 21), (150,))
    + grid('band-heldout', '8x8', (6,), (20, 23), (150,))
)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--set', action='append', choices=('band-fit', 'band-heldout'))
    parser.add_argument('--row', action='append')
    parser.add_argument('--lane', default='0/1')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--reps', default='3')
    parser.add_argument('--arms', default='f4,adaptive')
    parser.add_argument('--wall-s', default='120')
    parser.add_argument('--features-only', action='store_true')
    args = parser.parse_args()
    lane, lanes = map(int, args.lane.split('/'))
    rows = [(kind, row) for kind, row in ROWS
            if (not args.set or kind in args.set) and (not args.row or row in args.row)]
    for kind, row in rows[lane::lanes]:
        argv = [args.binary, '--field', 'babybear', '--row', row, '--workers', args.workers,
                '--reps', args.reps, '--arms', args.arms, '--wall-s', args.wall_s]
        if args.features_only:
            argv.append('--features-only')
        done = subprocess.run([str(a) for a in argv], capture_output=True, text=True)
        for line in done.stdout.splitlines():
            record = json.loads(line)
            record['set'] = kind
            print(json.dumps(record), flush=True)
        if done.returncode != 0:
            print(json.dumps({'kind': 'failed', 'set': kind, 'row': row,
                              'workers': args.workers, 'stderr': done.stderr[-2000:]}),
                  flush=True)


if __name__ == '__main__':
    main()
