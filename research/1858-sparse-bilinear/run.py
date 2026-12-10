#!/usr/bin/env python3
"""Collect #1858's records: each row's dispatch features, then conventional F4, the dispatcher
and the forced signature engine, interleaved, at 1 and 8 workers.

    run.py BINARY [--set fit|heldout ...] [--row NAME ...] [--features-only] > runs.jsonl

BINARY is `rows.rs` built as an example (README). Every row is the seeded bilinear family
(`benchmark_systems::bilinear`, affine, planted) at BabyBear, named
`bilinear-<x>x<y>-s<seed>[-m<equations>]-d<support per mille>`; without `-m` the row is square.
"""
import argparse
import json
from pathlib import Path
import subprocess


def grid(kind, shape, seed, supports, equations, square, reps=3):
    rows = []
    for d in supports:
        for m in equations:
            name = f'bilinear-{shape}-s{seed}' + ('' if m == square else f'-m{m}') + f'-d{d}'
            rows.append((kind, name, reps))
    return rows


# (set, row, reps). Both sets were written down before any time of either was read; the
# held-out set was run only after the rule's constants were fixed on the fitted set.
ROWS = (
    # Fitted: 6x6 (12 variables), seeds 1 and 2, supports 5-30%, m/n 1, 1.25, 1.5, 2. #1850's
    # pair (`-s2-d100`, the square the signature engine wins, and `-s2-m18-d100`) is in it.
    grid('fit', '6x6', 1, (50, 100, 200, 300), (12, 15, 18, 24), 12)
    + grid('fit', '6x6', 2, (50, 100, 200, 300), (12, 15, 18, 24), 12)
    # Held out: other block sizes, an unbalanced split, another seed, a support (15%) and ratios
    # (1.2, 1.4, 1.75) the fit did not see.
    + grid('heldout', '5x5', 3, (50, 150, 300), (10, 12, 15, 20), 10)
    + grid('heldout', '7x7', 3, (50, 150), (14, 17, 21, 28), 14)
    + grid('heldout', '4x8', 3, (100, 200), (12, 15, 18, 24), 12)
    + grid('heldout', '6x6', 3, (150,), (12, 14, 17, 21), 12)
)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--set', action='append', choices=('fit', 'heldout'))
    parser.add_argument('--row', action='append')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--wall-s', default='300')
    parser.add_argument('--features-only', action='store_true',
                        help='the decisions alone, at 1 and 8 workers, for every selected row')
    args = parser.parse_args()
    for kind, row, reps in ROWS:
        if args.set and kind not in args.set or args.row and row not in args.row:
            continue
        argv = [args.binary, '--field', 'babybear', '--row', row, '--workers', args.workers,
                '--reps', str(reps), '--wall-s', args.wall_s]
        if args.features_only:
            argv.append('--features-only')
        done = subprocess.run([str(a) for a in argv], capture_output=True, text=True)
        for line in done.stdout.splitlines():
            record = json.loads(line)
            record['set'] = kind
            print(json.dumps(record), flush=True)
        if done.returncode != 0:
            print(json.dumps({'kind': 'failed', 'set': kind, 'row': row,
                              'stderr': done.stderr[-2000:]}), flush=True)


if __name__ == '__main__':
    main()
