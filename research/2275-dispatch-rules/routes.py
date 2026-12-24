#!/usr/bin/env python3
"""`m34_matrix --route-only` on every row of #2275's read, under each rule switch (nothing is solved).

    routes.py > routes.tsv

One line a row, worker count and arm: `off` (no flag), `r1` (`--bilinear-conventional`), `r2`
(`--sparse-bilinear-conventional`), `both`. The binary is the S tree's, from the pinned store.
A development run: no reservation, no timing.
"""
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import plan  # noqa: E402

ARMS = dict(off=[], r1=['--bilinear-conventional'], r2=['--sparse-bilinear-conventional'],
            both=['--bilinear-conventional', '--sparse-bilinear-conventional'])


def main():
    matrix = plan.stored(plan.S_TREE['sha256'])
    print('set\trow\tworkers\tarm\troute\tteam\tbilinear\tvariables\tgenerators\tgenerator_variables\ttop_variables')
    for kind, instance in plan.all_rows():
        for workers in (1, 8, 32):
            for arm, flags in ARMS.items():
                reply = json.loads(subprocess.run(
                    [matrix, '--catalog', instance['inputs']['record']['path'], '--id', instance['params']['id'],
                     '--workers', str(workers), '--task', 'gb', '--engine', 'adaptive', '--route-only'] + flags,
                    check=True, capture_output=True, text=True).stdout)
                f = reply['features']
                print('\t'.join(str(v) for v in (
                    kind, instance['params']['id'], workers, arm, reply['route'], reply['team'], f['bilinear'],
                    f['variables'], f['generators'], f['generator_variables'], f['top_variables'])))


if __name__ == '__main__':
    main()
