#!/usr/bin/env python3
"""Forced routes beside the dispatcher with each of package R's switches, at small rungs.

    run.py bilinear ROWS_BINARY [--workers 1,8] [--reps 3] [--wall-s 120] > bilinear.jsonl
    run.py catalog M34_MATRIX INPUTS_GLOB [--workers 1,8] [--reps 3] [--wall-s 120]
        [--row DIRECTORY]... [--arms ARM,...] > catalog.jsonl

`bilinear` drives #1858's instrument (`research/1858-sparse-bilinear/rows.rs` built as an
example), which interleaves its arms inside one process and compares every basis with the first
arm's. `catalog` drives `examples/m34_matrix`, one process an attempt, the arms rotated by
repetition; INPUTS_GLOB matches one-record catalogs as `census.py`'s does. Every record gains a
`family`. Arms:

| Arm | What runs |
|---|---|
| `f4` | conventional F4 forced |
| `sig` | the signature engine forced |
| `adaptive` | the dispatcher as shipped |
| `rule`, `sparse` | the dispatcher with `bilinear_conventional`, `sparse_bilinear_conventional` |
| `cubic`, `linear`, `both` | the dispatcher with `sparse_cubic`, `sparse_cubic_linear`, both |
"""
import argparse
import glob
import json
import mmap
import os
import re
import subprocess
import sys

# (family, field, row). `ks`: Kipnis-Shamir MinRank, overdetermined (#1850's rule fires) and
# square (it does not). `sparse`: the seeded bilinear family with sparse support, overdetermined
# (#1858's rule fires) and square. `control`: the full-support family, which neither moves.
BILINEAR = (
    ('ks', 'gf31', 'ks-m6-n6-k4-r3-s1'),
    ('ks', 'gf31', 'ks-m6-n6-k5-r3-s1'),
    ('ks', 'gf31', 'ks-m6-n6-k5-r3-s2'),
    ('ks', 'gf31', 'ks-m6-n6-k6-r3-s1'),
    ('ks', 'gf31', 'ks-m7-n7-k4-r4-s1'),
    ('ks', 'gf31', 'ks-m7-n7-k5-r4-s1'),
    ('ks', 'gf31', 'ks-m8-n8-k4-r5-s1'),
    ('ks', 'gf31', 'ks-m8-n8-k5-r4-s1'),
    ('ks-square', 'gf31', 'ks-m4-n4-k4-r2-s1'),
    ('ks-square', 'gf31', 'ks-m5-n5-k4-r3-s1'),
    ('sparse', 'babybear', 'bilinear-6x6-s1-m15-d50'),
    ('sparse', 'babybear', 'bilinear-6x6-s1-m15-d100'),
    ('sparse', 'babybear', 'bilinear-6x6-s1-m18-d100'),
    ('sparse', 'babybear', 'bilinear-6x6-s1-m15-d200'),
    ('sparse', 'babybear', 'bilinear-6x6-s1-m18-d200'),
    ('sparse', 'babybear', 'bilinear-6x6-s2-m18-d100'),
    ('sparse', 'babybear', 'bilinear-5x5-s3-m15-d150'),
    ('sparse', 'babybear', 'bilinear-4x8-s3-m15-d100'),
    ('sparse', 'babybear', 'bilinear-4x8-s3-m18-d200'),
    ('sparse', 'babybear', 'bilinear-7x7-s3-m17-d150'),
    ('sparse', 'babybear', 'bilinear-7x7-s3-m21-d150'),
    ('sparse', 'babybear', 'bilinear-7x7-s3-m28-d150'),
    ('sparse-square', 'babybear', 'bilinear-6x6-s2-d100'),
    ('sparse-square', 'babybear', 'bilinear-6x6-s1-d200'),
    ('control', 'babybear', 'bilinear-5x5-s1'),
    ('control', 'babybear', 'bilinear-6x6-s1'),
    ('control', 'babybear', 'bilinear-6x6-s1-m18'),
    ('control', 'babybear', 'bilinear-7x7-s1-m21'),
)

# (family, catalog directory name). The AIR chain rows are the frontier's; the Poseidon2 rows at
# KoalaBear are #1878's.
CUBIC = (
    ('air-chain', 'babybear__poseidon2-air-chain-1'),
    ('air-chain', 'babybear__poseidon2-air-chain-2'),
    ('poseidon2-koalabear', 'koalabear__poseidon2-rf2-rp0-s0'),
    ('poseidon2-koalabear', 'koalabear__poseidon2-rf2-rp2-s0'),
    ('poseidon2-koalabear', 'koalabear__poseidon2-rf2-rp2-s1'),
    ('poseidon2-koalabear', 'koalabear__poseidon2-rf2-rp3-s0'),
    ('poseidon2-koalabear', 'koalabear__poseidon2-rf2-rp3-s1'),
    # The one catalog row outside its family that `bilinear_conventional` moves (`routes.tsv`).
    ('phosphorylation', 'p31__gen-phosphorylation-7'),
)
CUBIC_ARMS = {
    'f4': ['--engine', 'f4'],
    'sig': ['--engine', 'sig'],
    'adaptive': ['--engine', 'adaptive'],
    'cubic': ['--engine', 'adaptive', '--sparse-cubic'],
    'linear': ['--engine', 'adaptive', '--sparse-cubic-linear'],
    'both': ['--engine', 'adaptive', '--sparse-cubic', '--sparse-cubic-linear'],
    'rule': ['--engine', 'adaptive', '--bilinear-conventional'],
}
FAMILY_ARMS = {'phosphorylation': ('f4', 'sig', 'adaptive', 'rule')}
DEFAULT_ARMS = ('f4', 'sig', 'adaptive', 'cubic', 'linear', 'both')


def emit(record):
    print(json.dumps(record), flush=True)


def bilinear(args):
    for family, field, row in BILINEAR:
        if args.row and row not in args.row:
            continue
        argv = [args.binary, '--field', field, '--row', row, '--workers', args.workers,
                '--reps', str(args.reps), '--wall-s', str(args.wall_s),
                '--arms', 'f4,sig,adaptive,rule,sparse']
        done = subprocess.run(argv, capture_output=True, text=True)
        for line in done.stdout.splitlines():
            emit(dict(json.loads(line), family=family))
        if done.returncode != 0:
            emit({'kind': 'failed', 'family': family, 'row': row, 'stderr': done.stderr[-2000:]})


def cubic(args):
    newest = {}
    for path in glob.glob(args.inputs):
        name = os.path.basename(os.path.dirname(os.path.dirname(path)))
        if name not in newest or os.path.getmtime(path) > os.path.getmtime(newest[name]):
            newest[name] = path
    for family, name in CUBIC:
        if args.row and name not in args.row:
            continue
        arms = [a for a in FAMILY_ARMS.get(family, DEFAULT_ARMS)
                if not args.arms or a in args.arms.split(',')]
        path = newest[name]
        with open(path, 'rb') as handle:
            with mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as text:
                rid = re.search(rb'"id": ?"([^"]+)"', text).group(1).decode()
        for workers in args.workers.split(','):
            for rep in range(args.reps):
                for i in range(len(arms)):
                    arm = arms[(i + rep) % len(arms)]
                    argv = [args.binary, '--catalog', path, '--id', rid, '--workers', workers,
                            '--wall-s', str(args.wall_s), '--wall-grace-s', '10'] + CUBIC_ARMS[arm]
                    done = subprocess.run(argv, capture_output=True, text=True)
                    reply = json.loads(done.stdout) if done.stdout.strip() else {}
                    emit({'kind': 'attempt', 'family': family, 'row': rid, 'arm': arm,
                          'workers': int(workers), 'rep': rep, 'status': reply.get('status'),
                          'wall_s': (reply.get('call_ns') or 0) / 1e9 or None,
                          'route': reply.get('route'), 'team': reply.get('team'),
                          'basis_sha256': reply.get('basis_sha256'),
                          'peak_rss_bytes': reply.get('peak_rss_bytes'),
                          'error': reply.get('error'), 'exit': done.returncode})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('family', choices=('bilinear', 'catalog'))
    parser.add_argument('binary')
    parser.add_argument('inputs', nargs='?')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--reps', type=int, default=3)
    parser.add_argument('--wall-s', type=int, default=120)
    parser.add_argument('--row', action='append')
    parser.add_argument('--arms', help='catalog only: the arms to run, comma separated')
    args = parser.parse_args()
    if args.family == 'catalog' and not args.inputs:
        sys.exit('catalog needs INPUTS_GLOB')
    (bilinear if args.family == 'bilinear' else cubic)(args)


if __name__ == '__main__':
    main()
