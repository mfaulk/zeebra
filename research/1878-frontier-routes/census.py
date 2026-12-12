#!/usr/bin/env python3
"""The route each catalog row takes under each of package R's switches, without solving.

    census.py BINARY INPUTS_GLOB [--workers 1,8] [--jobs 8] > routes.tsv

BINARY is `examples/m34_matrix`. INPUTS_GLOB matches one-record catalogs, for example
'/buildcache/bench-jobs/*/inputs/*/record/record.json'; the newest file of each directory name
is read. One line a row, worker count and arm: id, workers, arm, route, team, then the features
the dispatcher read. A row whose shape the binary does not build has route `failed`.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import glob
import json
import mmap
import os
import re
import subprocess
import sys

ARMS = {
    'default': [],
    'sparse_cubic': ['--sparse-cubic'],
    'sparse_cubic_linear': ['--sparse-cubic-linear'],
    'bilinear_conventional': ['--bilinear-conventional'],
    'sparse_bilinear_conventional': ['--sparse-bilinear-conventional'],
}
FEATURES = ('variables', 'generators', 'linear_generators', 'min_nonlinear_degree', 'max_degree',
            'terms', 'monomials', 'bilinear', 'generator_variables', 'top_variables')


def record_id(path):
    """The record's id; a catalog written with sorted keys has it after the equations."""
    with open(path, 'rb') as handle:
        with mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ) as text:
            return re.search(rb'"id": ?"([^"]+)"', text).group(1).decode()


def catalogs(pattern):
    newest = {}
    for path in glob.glob(pattern):
        name = os.path.basename(os.path.dirname(os.path.dirname(path)))
        if name not in newest or os.path.getmtime(path) > os.path.getmtime(newest[name]):
            newest[name] = path
    for _, path in sorted(newest.items()):
        yield record_id(path), path


def read(binary, rid, path, workers, arm):
    command = [binary, '--catalog', path, '--id', rid, '--engine', 'adaptive', '--workers',
               str(workers), '--route-only'] + ARMS[arm]
    done = subprocess.run(command, capture_output=True, text=True)
    reply = json.loads(done.stdout) if done.returncode == 0 and done.stdout.strip() else {}
    features = reply.get('features') or {}
    route = reply.get('route') or reply.get('status') or 'failed'
    return [rid, str(workers), arm, route, str(reply.get('team', ''))] + [
        str(features.get(k, '')).lower() for k in FEATURES]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('binary')
    parser.add_argument('inputs')
    parser.add_argument('--workers', default='1,8')
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    cells = [(rid, path, int(w), arm) for rid, path in catalogs(args.inputs)
             for w in args.workers.split(',') for arm in ARMS]
    print('\t'.join(('id', 'workers', 'arm', 'route', 'team') + FEATURES))
    with ThreadPoolExecutor(args.jobs) as pool:
        for line in pool.map(lambda cell: read(args.binary, *cell), cells):
            print('\t'.join(line))
            sys.stdout.flush()


if __name__ == '__main__':
    main()
