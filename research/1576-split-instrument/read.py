#!/usr/bin/env python3
"""#1576: the symbolic-split instrument before and after it stopped collecting a per-row vector.

    read.py BEFORE AFTER [--reps N] [--field wide64] [--id-terms] ROW ...

BEFORE and AFTER are `sig_f4_study` built with `--release --features
research-sigf4-split,research-sigf4-usage` from the commit before the fix and the one with it. Each
ROW is generated (`--generate`), read `--reps` times a binary, alternating, at one worker, with the
basis terms held in full (the harness's default) or id-backed (`--id-terms`, the engine's). Prints
one table row per (ROW, binary): the instrument's counts, the median of its symbolic total, the
median share of each part in that total, and the share no part holds.
"""
import argparse
import json
import statistics
import subprocess

PARTS = ('reducer_search_ns', 'multiply_ns', 'interning_ns', 'column_sort_ns')


def read(binary, row, field, flags):
    out = subprocess.run([binary, '--generate', '--field', field, '--name', row, '--workers', '1',
                          '--digest-only', '--engine', 'sigf4', *flags], capture_output=True, text=True, check=True)
    reply = json.loads(out.stdout)
    return reply['statistics']['split']['symbolic'], reply.get('digest') or reply.get('basis_digest')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('before')
    p.add_argument('after')
    p.add_argument('rows', nargs='+')
    p.add_argument('--reps', type=int, default=5)
    p.add_argument('--field', default='wide64')
    p.add_argument('--id-terms', action='store_true')
    a = p.parse_args()
    flags = ['--id-terms'] if a.id_terms else []
    terms = 'ids' if a.id_terms else 'full'
    print('| Row | Terms held | Build | Terms | Lookups | Symbolic total (s) | Reducer search | Products | Interning | '
          'Column sort | In no part |')
    print('|---|---|---|--:|--:|--:|--:|--:|--:|--:|--:|')
    for row in a.rows:
        samples = dict(before=[], after=[])
        digests = set()
        for _ in range(a.reps):
            for name, binary in (('before', a.before), ('after', a.after)):
                split, digest = read(binary, row, a.field, flags)
                samples[name].append(split)
                digests.add(digest)
        if len(digests) != 1:
            raise SystemExit(f'{row}: the two builds return different bases')
        counts = {(s['terms'], s['searches']) for group in samples.values() for s in group}
        if len(counts) != 1:
            raise SystemExit(f'{row}: counts differ between builds or runs: {counts}')
        for name, group in samples.items():
            total = statistics.median(s['total_ns'] for s in group)
            shares = [statistics.median(s[k] / s['total_ns'] for s in group) for k in PARTS]
            rest = statistics.median(1 - sum(s[k] for k in PARTS) / s['total_ns'] for s in group)
            print(f'| `{row}` | {terms} | {name} | {group[0]["terms"]:,} | {group[0]["searches"]:,} | {total / 1e9:.3f} | '
                  + ' | '.join(f'{x:.1%}' for x in shares) + f' | {rest:.1%} |', flush=True)


if __name__ == '__main__':
    main()
