#!/usr/bin/env python3
"""`m34_matrix --route-only` with no flag and under `--m46-rules`: where each dispatch rule fires.

    routes.py BINARY > routes.tsv
    routes.py --check routes.tsv

Rows: every row a job of `plan.py` names and every other row of M45's reads, at 1, 8 and 32
workers. Nothing is solved and nothing is timed. `--check` exits 1 if a rule fires with no flag,
if a rule fires on a guard row, or if `--m46-rules` moves a route or a team anywhere but onto
`Shipping(SparseBilinear)` from 8 workers. The lane rule acts inside the sweep and is not a
dispatch decision: `interreduction-fill.tsv` is its census.
"""
import collections
import concurrent.futures
import csv
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import plan  # noqa: E402

ARMS = dict(off=[], rules=plan.RULES)
FIRES = ['coprime_stop_on_overdetermined', 'promote_first_on_quadratic']
COLUMNS = ['set', 'row', 'workers', 'arm', 'route', 'team'] + FIRES + ['variables', 'generators', 'bilinear']


def kind(name, row):
    if row.get('role') == 'guard':
        return 'guard'
    return row.get('set') or row.get('role') or ('panel' if name in plan.PANEL else 'other')


def census(matrix):
    """Eight calls at a time; the lines come out in row order."""
    def cell(job):
        name, row, workers, arm, flags = job
        reply = json.loads(subprocess.run(
            [matrix, '--catalog', row['inputs']['record']['path'], '--id', row['params']['id'],
             '--workers', str(workers), '--task', 'gb', '--engine', 'adaptive', '--route-only'] + flags,
            check=True, capture_output=True, text=True).stdout)
        f = reply['features']
        return '\t'.join(str(v) for v in (
            [kind(name, row), row['params']['id'], workers, arm, reply['route'], reply['team']]
            + [reply[k] for k in FIRES] + [f['variables'], f['generators'], f['bilinear']]))

    jobs = [(name, row, workers, arm, flags) for name, row in plan.rows().items()
            for workers in (1, 8, 32) for arm, flags in ARMS.items()]
    print('\t'.join(COLUMNS))
    with concurrent.futures.ThreadPoolExecutor(8) as pool:
        for line in pool.map(cell, jobs):
            print(line, flush=True)


def check(path):
    cells = collections.defaultdict(dict)
    for r in csv.DictReader(open(path), delimiter='\t'):
        cells[(r['set'], r['row'], r['workers'])][r['arm']] = r
    bad, fired, moved = [], collections.defaultdict(set), set()
    for key, v in cells.items():
        off, on = v['off'], v['rules']
        for rule in FIRES:
            if off[rule] == 'True' or (key[0] == 'guard' and on[rule] == 'True'):
                bad.append((rule,) + key)
            if on[rule] == 'True':
                fired[rule].add(key[1])
        if (off['route'], off['team']) != (on['route'], on['team']):
            moved.add(key[1])
            if key[0] == 'guard' or on['route'] != 'Shipping(SparseBilinear)' or int(key[2]) < 8:
                bad.append(('moved',) + key)
    rows = len({k[1] for k in cells})
    print(f'{len(cells)} cells on {rows} rows; ' + '; '.join(f'{r} fires on {len(fired[r])} rows' for r in FIRES)
          + f'; the route moves on {len(moved)} rows; {len(bad)} violations')
    for b in bad:
        print('VIOLATION', *b)
    return 1 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--check':
        sys.exit(check(sys.argv[2]))
    census(sys.argv[1])
