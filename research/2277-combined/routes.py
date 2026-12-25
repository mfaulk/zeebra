#!/usr/bin/env python3
"""`m34_matrix --route-only` on the candidate binary, with and without `--ranked-on-bilinear`.

    routes.py > routes.tsv

Rows: M40's 24 guards, #2275's 37 rule rows, and the three seeded bilinear rows of #2273, at 1, 8
and 32 workers. Nothing is solved and nothing is timed. `routes.py --check routes.tsv` exits 1 if
the rule fires on a guard row or moves a route or a team.
"""
import collections
import csv
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import plan  # noqa: E402

ARMS = dict(cand=[], ranked=plan.RANKED)
COLUMNS = ['set', 'row', 'workers', 'arm', 'route', 'team', 'ranked_on_bilinear', 'bilinear', 'variables', 'generators']


# The final tree has the rule on: its no-flag arm must decide as the candidate's `ranked` arm did,
# and its `--no-ranked-on-bilinear` arm as the candidate's no-flag arm.
FINAL_ARMS = dict(final=[], off=['--no-ranked-on-bilinear'])


def census(which='cand', arms=ARMS):
    matrix = plan.SIG.store_path(plan.binary(which)[1])
    table = plan.rows()
    listed = [('guard', i) for i in plan.DISPATCH.guard_rows()]
    listed += [(k, i) for k, rows in plan.DISPATCH.rule_rows().items() for i in rows]
    listed += [('bilinear', table[n]) for n in (plan.BB, plan.GL, plan.B8)]
    print('\t'.join(COLUMNS))
    for kind, instance in listed:
        for workers in (1, 8, 32):
            for arm, flags in arms.items():
                reply = json.loads(subprocess.run(
                    [matrix, '--catalog', instance['inputs']['record']['path'], '--id', instance['params']['id'],
                     '--workers', str(workers), '--task', 'gb', '--engine', 'adaptive', '--route-only'] + flags,
                    check=True, capture_output=True, text=True).stdout)
                f = reply['features']
                print('\t'.join(str(v) for v in (
                    kind, instance['params']['id'], workers, arm, reply['route'], reply['team'],
                    reply['ranked_on_bilinear'], f['bilinear'], f['variables'], f['generators'])))


def check(path):
    cells = collections.defaultdict(dict)
    for r in csv.DictReader(open(path), delimiter='\t'):
        cells[(r['set'], r['row'], r['workers'])][r['arm']] = r
    fired = sorted({k[1] for k, v in cells.items() if v['ranked']['ranked_on_bilinear'] == 'True'})
    bad = [k for k, v in cells.items()
           if (k[0] == 'guard' and v['ranked']['ranked_on_bilinear'] == 'True')
           or v['cand']['ranked_on_bilinear'] == 'True'
           or (v['cand']['route'], v['cand']['team']) != (v['ranked']['route'], v['ranked']['team'])]
    sets = collections.Counter(k[0] for k, v in cells.items()
                               if k[2] == '8' and v['ranked']['ranked_on_bilinear'] == 'True')
    print(f'{len(cells)} cells; the rule fires on {len(fired)} rows ({dict(sets)}); {len(bad)} violations')
    for k in bad:
        print('VIOLATION', *k)
    return 1 if bad else 0


def check_final(path, final_path):
    def load(p):
        return {(r['set'], r['row'], r['workers'], r['arm']): (r['route'], r['team'], r['ranked_on_bilinear'])
                for r in csv.DictReader(open(p), delimiter='\t')}
    before, after = load(path), load(final_path)
    bad = [k for k in after
           if after[k] != before[k[:3] + ({'final': 'ranked', 'off': 'cand'}[k[3]],)]]
    fired = len({k[1] for k, v in after.items() if k[3] == 'final' and v[2] == 'True'})
    print(f'{len(after) // 2} cells; with no flag the rule fires on {fired} rows; {len(bad)} cells differ from the candidate')
    for k in bad:
        print('DIFFERS', *k)
    return 1 if bad else 0


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--check':
        sys.exit(check(sys.argv[2]))
    if len(sys.argv) == 4 and sys.argv[1] == '--check-final':
        sys.exit(check_final(sys.argv[2], sys.argv[3]))
    if sys.argv[1:] == ['--final']:
        census('final', FINAL_ARMS)
    else:
        census()
