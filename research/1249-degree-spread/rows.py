#!/usr/bin/env python3
"""#1249 / #1151: the rows of the `DegreeSpread` read, as `corpus-instance-v1` catalogs.

    rows.py development > development.json
    rows.py held-out    > held-out.json
    rows.py list                              # set, id and role, one per line

Ladder and planted rows come from the #1007 structural generators (`tools/m34_structural_corpus.py`);
the Symbolic Data rows are copied from the M34 public corpus, development cohort only. No M34
validation or untouched cohort row is emitted: `main` asserts it.
"""
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_structural_corpus as corpus  # noqa: E402

corpus.FIELDS.update(babybear=2013265921, koalabear=2130706433, goldilocks=2**64 - 2**32 + 1)
PD = 'zb/planted-dense'
PS = 'zb/planted-sparse'
P = corpus.P
PUBLIC = ROOT / 'research/m34-public-corpus/catalog.json'


def ladder(name, n):
    return P(f'{name}-{n}', name, name=name, n=n)


def planted(n, degrees, seed, tag, terms=None):
    kind, family = ('ps', PS) if terms else ('pd', PD)
    extra = dict(terms=terms) if terms else {}
    return P(f'{kind}-{n}-{len(degrees)}-{tag}-s{seed}', family, seed, n=n, degrees=degrees, **extra)


# (problem or public id, fields, role). Development: the rows the two issues and the notes they
# cite already read, and every M34 development-cohort row `DegreeSpread` refuses today.
DEVELOPMENT = [
    (ladder('cyclic', 7), ['p31'], 'target'),
    (ladder('cyclic', 8), ['p31'], 'target'),
    (planted(6, [2] * 4 + [4] * 4, 1, 'd2d4'), ['p31'], 'target'),
    (planted(7, [2] * 4 + [4] * 3, 1, 'd2d4'), ['p31'], 'target'),
    (planted(6, [3] * 4 + [5] * 2, 1, 'd3d5'), ['p31'], 'target'),
    ('sd-ellipsoid-m2', ['p31'], 'target'),
    (ladder('cyclic', 6), ['p31'], 'adverse'),
    (ladder('reimer', 6), ['p31'], 'adverse'),
    (ladder('reimer', 7), ['p31'], 'adverse'),
    ('sd-hairer-2', ['p31'], 'adverse'),
    ('sd-hairer-2-1', ['p31'], 'adverse'),
    ('sd-butcher', ['p31'], 'adverse'),
    ('sd-fourbodyproblem', ['p31'], 'adverse'),
    ('sd-heron', ['p31'], 'adverse'),
    ('sd-ellipsoid-2', ['p31'], 'adverse'),
    ('sd-ellipsoid-4', ['p31'], 'adverse'),
]

# Held-out: declared on #1249 before any of these was solved. Sizes, seeds, shapes and primes the
# development set does not hold.
HELD_OUT = []


def records(rows, split):
    public = {r['id']: r for r in json.loads(PUBLIC.read_text())}
    cohorts = json.loads((ROOT / 'research/m34-gate-h/s0/cohorts.json').read_text())['assignments']
    out = []
    for problem, fields, role in rows:
        for field in fields:
            if isinstance(problem, str):
                key = f'{problem}@{field}'
                assert cohorts[key] == 'development', key
                rec = dict(public[key])
            else:
                rec = corpus.record(problem, corpus.build(problem), field)
            rec['read'] = dict(issue=1249, split=split, role=role)
            out.append(rec)
    return out


def main():
    sets = {'development': DEVELOPMENT, 'held-out': HELD_OUT}
    if sys.argv[1] == 'list':
        for split, rows in sets.items():
            for rec in records(rows, split):
                print(split, rec['id'], rec['read']['role'])
        return
    recs = records(sets[sys.argv[1]], sys.argv[1])
    sys.stdout.write('[\n' + ',\n'.join(json.dumps(r, separators=(',', ':')) for r in recs) + '\n]\n')


if __name__ == '__main__':
    main()
