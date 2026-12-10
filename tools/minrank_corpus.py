#!/usr/bin/env python3
"""#1789: three algebraic modellings of a planted MinRank pencil, as `corpus-instance-v1` records.

    tools/minrank_corpus.py catalog minrank-ks-m6-n6-k9-r3-s1@gf31 ... > catalog.json
    tools/minrank_corpus.py ms minrank-sm-m6-n6-k9-r3-s1@gf31 > in.ms      # msolve input
    tools/minrank_corpus.py planted minrank-sm-m6-n6-k9-r3-s1@gf31         # the planted assignment

A row is `minrank-<model>-<pencil>`, with the pencil `m<m>-n<n>-k<K>-r<r>-s<seed>@<field>` of
`tools/minrank_pencil.py`: M(x) = M0 + x1 M1 + ... + xK MK, m x n, target rank r. Every modelling
of one pencil names x1..xK first, in that order, and has the planted point x* of the pencil.

- **`ks`, Kipnis–Shamir** (Kipnis and Shamir, CRYPTO 1999). The right kernel of M(x) holds n - r
  vectors in systematic form, the columns of [I_(n-r); Y] with Y an r x (n - r) matrix of unknowns
  `y1..` in row-major order: M(x) [I; Y] = 0. m (n - r) equations of degree 2, bilinear in x and Y
  plus the affine part M0 + ... in x. Planted Y = -B2^-1 B1 for M(x*) = A [B1 | B2].
- **`minors`.** Every (r + 1) x (r + 1) minor of M(x), rows outer and columns inner, both subsets in
  lexicographic order: C(m, r + 1) C(n, r + 1) equations of degree r + 1 in x alone.
- **`sm`, support minors** (Bardet, Bros, Cabarcas, Gaborit, Perlner, Smith-Tone, Tillich, Verbel,
  ASIACRYPT 2020). Each row of M(x) lies in the row space of an r x n matrix C, so for each row i
  and each (r + 1)-subset T of columns, sum_t (-1)^t M(x)[i, T_t] c_(T - T_t) = 0, the Laplace
  expansion of the minor of [row i; C] on T. The c_S are C's maximal minors, one per r-subset S in
  lexicographic order, unknowns `c1..`, except the last, S0 = the last r columns, which is fixed to
  1 (Plücker coordinates are projective). m C(n, r + 1) equations of degree 2, bilinear in x and c;
  the Plücker relations are not added. Planted c_S = det B[:, S] / det B[:, S0].

The three share their `formulation_id`, so a split keeps the modellings of a pencil together.
"""
import argparse
from functools import lru_cache
from itertools import combinations
import json
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import corpus_lineage  # noqa: E402
import m34_public_corpus as public  # noqa: E402
import minrank_pencil as pencils  # noqa: E402

REPOSITORY = 'https://github.com/mfaulk/zeebra'
PATH = 'tools/minrank_corpus.py'
MODELS = ('ks', 'minors', 'sm')
ROW = re.compile(r'minrank-(?P<model>[a-z]+)-(?P<pencil>.+)')
CONVENTIONS = {
    'ks': 'Kipnis-Shamir: M(x) [I_(n-r); Y] = 0, Y an r x (n-r) matrix of unknowns y1.. in row-major order',
    'minors': 'every (r+1)-minor of M(x), row subsets outer and column subsets inner, both lexicographic',
    'sm': ('support minors: for each row i of M(x) and (r+1)-subset T of columns, '
           'sum_t (-1)^t M(x)[i,T_t] c_(T minus T_t) = 0; c1.. are the r-subsets in lexicographic order '
           'but the last, whose minor is fixed to 1; no Plucker relations'),
}


def parse(row):
    """(model, pencil name), or a ValueError naming what is wrong with the row."""
    match = ROW.fullmatch(row)
    if not match or match['model'] not in MODELS:
        raise ValueError(f'{row}: not a row minrank-<{"|".join(MODELS)}>-<pencil>')
    pencils.parse(match['pencil'])
    return match['model'], match['pencil']


# --- Polynomials: {monomial: coefficient}, a monomial packed as an integer, 8 bits per exponent --

BITS = 8


def _add(polynomials, p):
    out = {}
    for polynomial in polynomials:
        for monomial, c in polynomial.items():
            out[monomial] = (out.get(monomial, 0) + c) % p
    return {m: c for m, c in out.items() if c}


def _multiply(a, b, p):
    out = {}
    for ma, ca in a.items():
        for mb, cb in b.items():
            out[ma + mb] = (out.get(ma + mb, 0) + ca * cb) % p
    return {m: c for m, c in out.items() if c}


def _scale(polynomial, c, p):
    return {m: v * c % p for m, v in polynomial.items() if v * c % p}


def _variable(index):
    return {1 << (BITS * index): 1}


def _exponents(monomial, count):
    return [(monomial >> (BITS * i)) & ((1 << BITS) - 1) for i in range(count)]


def _entries(instance):
    """M(x) as affine polynomials, x first."""
    constant, *terms = instance['matrices']

    def entry(i, j):
        polynomial = {0: constant[i][j]} if constant[i][j] else {}
        for t, matrix in enumerate(terms):
            if matrix[i][j]:
                polynomial[1 << (BITS * t)] = matrix[i][j]
        return polynomial
    return [[entry(i, j) for j in range(instance['n'])] for i in range(instance['m'])]


# --- Numbers mod p, for the planted assignment ------------------------------------------------

def _determinant(matrix, p):
    rows, sign = [list(r) for r in matrix], 1
    for column in range(len(rows)):
        pivot = next((i for i in range(column, len(rows)) if rows[i][column] % p), None)
        if pivot is None:
            return 0
        if pivot != column:
            rows[column], rows[pivot], sign = rows[pivot], rows[column], -sign
        inverse = pow(rows[column][column], -1, p)
        for i in range(column + 1, len(rows)):
            factor = rows[i][column] * inverse % p
            rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[column])]
    out = sign
    for i in range(len(rows)):
        out = out * rows[i][i] % p
    return out % p


def _solve(square, right, p):
    """X with square X = right, square invertible."""
    size = len(square)
    rows = [list(square[i]) + list(right[i]) for i in range(size)]
    for column in range(size):
        pivot = next(i for i in range(column, size) if rows[i][column] % p)
        rows[column], rows[pivot] = rows[pivot], rows[column]
        inverse = pow(rows[column][column], -1, p)
        rows[column] = [v * inverse % p for v in rows[column]]
        for i in range(size):
            if i != column and rows[i][column]:
                factor = rows[i][column]
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[column])]
    return [row[size:] for row in rows]


# --- The modellings -----------------------------------------------------------------------------

def _ks(instance):
    m, n, k, r, p = (instance[key] for key in ('m', 'n', 'k', 'r', 'p'))
    free = n - r
    entries = _entries(instance)
    equations = []
    for i in range(m):
        for j in range(free):
            parts = [entries[i][j]]
            parts += [_multiply(entries[i][free + l], _variable(k + l * free + j), p) for l in range(r)]
            equations.append(_add(parts, p))
    names = [f'y{i + 1}' for i in range(r * free)]
    b = instance['b']
    y = _solve([row[free:] for row in b], [row[:free] for row in b], p)
    planted = [(-v) % p for row in y for v in row]
    return names, equations, planted


def _minors(instance):
    m, n, r, p = (instance[key] for key in ('m', 'n', 'r', 'p'))
    entries = _entries(instance)

    @lru_cache(maxsize=None)
    def minor(rows, columns):
        if len(rows) == 1:
            return entries[rows[0]][columns[0]]
        parts = []
        for t, column in enumerate(columns):
            if entries[rows[0]][column]:
                rest = minor(rows[1:], columns[:t] + columns[t + 1:])
                parts.append(_scale(_multiply(entries[rows[0]][column], rest, p), -1 if t % 2 else 1, p))
        return _add(parts, p)
    equations = [minor(rows, columns) for rows in combinations(range(m), r + 1)
                 for columns in combinations(range(n), r + 1)]
    return [], equations, []


def _sm(instance):
    m, n, k, r, p = (instance[key] for key in ('m', 'n', 'k', 'r', 'p'))
    subsets = list(combinations(range(n), r))
    fixed = subsets[-1]
    index = {s: i for i, s in enumerate(subsets[:-1])}
    entries = _entries(instance)

    def coordinate(subset):
        return {0: 1} if subset == fixed else _variable(k + index[subset])
    equations = []
    for i in range(m):
        for columns in combinations(range(n), r + 1):
            parts = [_scale(_multiply(entries[i][column], coordinate(columns[:t] + columns[t + 1:]), p),
                            -1 if t % 2 else 1, p) for t, column in enumerate(columns)]
            equations.append(_add(parts, p))
    b = instance['b']
    scale = pow(_determinant([[row[j] for j in fixed] for row in b], p), -1, p)
    planted = [_determinant([[row[j] for j in s] for row in b], p) * scale % p for s in subsets[:-1]]
    return [f'c{i + 1}' for i in range(len(subsets) - 1)], equations, planted


BUILD = {'ks': _ks, 'minors': _minors, 'sm': _sm}


def _system(row):
    model, name = parse(row)
    instance = pencils.pencil(name)
    names, equations, planted = BUILD[model](instance)
    return model, instance, [f'x{i + 1}' for i in range(instance['k'])] + names, equations, instance['x'] + planted


def planted(row):
    """The planted assignment of every variable of the row, in the record's order."""
    return _system(row)[4]


def point(row, values):
    """A solution of the modelling as a point of the statement: its first K coordinates."""
    return [int(v) for v in values[:pencils.parse(parse(row)[1])['k']]]


def record(row, revision, task='T-GB'):
    """The `corpus-instance-v1` record of one row."""
    if not re.fullmatch('[0-9a-f]{40}', revision):
        raise ValueError(f'{revision}: not a full commit id')
    model, instance, variables, equations, values = _system(row)
    m, n, k, r, p = (instance[key] for key in ('m', 'n', 'k', 'r', 'p'))
    count = len(variables)
    rendered = [[dict(exponents=e, coefficient=[str(c)])
                 for e, c in sorted((_exponents(monomial, count), c) for monomial, c in equation.items())]
                for equation in equations]
    family_parameters = dict(m=m, n=n, k=k, r=r)
    pencil_id = instance['name']
    value = {
        'schema': 'corpus-instance-v1',
        'id': row,
        'field': {'characteristic': str(p), 'extension_degree': 1, 'defining_polynomial': []},
        'variables': variables,
        'order': 'grevlex',
        'task': task,
        'equations': rendered,
        'generator': {'repository': REPOSITORY, 'revision': revision, 'path': PATH,
                      'call': ['python3', PATH, 'catalog', row], 'seed': instance['seed'],
                      'parameters': dict(family_parameters, model=model, pencil=pencil_id,
                                         convention=CONVENTIONS[model],
                                         planted_x=[str(v) for v in instance['x']],
                                         planted=[str(v) for v in values])},
        'source': {'url': f'{REPOSITORY}/blob/{revision}/{PATH}', 'revision': revision,
                   'license': 'MIT (Zeebra repository; generated data)'},
        'transformations': [
            dict(kind='generation', description=(
                f'planted linear pencil {pencil_id} (tools/minrank_pencil.py): M(x) = M0 + sum x_i M_i, '
                f'rank M(x*) = {r}')),
            dict(kind='modelling', description=CONVENTIONS[model])],
        'lineage': {
            'support_id': None,
            'formulation_id': f'zb/minrank-pencil/{pencil_id}',
            'family_id': 'zb/minrank-pencil',
            'source_id': f'zeebra/minrank_corpus/{model}',
            'presentation_parent': None,
            'family_parameters': family_parameters,
        },
    }
    value['lineage']['support_id'] = corpus_lineage.support_digest(value)
    value['normalized_input_digest'] = corpus_lineage.input_digest(value)
    corpus_lineage.validate_record(value)
    return value


def ms_text(value):
    """msolve's input: the variables, the characteristic, then the equations."""
    return (','.join(value['variables']) + '\n' + value['field']['characteristic'] + '\n'
            + ',\n'.join(public.generator_texts(value)) + '\n')


def head():
    out = subprocess.run(['git', 'rev-parse', 'HEAD'], capture_output=True, text=True, check=True)
    return out.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description='Planted MinRank modellings (#1789).')
    sub = parser.add_subparsers(dest='command', required=True)
    cat = sub.add_parser('catalog', help='write the rows as one corpus-instance-v1 catalog')
    cat.add_argument('rows', nargs='+', metavar='ROW')
    cat.add_argument('--task', default='T-GB', choices=['T-GB', 'T-PT1'])
    cat.add_argument('--revision', help='the commit to record as the generator (default: HEAD)')
    ms = sub.add_parser('ms', help="write one row's msolve input")
    ms.add_argument('row')
    show = sub.add_parser('planted', help="print one row's planted assignment, variable=value")
    show.add_argument('row')
    args = parser.parse_args()
    try:
        if args.command == 'planted':
            names = _system(args.row)[2]
            print(','.join(f'{v}={x}' for v, x in zip(names, planted(args.row))))
            return 0
        if args.command == 'ms':
            sys.stdout.write(ms_text(record(args.row, '0' * 40)))
            return 0
        revision = args.revision or head()
        records = [record(row, revision, args.task) for row in args.rows]
    except (ValueError, TypeError) as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    json.dump(records, sys.stdout)
    sys.stdout.write('\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
