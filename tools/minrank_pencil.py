#!/usr/bin/env python3
"""#1789: planted linear-pencil MinRank instances, and the verifier of a point.

    tools/minrank_pencil.py describe --pencil m6-n6-k9-r3-s1@gf31
    tools/minrank_pencil.py verify --pencil m6-n6-k9-r3-s1@gf31 --point 4,17,0,...

A pencil is K + 1 matrices M0, ..., MK of size m x n over GF(p); the statement is: find x in
GF(p)^K with rank(M0 + x1 M1 + ... + xK MK) <= r. M0 is affine, so no coordinate is fixed to 1.

**Planting.** From the pencil's name alone: x* and M1, ..., MK uniformly at random; E = A B with
A (m x r) of rank r and B (r x n) whose last r columns are invertible, redrawn until both hold;
then M0 = E - sum x*_i M_i, so M(x*) = E has rank exactly r. The randomness is SHA-256 in counter
mode over the name, with rejection sampling, so a name gives the same pencil on any machine and
any Python. Nothing here writes equations: `tools/minrank_corpus.py` builds the three modellings
from `pencil`, and this file's `accepts` checks a point by Gaussian elimination on M(x), so a point
an engine returns is checked by code that shares nothing with the equations but the matrices.

**Admitted sizes.** m and n stay below 15, the smallest matrix side of the MinRank-based NIST
additional signatures (MiRitH (15, 15, 78, 6) and (16, 16, 142, 4), MIRA (16, 16, 120, 5), all over
GF(16)); none of their fields is one of `FIELDS`, so no rung is a scheme's parameter set.

`verify` exits 0 when the point satisfies the statement, 1 when it does not, 2 when it could not
be read.
"""
import argparse
import hashlib
import re
import sys

FIELDS = {'gf31': 31, 'gf32003': 32003, 'm31': 2**31 - 1}
# Below every MinRank signature's matrix side (module docstring).
MAX_SIDE = 14
PENCIL = re.compile(r'm(?P<m>[0-9]+)-n(?P<n>[0-9]+)-k(?P<k>[0-9]+)-r(?P<r>[0-9]+)-s(?P<seed>[0-9]+)')
DOMAIN = b'zeebra-minrank-pencil-v1'


def parse(name):
    """`m<m>-n<n>-k<K>-r<r>-s<seed>@<field>` as a dict, or a ValueError naming what is wrong."""
    body, _, field = name.partition('@')
    match = PENCIL.fullmatch(body)
    if not match or field not in FIELDS:
        raise ValueError(f'{name}: not a pencil m<m>-n<n>-k<K>-r<r>-s<seed>@<{"|".join(FIELDS)}>')
    shape = {k: int(v) for k, v in match.groupdict().items()}
    m, n, k, r = shape['m'], shape['n'], shape['k'], shape['r']
    if not (1 <= r < min(m, n) and k >= 1):
        raise ValueError(f'{name}: need 1 <= r < min(m, n) and K >= 1')
    if max(m, n) > MAX_SIDE:
        raise ValueError(f'{name}: m and n must stay below 15, the smallest MinRank signature side')
    return dict(shape, field=field, p=FIELDS[field])


class Stream:
    """Residues below p from SHA-256(DOMAIN | name | counter), by rejection on 64-bit words."""

    def __init__(self, name, p):
        self.prefix, self.p, self.counter, self.words = DOMAIN + b'|' + name.encode() + b'|', p, 0, []
        self.bound = (1 << 64) - (1 << 64) % p

    def residue(self):
        while True:
            if not self.words:
                block = hashlib.sha256(self.prefix + self.counter.to_bytes(8, 'big')).digest()
                self.counter += 1
                self.words = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 32, 8)]
            word = self.words.pop(0)
            if word < self.bound:
                return word % self.p

    def matrix(self, rows, columns):
        return [[self.residue() for _ in range(columns)] for _ in range(rows)]


def rank(matrix, p):
    """Rank over GF(p) by row reduction."""
    rows = [list(row) for row in matrix]
    rank_, columns = 0, len(rows[0]) if rows else 0
    for column in range(columns):
        pivot = next((i for i in range(rank_, len(rows)) if rows[i][column] % p), None)
        if pivot is None:
            continue
        rows[rank_], rows[pivot] = rows[pivot], rows[rank_]
        inverse = pow(rows[rank_][column], -1, p)
        rows[rank_] = [v * inverse % p for v in rows[rank_]]
        for i in range(len(rows)):
            if i != rank_ and rows[i][column] % p:
                factor = rows[i][column]
                rows[i] = [(a - factor * b) % p for a, b in zip(rows[i], rows[rank_])]
        rank_ += 1
    return rank_


def pencil(name):
    """The planted instance: shape, `matrices` [M0, ..., MK], the planted `x`, and the factors
    `a` (m x r) and `b` (r x n) of M(x*) = a b."""
    shape = parse(name)
    m, n, k, r, p = shape['m'], shape['n'], shape['k'], shape['r'], shape['p']
    stream = Stream(name, p)
    x = [stream.residue() for _ in range(k)]
    terms = [stream.matrix(m, n) for _ in range(k)]
    while True:
        a = stream.matrix(m, r)
        if rank(a, p) == r:
            break
    while True:
        b = stream.matrix(r, n)
        if rank([row[n - r:] for row in b], p) == r:
            break
    target = [[sum(a[i][l] * b[l][j] for l in range(r)) % p for j in range(n)] for i in range(m)]
    constant = [[(target[i][j] - sum(x[t] * terms[t][i][j] for t in range(k))) % p for j in range(n)]
                for i in range(m)]
    return dict(shape, name=name, matrices=[constant] + terms, x=x, a=a, b=b)


def evaluate(instance, x):
    """M(x) = M0 + sum x_i M_i."""
    p, (constant, *terms) = instance['p'], instance['matrices']
    return [[(constant[i][j] + sum(v * t[i][j] for v, t in zip(x, terms))) % p
             for j in range(instance['n'])] for i in range(instance['m'])]


def accepts(instance, x):
    """Whether x solves the statement: rank M(x) <= r."""
    if len(x) != instance['k'] or any(type(v) is not int or not 0 <= v < instance['p'] for v in x):
        raise ValueError(f'{instance["name"]}: a point is {instance["k"]} residues below {instance["p"]}')
    return rank(evaluate(instance, x), instance['p']) <= instance['r']


def mutations_rejected(instance, x):
    """Whether every one-coordinate move x_i -> x_i + 1 of an accepted point is rejected."""
    p = instance['p']
    return all(not accepts(instance, x[:i] + [(x[i] + 1) % p] + x[i + 1:]) for i in range(len(x)))


def main():
    parser = argparse.ArgumentParser(description='Planted MinRank pencils (#1789).')
    sub = parser.add_subparsers(dest='command', required=True)
    verify = sub.add_parser('verify', help='check one point against the statement')
    verify.add_argument('--pencil', required=True)
    verify.add_argument('--point', required=True, help='x1..xK, decimal, comma-separated')
    describe = sub.add_parser('describe', help="print a pencil's shape and planted point")
    describe.add_argument('--pencil', required=True)
    args = parser.parse_args()
    try:
        instance = pencil(args.pencil)
        if args.command == 'describe':
            print({k: instance[k] for k in ('name', 'field', 'p', 'm', 'n', 'k', 'r', 'seed', 'x')})
            return 0
        ok = accepts(instance, [int(v) for v in args.point.split(',')])
    except ValueError as error:
        print(f'error: {error}', file=sys.stderr)
        return 2
    print('accepted' if ok else 'rejected')
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main())
