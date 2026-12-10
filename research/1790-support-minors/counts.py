#!/usr/bin/env python3
"""#1790: the support-minors linearisation of #1789's `sm` rows, counted.

    python3 research/1790-support-minors/counts.py ladder            # the rows the rule picks
    python3 research/1790-support-minors/counts.py count [--rank-below N] > counted.jsonl

Bardet et al. (ASIACRYPT 2020, arXiv:2002.08322v4) §5.2: multiply the support-minors equations by
every monomial of degree b - 1 in the linear variables and solve the result as a linear system in
the monomials x^a c_T. #1789's pencil is affine, M0 + sum x_i M_i, which is the paper's homogeneous
pencil in K' = K + 1 matrices with x0 = 1; the last maximal minor is fixed to 1. So a degree-b
multiplier is a monomial of degree <= b - 1 in x1..xK, and the constant monomial is the right-hand
side.

`ladder` applies the rule of docs/research/1790-support-minors-screen.md §1 to the formulas alone.
`count` builds every row's linearised system at b = 1 and b = 2 from tools/minrank_corpus.py's own
equations and prints, per row and b: rows, columns (monomials other than the constant), nonzeros,
the predicted rank (eq. (22)), whether the planted point satisfies every row, and, below
`--rank-below` columns, the rank mod p by elimination.
"""
import argparse
from itertools import combinations_with_replacement
from math import comb
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import minrank_corpus  # noqa: E402
import minrank_pencil  # noqa: E402

FIELD = 'gf32003'
SEED = 1
RANKS = (2, 3)
MAX_SIDE = minrank_pencil.MAX_SIDE


def predicted_rank(n, r, m, kp, b):
    """Heuristic 2, eq. (22), at K' linear variables."""
    return sum((-1) ** (i + 1) * comb(n, r + i) * comb(m + i - 1, i) * comb(kp + b - i - 1, b - i)
               for i in range(1, b + 1))


def columns(n, r, kp, b):
    """Monomials x^a c_T of degree b in x0..xK, less the constant x0^b c_T0."""
    return comb(n, r) * comb(kp + b - 1, b) - 1


def linearises(n, r, m, k, b):
    """b < r + 2 and eq. (23) at K' = K + 1."""
    return b < r + 2 and columns(n, r, k + 1, b) <= predicted_rank(n, r, m, k + 1, b)


def ladder():
    """(n, r, K, b) per the rule: square, unique solution, largest K at b = 1 and at b = 2."""
    rows = []
    for r in RANKS:
        for n in range(r + 3, MAX_SIDE + 1):
            m = n
            unique = range(1, (m - r) * (n - r))
            for b in (1, 2):
                ks = [k for k in unique if linearises(n, r, m, k, b)
                      and not any(linearises(n, r, m, k, c) for c in range(1, b))]
                if ks:
                    rows.append(dict(n=n, m=m, r=r, k=max(ks), b=b))
    return rows


def name(row):
    return f"minrank-sm-m{row['m']}-n{row['n']}-k{row['k']}-r{row['r']}-s{SEED}@{FIELD}"


def linearised(equations, k, b, p):
    """Rows of the degree-b system: each equation times each monomial of degree <= b - 1 in x."""
    one = 1 << (minrank_corpus.BITS * 0)  # x1's unit; multipliers are packed like the equations
    multipliers = [0]
    for degree in range(1, b):
        for combo in combinations_with_replacement(range(k), degree):
            multipliers.append(sum(one << (minrank_corpus.BITS * i) for i in combo))
    for multiplier in multipliers:
        for equation in equations:
            yield {monomial + multiplier: c for monomial, c in equation.items()}


def rank_mod_p(rows, index, p):
    """Rank over GF(p) of the sparse rows (dicts monomial -> coefficient) by dense elimination."""
    import numpy as np
    a = np.zeros((len(rows), len(index)), dtype=np.int64)
    for i, row in enumerate(rows):
        for monomial, c in row.items():
            if monomial:
                a[i, index[monomial]] = c % p
    rank = 0
    for column in range(a.shape[1]):
        pivots = np.nonzero(a[rank:, column])[0]
        if not len(pivots):
            continue
        pivot = rank + pivots[0]
        a[[rank, pivot]] = a[[pivot, rank]]
        a[rank] = a[rank] * pow(int(a[rank, column]), -1, p) % p
        below = np.nonzero(a[rank + 1:, column])[0] + rank + 1
        if len(below):
            a[below] = (a[below] - np.outer(a[below, column], a[rank])) % p
        rank += 1
        if rank == a.shape[0]:
            break
    return rank


def count(row, rank_below):
    model_row = name(row)
    _, instance, variables, equations, planted = minrank_corpus._system(model_row)
    p, k, n, r, m = instance['p'], row['k'], row['n'], row['r'], row['m']
    out = []
    for b in (1, 2):
        rows = list(linearised(equations, k, b, p))
        monomials = sorted({mono for row_ in rows for mono in row_ if mono})
        index = {mono: i for i, mono in enumerate(monomials)}
        nonzeros = sum(sum(1 for mono in row_ if mono) for row_ in rows)

        def value(monomial):
            v = 1
            for i, e in enumerate(minrank_corpus._exponents(monomial, len(variables))):
                if e:
                    v = v * pow(planted[i], e, p) % p
            return v
        satisfied = all(sum(c * value(mono) for mono, c in row_.items()) % p == 0 for row_ in rows)
        predicted = predicted_rank(n, r, m, k + 1, b)
        record = dict(row=model_row, n=n, m=m, r=r, k=k, ladder_b=row['b'], b=b,
                      rows=len(rows), columns=len(monomials),
                      columns_formula=columns(n, r, k + 1, b), nonzeros=nonzeros,
                      mean_row_weight=nonzeros / len(rows), predicted_rank=predicted,
                      linearises=linearises(n, r, m, k, b), planted_satisfies=satisfied,
                      variables=len(variables), equations=len(equations))
        if len(monomials) <= rank_below:
            record['rank'] = rank_mod_p(rows, index, p)
        out.append(record)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest='command', required=True)
    sub.add_parser('ladder')
    c = sub.add_parser('count')
    c.add_argument('--rank-below', type=int, default=0,
                   help='compute the rank mod p for systems with at most this many columns')
    c.add_argument('--max-variables', type=int, default=10**9)
    args = parser.parse_args()
    for row in ladder():
        if args.command == 'ladder':
            unknowns = row['k'] + comb(row['n'], row['r']) - 1
            print(json.dumps(dict(row, row=name(row), variables=unknowns,
                                  equations=row['m'] * comb(row['n'], row['r'] + 1))))
            continue
        if row['k'] + comb(row['n'], row['r']) - 1 > args.max_variables:
            continue
        for record in count(row, args.rank_below):
            print(json.dumps(record), flush=True)
    return 0


if __name__ == '__main__':
    sys.exit(main())
