"""Degree-bounded affine cofactor spans on the small GF(31) KS traces."""
from collections import Counter, defaultdict
import gzip
from itertools import combinations, combinations_with_replacement
import json
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np

from affine import dropped_leads
from minors import classify, determinants, leads, matrix, order, pivots
from report import pct

HERE = Path(__file__).resolve().parent


def multiples(binary, a, y, lm, degree):
    """Pivots after multiplying by all opposite-block monomials up to degree."""
    d, m, t = a.shape
    assert t == len(y) + 1 and degree >= 0
    height = comb(m, d+1) * comb(t+degree-1, degree)
    if not 0 < height <= 10000:
        raise ValueError('outside pivot helper row limit')
    if degree == 0:
        return pivots(binary, a, y, lm)
    rows, powers, values = determinants(a)
    subsets = list(combinations(range(m), d+1))
    factors = list(combinations_with_replacement(range(t), degree))
    # Pad each multiplier with the homogenizing variable. Distinct
    # factorizations of a power contribute to the same module column.
    products = defaultdict(list)
    for j, factor in enumerate(factors):
        for p, col in powers.items():
            products[tuple(sorted(factor + p))].append((j, col))
    columns = {}
    for power, entries in products.items():
        for i, lead in enumerate(lm):
            e = list(lead)
            for v in power:
                if v < len(y):
                    e[y[v]] += 1
            columns[i, tuple(e)] = entries
    terms = sorted(columns, key=lambda q: (order(q[1]), q[0]), reverse=True)
    with tempfile.TemporaryFile() as stream:
        column = np.zeros((len(factors), len(subsets)), dtype=np.uint8)
        lookup = np.zeros((m, len(subsets)), dtype=int)
        signs = np.zeros_like(lookup)
        for r, s in enumerate(subsets):
            for j, i in enumerate(s):
                lookup[i, r] = rows[s[:j] + s[j+1:]]
                signs[i, r] = (-1)**j
        for term in terms:
            i, _ = term
            dst, src = map(np.array, zip(*columns[term]))
            column.fill(0)
            column[dst] = values[lookup[i], src[:, None]] * signs[i] % 31
            stream.write(column.tobytes())
        stream.seek(0)
        ids = subprocess.check_output([binary, str(height)], stdin=stream)
    return {terms[int(i)] for i in ids.split()}


def span(binary, data, left, ceiling):
    """Map shifted leads to the earliest nominal degree witnessing them."""
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('expected GF(31)')
    lm = leads(data['system'])
    a, y = matrix(data, left, True, homogenize=True)
    d = len(a)
    x = sorted(set(range(data['n'])) - set(y))
    found = {}
    ranks = []
    budget = ceiling - (d + 2)
    for degree in range(budget + 1):
        terms = multiples(binary, a, y, lm, degree)
        ranks.append(len(terms))
        # Distinct x monomials have disjoint module support.
        for extra in range(budget - degree + 1):
            bound = d + 2 + degree + extra
            for factor in combinations_with_replacement(x, extra):
                for i, power in terms:
                    e = list(power)
                    for v in factor:
                        e[v] += 1
                    found.setdefault((i, tuple(e)), bound)
    return found, ranks


def census(binary, name, data):
    ceiling = max(map(int, data['products']))
    first, ranks = span(binary, data, True, ceiling)
    second, other = span(binary, data, False, ceiling)
    if first.keys() & second.keys():
        raise ValueError('shared leads require joint elimination')
    first.update(second)
    assert all(sum(e) <= bound for (_, e), bound in first.items())
    labels = classify(binary, name, data)
    _, _, n, _, r, _ = name.split('-')
    groups = int(n[1:]) - int(r[1:])
    _, drops = dropped_leads(binary, data, groups)
    counts = defaultdict(Counter)
    k, width = data['k'], data['n'] - data['k']
    for (i, cost, e), label in zip(data['zeros'], labels, strict=True):
        d = sum(e)
        row = counts[d]
        bound = first.get((i, tuple(e)))
        below = sum(e[k:]) < k + 2 and sum(e[:k]) < width + 2
        old = label == 'hit' or (below and any(
            all(a <= b for a, b in zip(q, e)) for q in drops[i]))
        row['zeros'] += 1
        if old and bound is None:
            raise ValueError('previous witness outside the bounded span')
        if bound is not None:
            row['hits'] += 1
            row['cost'] += cost
            row['on_time'] += int(bound <= d)
            if not old:
                row['added'] += 1
                row['extra_cost'] += cost
                row['lag', bound - d] += 1
    return ranks, other, counts


def load(name):
    with gzip.open(HERE / 'traces' / f'{name}.json.gz') as stream:
        return json.load(stream)


def line(degree, row, products):
    return (f"| {degree} | {row['zeros']} | {row['on_time']} | {row['hits']} | "
            f"{row['added']} | {row['lag', 1]} | {row['lag', 2]} | "
            f"{row['extra_cost']} | {row['cost']} | {products} | {pct(row['cost'], products)} |")


def report(binary):
    print('# Affine cofactor multiples through the working degree (#1987)\n')
    print('See the [degree bounds](../../docs/research/jacobian-minor-census.md). '
          'The last column uses all coefficient products. The +1 and +2 columns '
          'count new hits first witnessed one or two degrees later.\n')
    for name in ('ks-m4-n4-k4-r2-s1', 'ks-m5-n5-k4-r3-s1'):
        data = load(name)
        ranks, other, counts = census(binary, name, data)
        print(f'## {name}\n')
        print(f'Ranks by multiplier degree starting at zero are {ranks} for the x '
              f'Jacobian and {other} for the y Jacobian, before multiplying by '
              'monomials in the differentiated block.\n')
        print('| Degree | Zeros | Hits by this degree | Hits by final degree | New hits | '
              '+1 | +2 | New products | Hit products | All products | Hit share |')
        print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
        for d, products in sorted((int(k), v) for k, v in data['products'].items()):
            print(line(d, counts[d], products))
        print(line('Total', sum(counts.values(), Counter()), sum(data['products'].values())))
        print()
    print('## Larger inputs reaching the y Jacobian threshold\n')
    print('| Fixture | Working degree | Cofactor rows | Pivots | Lower-degree pivots |')
    print('|---|---:|---:|---:|---:|')
    for name in ('ks-m7-n7-k4-r5-s1', 'ks-m8-n8-k4-r6-s1'):
        data = load(name)
        ceiling = max(map(int, data['products']))
        terms, ranks = span(binary, data, False, ceiling)
        assert len(ranks) == 1
        rows = comb(len(data['system']), ceiling - 1)
        lower = sum(sum(e) < ceiling for _, e in terms)
        print(f'| {name} | {ceiling} | {rows} | {len(terms)} | {lower} |')


if __name__ == '__main__':
    report(sys.argv[1])
