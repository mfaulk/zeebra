"""Degree-bounded cofactor spans on GF(31) traces."""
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

from affine import affine_span
from joint import coordinates, joint
from minors import classify, determinants, leads, matrix, order, pivots
from report import pct

HERE = Path(__file__).resolve().parent


def multiples(binary, a, y, lm, degree, *, coordinates=None):
    """Use exact-degree multipliers, including homogenizer powers on affine inputs."""
    d, m, t = a.shape
    assert t in (len(y), len(y) + 1) and degree >= 0
    height = comb(m, d+1) * comb(t+degree-1, degree)
    if not 0 < height <= 32000:
        raise ValueError('outside pivot helper row limit')
    if height * m * comb(t+d+degree-1, d+degree) > 1_400_000_000:
        raise ValueError('outside temporary matrix budget')
    if degree == 0 and coordinates is None:
        return pivots(binary, a, y, lm)
    rows, powers, values = determinants(a)
    subsets = list(combinations(range(m), d+1))
    factors = list(combinations_with_replacement(range(t), degree))
    # On affine inputs pad each multiplier with the homogenizing variable. Distinct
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
        args = [binary, str(height)]
        if coordinates is not None:
            args.append(coordinates)
        ids = subprocess.check_output(args, stdin=stream)
    pivots_at = [int(i) for i in ids.split()]
    if coordinates is not None:
        return terms, pivots_at
    return {terms[i] for i in pivots_at}


def span(binary, data, left, ceiling, *, affine=True):
    """Map shifted leads to the earliest nominal degree witnessing them."""
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('expected GF(31)')
    lm = leads(data['system'])
    a, y = matrix(data, left, affine, homogenize=affine)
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


def shifted(terms, variable):
    """Multiplying by a fixed variable preserves module order and coordinates."""
    result = []
    for i, e in terms:
        power = list(e)
        power[variable] += 1
        result.append((i, tuple(power)))
    return result


def linear_pairs(binary, data, groups):
    """Constant and linear x-Jacobian spans on all kernel-column pairs."""
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('expected GF(31)')
    lm = leads(data['system'])
    a, y = matrix(data, True, True, homogenize=True)
    d, m, _ = a.shape
    assert m % groups == len(y) % groups == 0
    assert max(map(int, data['products'])) == d + 3
    for i in range(m):
        for v in range(len(y)):
            if i % groups != v % groups:
                assert not a[:, i, v].any() and not lm[i][y[v]]

    blocks = []
    with tempfile.TemporaryDirectory() as tmp:
        for j, piece in enumerate(combinations(range(groups), 2)):
            indices = [i for i in range(m) if i % groups in piece]
            if len(indices) <= d:
                continue
            active = [v for v in range(len(y)) if v % groups in piece]
            sub = a[:, indices, :][:, :, active + [len(y)]]
            variables = [y[v] for v in active]
            subset = [lm[i] for i in indices]
            for degree in (0, 1):
                path = Path(tmp) / f'block{j}-{degree}'
                terms, ids = multiples(binary, sub, variables, subset, degree, coordinates=path)
                vectors = coordinates(path, len(terms), ids)
                local = [(indices[i], e) for i, e in terms]
                if degree:
                    blocks.append((local, ids, vectors))
                    continue
                # Each outside variable shifts all terms equally, preserving
                # module order. Reuse the same coordinates for each copy.
                for v in sorted(set(range(data['n'])) - set(variables)):
                    blocks.append((shifted(local, v), ids, vectors))
        return joint(binary, blocks)


def previous(binary, name, data):
    """Yield each settled zero with its earlier full-degree or affine hit flag."""
    labels = classify(binary, name, data)
    _, _, n, _, r, *_ = name.split('-')
    groups = int(n[1:]) - int(r[1:])
    _, drops, _, _ = affine_span(binary, data, groups, field=data.get('field', 'gf31'))
    k, width = data['k'], data['n'] - data['k']
    for (i, cost, e), label in zip(data['zeros'], labels, strict=True):
        below = sum(e[k:]) < k + 2 and sum(e[:k]) < width + 2
        old = label == 'hit' or (below and any(
            all(a <= b for a, b in zip(q, e)) for q in drops[i]))
        yield i, cost, e, old


def pair_counts(binary, name, data, groups):
    rank_sum, terms, extra = linear_pairs(binary, data, groups)
    terms.update(extra)
    counts = combined_counts(previous(binary, name, data), lambda i, e: (i, tuple(e)) in terms)
    return rank_sum, len(terms), len(extra), counts


def combined_counts(rows, matches):
    """Count each settled zero once, giving precedence to earlier witnesses."""
    counts = defaultdict(Counter)
    for i, cost, e, old in rows:
        row = counts[sum(e)]
        row['zeros'] += 1
        if old:
            row['previous'] += 1
        elif matches(i, e):
            row['added'] += 1
            row['extra_cost'] += cost
        else:
            continue
        row['cost'] += cost
    return counts


def census(binary, name, data):
    ceiling = max(map(int, data['products']))
    first, ranks = span(binary, data, True, ceiling)
    second, other = span(binary, data, False, ceiling)
    if first.keys() & second.keys():
        raise ValueError('shared leads require joint elimination')
    first.update(second)
    assert all(sum(e) <= bound for (_, e), bound in first.items())
    counts = defaultdict(Counter)
    for i, cost, e, old in previous(binary, name, data):
        d = sum(e)
        row = counts[d]
        bound = first.get((i, tuple(e)))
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


def combined_table(data, counts):
    print('| Degree | Zeros | Previous hits | New hits | New products | Combined hits | '
          'Combined products | All products | Combined share |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
    totals = sorted((int(k), v) for k, v in data['products'].items())
    counts['Total'] = sum(counts.values(), Counter())
    for d, products in [*totals, ('Total', sum(data['products'].values()))]:
        row = counts[d]
        hits = row['previous'] + row['added']
        print(f"| {d} | {row['zeros']} | {row['previous']} | {row['added']} | "
              f"{row['extra_cost']} | {hits} | {row['cost']} | {products} | "
              f"{pct(row['cost'], products)} |")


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
    name = 'ks-m7-n7-k4-r4-s1'
    data = load(name)
    rank_sum, rank, extra, counts = pair_counts(binary, name, data, 3)
    print(f'## {name} with linear multiples on kernel-column pairs\n')
    print(f'The three ranks sum to {rank_sum}. Joint elimination adds {extra} pivots '
          f'to the union of {rank - extra}, giving rank {rank}. '
          'Previous hits include all full-degree matches and earlier affine witnesses.\n')
    combined_table(data, counts)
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
