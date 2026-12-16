"""Constant affine cofactor spans over all kernel columns of a KS input."""
from collections import defaultdict
from contextlib import contextmanager
from itertools import product
from math import comb, prod
from pathlib import Path
import sys
import tempfile

import numpy as np

from extension import products
from joint import coordinates, joint
from ks_blocks import block, decrease, minor_table, MAX_CONSTANT_ROWS
from minors import leads, matrix, order
from multiples import combined_counts, combined_table, load, previous
from upper import POINTS, screen


def all_columns(binary, data, groups, *, active=None):
    """Split equation subsets by histogram, then combine after dehomogenization."""
    with histograms(binary, data, groups, active=active) as (blocks, table):
        return joint(binary, blocks, products=table)


@contextmanager
def histograms(binary, data, groups, *, active=None):
    """Keep the coordinate files alive while their local bases are combined."""
    field = data.get('field', 'gf31')
    table = None if field == 'gf31' else products(field)
    lm = leads(data['system'], table=table)
    a, y = matrix(data, True, True, homogenize=True)
    d, m, _ = a.shape
    assert m % groups == len(y) % groups == 0
    # Each equation uses variables in one kernel column and a constant.
    # Assign its constant a variable in that same group for minor_table.
    augmented = np.zeros((d, m, len(y) + groups), dtype=a.dtype)
    augmented[:, :, :len(y)] = a[:, :, :-1]
    for i in range(m):
        for v in range(len(y)):
            if i % groups != v % groups and a[:, i, v].any():
                raise ValueError('equation spans kernel columns')
        augmented[:, i, len(y) + i % groups] = a[:, i, -1]

    # Keep global variable and equation indices. Setting an inactive
    # group's count to zero excludes its equations from every subset.
    if active is None:
        active = range(groups)
    bins = [range(m // groups + 1) if g in active else (0,) for g in range(groups)]
    minors = minor_table(augmented, table)
    blocks = []
    with tempfile.TemporaryDirectory() as tmp:
        for h in product(*bins):
            if sum(h) != d + 1:
                continue
            height = prod(comb(m // groups, n) for n in h)
            width = (m // groups) * sum(
                prod(comb(len(y)//groups + n, n) for n in decrease(h, g))
                for g in range(groups) if h[g])
            if height > MAX_CONSTANT_ROWS or height * width > 1_400_000_000:
                raise ValueError('outside complete block budget')
            path = Path(tmp) / str(len(blocks))
            terms, ids = block(binary, augmented, lm, y, h, minors, None, order,
                               coordinate_path=path, products=table)
            assert len(terms) == width
            blocks.append((terms, ids, coordinates(path, width, ids)))
        minors.cache_clear()
        yield blocks, table


def coverage(binary, name, data, terms, *, check_direct=False):
    """Count new witnesses below both full-degree thresholds."""
    k = data['k']
    drops = defaultdict(list)
    for i, e in terms:
        if sum(e) < k + 3:
            drops[i].append(e)

    def matches(i, e):
        return (sum(e[k:]) < k + 2 and sum(e[:k]) < data['n'] - k + 2
                and any(all(a <= b for a, b in zip(q, e)) for q in drops[i]))

    def rows():
        for i, cost, e, old in previous(binary, name, data):
            if check_direct and (old or matches(i, e)) != ((i, tuple(e)) in terms):
                raise ValueError('direct and divisibility witnesses disagree')
            yield i, cost, e, old

    return sum(map(len, drops.values())), combined_counts(rows(), matches)


def certify_linear_bound(binary, name, data, terms):
    """Compare constant witnesses with the upper bound including linear multiples."""
    rows = screen(binary, data, 3, affine=True, point=POINTS[name])
    for (i, _, e), (direct, divisible, _) in zip(data['zeros'], rows, strict=True):
        if not (direct == divisible == ((i, tuple(e)) in terms)):
            raise ValueError('linear bound differs from the constant pivot set')


def report(binary):
    print('# All three kernel columns in the constant affine span (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'Previous hits include the full-degree screen and the earlier affine pairs.')
    names = [f'ks-m6-n6-k5-r3-s{seed}' for seed in (1, 2, 3)] + ['ks-m7-n7-k4-r4-s1']
    names.extend(['ks-m6-n6-k5-r3-s1-gf16', 'ks-m6-n6-k5-r3-s1-gf256'])
    for name in names:
        data = load(name)
        total, union, extra = all_columns(binary, data, 3)
        if name == 'ks-m7-n7-k4-r4-s1':
            certify_linear_bound(binary, name, data, union | extra)
        dropped, counts = coverage(binary, name, data, union | extra, check_direct=True)
        print(f'\n## {name}\n')
        print(f'The local ranks sum to {total}. The union has {len(union)} pivots and '
              f'joint elimination adds {len(extra)}, giving rank {len(union | extra)}. '
              f'{dropped} pivots have shifted degree below {data["k"] + 3}.\n')

        combined_table(data, counts)


if __name__ == '__main__':
    report(sys.argv[1])
