"""Additional KS witnesses below both full-degree thresholds."""
from collections import defaultdict
import gzip
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys

from collect import EXTENSIONS, fixtures
from extension import products as binary_products
from minors import leads, matrix, pivots
from report import pct

HERE = Path(__file__).resolve().parent


def restrictions(m, groups, r, d, *, extension=False):
    """Use every largest fitting set of whole kernel columns."""
    for count in range(groups, 0, -1):
        equations = count * (m // groups)
        if equations <= d:
            break
        rows = comb(equations, d+1)
        if rows > (1024 if extension else 32000):  # packed_pivots or pivot.rs
            continue
        # GF(31) streams one byte per entry through a temporary file.
        columns = equations * comb(count*r+d, d)
        if not extension and rows * columns > 1_400_000_000:
            continue
        # Include the homogenizing variable and intermediate minor arrays.
        if any(comb(equations, j) * comb(count*r+j, j) > 40_000_000
               for j in range(1, d+1)):
            continue
        return list(combinations(range(groups), count))
    raise ValueError('no kernel-column restriction fits')


def union_bounds(pieces, evaluate):
    """Bound the rank above the distinct pivots by unverified overlaps."""
    gap = 0
    earlier = []
    union = set()
    rank_sum = 0
    for piece in pieces:
        current = evaluate(piece)
        rank_sum += len(current)
        shared = current & union
        for previous in earlier:
            if not shared:
                break
            common = tuple(i for i in piece if i in previous)
            if common:
                shared.difference_update(evaluate(common))
        # Each accounted pivot gives an independent vector in the
        # intersection. More dimensions would require more shared pivots.
        gap += len(shared)
        union.update(current)
        earlier.append(piece)
    return rank_sum, union, gap


def certified_union(pieces, evaluate):
    """Certify the pivot union using cofactor rows common to earlier pieces."""
    rank_sum, union, gap = union_bounds(pieces, evaluate)
    if gap:
        raise ValueError('unexplained shared leads require joint elimination')
    return rank_sum, union


def affine_span(binary, data, groups, *, field='gf31'):
    if data.get('field', 'gf31') != field:
        raise ValueError('fixture and trace field disagree')
    table = None if field == 'gf31' else binary_products(field)
    lm = leads(data['system'], table=table)
    a, y = matrix(data, True, True, homogenize=True)
    d, m, _ = a.shape
    assert m % groups == len(y) % groups == 0
    assert all(sum(e[:data['k']]) == sum(e[data['k']:]) == 1 for e in lm)
    for i in range(m):
        for v in range(len(y)):
            if i % groups != v % groups:
                assert not a[:, i, v].any()

    pieces = restrictions(m, groups, len(y) // groups, d, extension=table is not None)

    def evaluate(piece):
        indices = [i for i in range(m) if i % groups in piece]
        if len(indices) <= d:
            return set()
        active = [v for v in range(len(y)) if v % groups in piece]
        # Preserve the global variable order and the generator tie-break.
        sub = a[:, indices, :][:, :, active + [len(y)]]
        terms = pivots(binary, sub, [y[v] for v in active], [lm[i] for i in indices], table=table)
        return {(indices[i], e) for i, e in terms}

    rank_sum, union = certified_union(pieces, evaluate)
    drops = defaultdict(set)
    for i, e in union:
        if sum(e) < d + 2:
            drops[i].add(e)
    return pieces, drops, rank_sum, len(union)


def dropped_leads(binary, data, groups):
    pieces, drops, _, _ = affine_span(binary, data, groups)
    return pieces, drops


def additional(data, drops):
    """Rows certified by divisibility that could not pass either earlier gate."""
    k, width = data['k'], data['n'] - data['k']
    for i, cost, e in data['zeros']:
        if sum(e[k:]) >= k + 2 or sum(e[:k]) >= width + 2:
            continue
        if any(all(a <= b for a, b in zip(lead, e)) for lead in drops.get(i, ())):
            yield sum(e), cost


def report(binary):
    print('# Additional affine witnesses on KS inputs (#1987)\n')
    print('See the [method and limits](../../docs/research/jacobian-minor-census.md). '
          'All shares use all products in the indicated fixture or degree.\n')
    print('| Fixture | Groups per set | Sets | Distinct dropped leads | Added zeros | '
          'Added products | All products | Added share |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|')
    details = []
    ranks = []
    for name in sorted(fixtures()):
        if not name.startswith('ks-'):
            continue
        with gzip.open(HERE / 'traces' / f'{name}.json.gz') as stream:
            data = json.load(stream)
        _, _, n, _, r, *_ = name.split('-')
        groups = int(n[1:]) - int(r[1:])
        pieces, drops, rank_sum, rank = affine_span(
            binary, data, groups, field=EXTENSIONS.get(name, 'gf31'))
        if len(pieces) > 1:
            ranks.append(f'| {name} | {len(pieces)} | {rank_sum} | {rank} | {rank_sum - rank} |')
        matches = list(additional(data, drops))
        total = sum(data['products'].values())
        work = sum(cost for _, cost in matches)
        print(f'| {name} | {len(pieces[0])} / {groups} | {len(pieces)} | '
              f'{sum(map(len, drops.values()))} | {len(matches)} | {work} | '
              f'{total} | {pct(work, total)} |', flush=True)
        for degree, products in sorted((int(k), v) for k, v in data['products'].items()):
            costs = [cost for d, cost in matches if d == degree]
            details.append(f'| {name} | {degree} | {len(costs)} | {sum(costs)} | '
                           f'{products} | {pct(sum(costs), products)} |')
    print('\n## Joint spans for fixtures with multiple sets\n')
    print('| Fixture | Sets | Sum of ranks | Joint rank | Redundant pivots |')
    print('|---|---:|---:|---:|---:|')
    print(*ranks, sep='\n')
    print('\n## By shifted degree\n')
    print('| Fixture | Degree | Added zeros | Added products | All products | Added share |')
    print('|---|---:|---:|---:|---:|---:|')
    print(*details, sep='\n')


if __name__ == '__main__':
    report(sys.argv[1])
