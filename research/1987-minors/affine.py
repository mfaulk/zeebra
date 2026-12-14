"""Additional GF(31) KS witnesses below both full-degree thresholds."""
from collections import defaultdict
import gzip
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sys

from collect import EXTENSIONS, fixtures
from minors import leads, matrix, pivots
from report import pct

HERE = Path(__file__).resolve().parent


def restrictions(m, groups, r, d):
    """Use every largest fitting set of whole kernel columns."""
    for count in range(groups, 0, -1):
        equations = count * (m // groups)
        if equations <= d:
            break
        if comb(equations, d+1) > 10000:
            continue
        # Include the homogenizing variable and intermediate minor arrays.
        if any(comb(equations, j) * comb(count*r+j, j) > 40_000_000
               for j in range(1, d+1)):
            continue
        return list(combinations(range(groups), count))
    raise ValueError('no kernel-column restriction fits')


def dropped_leads(binary, data, groups):
    if data.get('field', 'gf31') != 'gf31':
        raise ValueError('affine elimination requires GF(31)')
    lm = leads(data['system'])
    a, y = matrix(data, True, True, homogenize=True)
    d, m, _ = a.shape
    assert m % groups == len(y) % groups == 0
    assert all(sum(e[:data['k']]) == sum(e[data['k']:]) == 1 for e in lm)
    for i in range(m):
        for v in range(len(y)):
            if i % groups != v % groups:
                assert not a[:, i, v].any()

    pieces = restrictions(m, groups, len(y) // groups, d)
    drops = defaultdict(set)
    for piece in pieces:
        indices = [i for i in range(m) if i % groups in piece]
        active = [v for v in range(len(y)) if v % groups in piece]
        # Preserve the global variable order and the generator tie-break.
        sub = a[:, indices, :][:, :, active + [len(y)]]
        terms = pivots(binary, sub, [y[v] for v in active], [lm[i] for i in indices])
        for i, e in terms:
            if sum(e) < d + 2:
                drops[indices[i]].add(e)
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
    for name in sorted(fixtures()):
        if not name.startswith('ks-') or name in EXTENSIONS:
            continue
        with gzip.open(HERE / 'traces' / f'{name}.json.gz') as stream:
            data = json.load(stream)
        _, _, n, _, r, _ = name.split('-')
        groups = int(n[1:]) - int(r[1:])
        pieces, drops = dropped_leads(binary, data, groups)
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
    print('\n## By shifted degree\n')
    print('| Fixture | Degree | Added zeros | Added products | All products | Added share |')
    print('|---|---:|---:|---:|---:|---:|')
    print(*details, sep='\n')


if __name__ == '__main__':
    report(sys.argv[1])
