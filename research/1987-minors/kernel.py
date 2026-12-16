"""Check restricted coefficient maps for the dense affine GF(31) traces."""
from itertools import combinations_with_replacement
from math import comb
import subprocess
import sys
import tempfile

import numpy as np

from minors import classify, leads, matrix
from multiples import load
from report import pct


def rank(binary, a):
    """Rank of h -> A h on homogeneous vectors h of degree d-1."""
    d, m, t = a.shape
    height = m * comb(t+d-2, d-1)
    width = d * comb(t+d-1, d)
    if height != width or height > 32000 or height * width > 1_400_000_000:
        raise ValueError('expected a square map within the pivot budget')
    columns = {p: i for i, p in enumerate(combinations_with_replacement(range(t), d))}
    with tempfile.TemporaryFile() as stream:
        block = np.zeros((m, len(columns), d), dtype=np.uint8)
        for p in combinations_with_replacement(range(t), d-1):
            block.fill(0)
            for v in range(t):
                block[:, columns[tuple(sorted((*p, v)))], :] = a[:, :, v].T
            stream.write(block.tobytes())
        stream.seek(0)
        ids = subprocess.check_output([binary, str(width)], stdin=stream)
    return height, len(ids.split())


def restrictions(binary, a):
    """Try setting the homogenizer, then the first ordinary variable, to zero."""
    ranks = []
    for restricted in (a[:, :, :-1], a[:, :, 1:]):
        size, found = rank(binary, restricted)
        ranks.append(found)
        if found == size:
            return ranks
    raise ValueError('both restricted maps are singular')


def certify(binary, name, data):
    """Prove every recorded candidate has a witness within the working bound."""
    k, n = data['k'], data['n']
    ceiling = max(map(int, data['products']))
    if data.get('field', 'gf31') != 'gf31' or not name.endswith('-a'):
        raise ValueError('expected an affine GF(31) trace')
    if ceiling >= n + 4:
        raise ValueError('the two leading bidegree regions may overlap')
    if any(sum(e[:k]) != 1 or sum(e[k:]) != 1 for e in leads(data['system'])):
        raise ValueError('expected bilinear leads')
    maps = []
    for left in (True, False):
        a, _ = matrix(data, left, True, homogenize=True)
        maps.append(restrictions(binary, a))

    labels = classify(binary, name, data)
    hits = products = 0
    for (_, cost, e), label in zip(data['zeros'], labels, strict=True):
        candidate = sum(e[k:]) >= k + 2 or sum(e[:k]) >= n - k + 2
        if sum(e) > ceiling or label != ('hit' if candidate else 'miss'):
            raise ValueError('full-degree witnesses do not certify this trace')
        if candidate:
            hits += 1
            products += cost
    return maps, hits, products


def report(binary):
    print('# Dense affine signatures through the working degree (#1987)\n')
    print('Ranks are shown in trial order, ending at full rank. See the '
          '[argument](../../docs/research/jacobian-minor-census.md) and '
          '[counts by degree](tables.md).\n')
    print('| Input | Bound | x map ranks | y map ranks | Hits | Zeros | Hit products | Share |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|')
    for name in ('5x5-a', '6x6-a', '7x7-a', '4x12-a'):
        data = load(name)
        (x, y), hits, products = certify(binary, name, data)
        x, y = (', '.join(map(str, ranks)) for ranks in (x, y))
        bound = max(map(int, data['products']))
        print(f"| {name} | {bound} | {x} | {y} | {hits} | {len(data['zeros'])} | "
              f"{products} | {pct(products, sum(data['products'].values()))} |")


if __name__ == '__main__':
    report(sys.argv[1])
