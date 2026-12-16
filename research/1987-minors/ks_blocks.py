"""Split the augmented KS cofactor map by kernel column multidegree."""
from collections import defaultdict
from functools import lru_cache
from heapq import nlargest
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
import subprocess
import tempfile

import numpy as np

MAX_CONSTANT_ROWS = 10000
MAX_LINEAR_ROWS = 32000  # pivot.rs input limit
SAMPLE_ROWS = 8000
MAX_SAMPLE_COLUMNS = 12000
MAX_RETRY_COLUMNS = 26000


def decrease(h, group):
    return tuple(v - (j == group) for j, v in enumerate(h))


def choices(h, width, repeat=False):
    """Group-major tuples of indices, with the group in the low digit."""
    select = combinations_with_replacement if repeat else combinations
    groups = len(h)
    blocks = (select(range(j, width, groups), v) for j, v in enumerate(h))
    return [sum(parts, ()) for parts in product(*blocks)]


def minor_table(a, products=None):
    """Cache minors by row histogram. Each power has that same histogram."""
    _, m, t = a.shape

    @lru_cache(None)
    def minors(h):
        n = sum(h)
        if not n:
            return {(): 0}, {(): 0}, np.ones((1, 1), dtype=np.int32)
        rows = choices(h, m)
        powers = {p: i for i, p in enumerate(choices(h, t, True))}
        values = np.zeros((len(rows), len(powers)), dtype=np.int32)
        for j, i in enumerate(rows[0]):
            group = i % len(h)
            sub, prev, table = minors(decrease(h, group))
            idx = [sub[s[:j] + s[j+1:]] for s in rows]
            coeff = a[n-1, [s[j] for s in rows]]
            if products is None:
                coeff = (-1)**(j+n-1) * coeff
            for v in range(group, t, len(h)):
                cols = [powers[insert(p, v, len(h))] for p in prev]
                if products is None:
                    values[:, cols] += table[idx] * coeff[:, v, None]
                else:
                    values[:, cols] ^= products[table[idx], coeff[:, v, None]]
        return {s: i for i, s in enumerate(rows)}, powers, values % 31 if products is None else values

    return minors


def insert(p, v, groups):
    return tuple(sorted((*p, v), key=lambda x: (x % groups, x)))


def families(h, d, t):
    """Yield histogram and optional multiplier for each cofactor family."""
    if sum(h) == d + 1:
        yield h, None
    elif sum(h) == d + 2:
        for v in range(t):
            if h[v % len(h)]:
                yield decrease(h, v % len(h)), v
    else:
        raise ValueError('expected constant or linear multipliers')


def block(binary, a, lm, y, h, minors, targets, order, *, retry=False, coordinate_path=None,
          products=None):
    d, m, t = a.shape
    g = len(h)
    rows = list(families(h, d, t))
    size = sum(prod(comb(m // g, n) for n in hist) for hist, _ in rows)
    if not size:
        return set(), True

    # The linear families share smaller determinant tables. Process the
    # whole block when possible so non-pivots also give exact answers.
    limit = MAX_LINEAR_ROWS if sum(h) == d + 2 else MAX_CONSTANT_ROWS
    complete = size <= limit

    def key(term):
        return order(term[1]), term[0]

    # A joint affine pass needs all columns, including non-query terms.
    if coordinate_path is not None and (not complete or targets is not None):
        raise ValueError('joint elimination requires a complete block')
    floor = None if targets is None else min(map(key, targets))

    def columns():
        for i, lead in enumerate(lm):
            if not h[i % g]:
                continue
            for p in choices(decrease(h, i % g), t, True):
                e = list(lead)
                for v in p:
                    # Affine blocks append one homogenizer per group.
                    if v < len(y):
                        e[y[v]] += 1
                term = i, tuple(e)
                if floor is None or key(term) >= floor:
                    yield term, (i, p)

    # Later columns cannot affect earlier pivots. Keep all intervening
    # columns, including non-queries, through the last affordable query.
    def column_key(column):
        return key(column[0])

    if complete:
        prefix = sorted(columns(), key=column_key, reverse=True)
    else:
        width = MAX_RETRY_COLUMNS if retry else MAX_SAMPLE_COLUMNS
        prefix = nlargest(width, columns(), key=column_key)
        queries = set(targets)
        while prefix and prefix[-1][0] not in queries:
            prefix.pop()
        if not prefix:
            return set(), False
    terms = [term for term, _ in prefix]
    lookup = {column: j for j, (_, column) in enumerate(prefix)}
    # A pivot in a subset of cofactor rows witnesses membership in the
    # full span. A missing pivot in such a projection is inconclusive.
    if not complete:
        # A short projection can exhaust its rank before late queries.
        height = max(2 * SAMPLE_ROWS, len(prefix)) if retry else SAMPLE_ROWS
        sample = np.random.default_rng(1987).choice(size, min(height, size), replace=False)
        sample.sort()
    matrix = np.zeros((len(terms), size if complete else len(sample)), dtype=np.uint8)
    offset = 0
    for hist, multiplier in rows:
        subsets = choices(hist, m)
        start = offset
        offset += len(subsets)
        if not complete:
            lo, hi = np.searchsorted(sample, [start, offset])
            subsets = [subsets[r - start] for r in sample[lo:hi]]
            start = lo
        for j in range(d + 1):
            by_index = defaultdict(list)
            for r, s in enumerate(subsets):
                by_index[s[j]].append((start + r, s[:j] + s[j+1:]))
            for i, pairs in by_index.items():
                sub, powers, values = minors(decrease(hist, i % g))
                dst, src = [], []
                for p, col in powers.items():
                    q = p if multiplier is None else insert(p, multiplier, g)
                    if (i, q) in lookup:
                        dst.append(lookup[i, q])
                        src.append(col)
                if dst:
                    out = [r for r, _ in pairs]
                    idx = [sub[s] for _, s in pairs]
                    entries = values[np.ix_(idx, src)].T
                    matrix[np.ix_(dst, out)] = ((-1)**j * entries) % 31 if products is None else entries
    assert offset == size
    with tempfile.TemporaryFile() as stream:
        height = matrix.shape[1]
        args = [binary, str(height)]
        if products is not None:
            args.extend(['--binary', str(len(products))])
            products.tofile(stream)
        matrix.tofile(stream)
        del matrix  # release the dense buffer before the pivot basis grows
        stream.seek(0)
        if coordinate_path is not None:
            args.append(coordinate_path)
        ids = subprocess.check_output(args, stdin=stream)
    if coordinate_path is not None:
        return terms, list(map(int, ids.split()))
    return {terms[int(i)] for i in ids.split()}, complete


def resolve(binary, a, lm, y, groups, targets, order):
    """Return decisions only for blocks that fit the pivot helper."""
    d, m, t = a.shape
    assert m % groups == t % groups == 0
    for i in range(m):
        for v in range(t):
            if i % groups != v % groups:
                assert not a[:, i, v].any() and lm[i][y[v]] == 0
    blocks = defaultdict(dict)
    for j, (i, e) in targets.items():
        h = tuple(sum(e[v] for v in y[b::groups]) for b in range(groups))
        if sum(h) in (d+1, d+2):
            blocks[h][j] = (i, e)
    minors = minor_table(a)
    decisions = {}
    for h, queries in blocks.items():
        pivots, complete = block(binary, a, lm, y, h, minors, queries.values(), order)
        if not complete and sum(h) == d + 1:
            pending = set(queries.values()) - pivots
            if pending:
                extra, _ = block(binary, a, lm, y, h, minors, pending, order, retry=True)
                pivots.update(extra)
        for j, term in queries.items():
            if complete or term in pivots:
                decisions[j] = 'hit' if term in pivots else 'miss'
    minors.cache_clear()
    return decisions
