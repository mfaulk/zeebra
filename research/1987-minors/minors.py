"""Leading module terms of maximal-minor relations over the fixture fields."""
from itertools import combinations, combinations_with_replacement
from math import comb
import subprocess
import tempfile

import numpy as np

from collect import EXTENSIONS
from extension import packed_pivots
from ks_blocks import resolve


def order(e):
    return sum(e), tuple(-x for x in reversed(e))


def leads(system, *, table=None):
    result, seen = [], set()
    for f in system:
        terms = {tuple(e): c for c, e in f}
        lm = max(terms, key=order)
        if table is None:
            inv = pow(terms[lm], -1, 31)
            monic = frozenset((e, c * inv % 31) for e, c in terms.items())
        else:
            if any(not 0 < c < len(table) for c in terms.values()):
                raise ValueError('invalid binary field coefficient')
            inv = np.flatnonzero(table[terms[lm]] == 1).item()
            monic = frozenset((e, table[c, inv]) for e, c in terms.items())
        assert monic not in seen
        seen.add(monic)
        result.append(lm)
    return result


def matrix(data, left, affine, *, homogenize=False):
    """Append a homogenizing variable for the constant parts if requested."""
    if homogenize and not affine:
        raise ValueError('expected an affine input')
    k, n = data['k'], data['n']
    x, y = range(k), range(k, n)
    if not left:
        x, y = y, x
    a = np.zeros((len(x) + affine, len(data['system']), len(y) + homogenize), dtype=np.int32)
    for i, f in enumerate(data['system']):
        for c, e in f:
            u, v = e[x.start:x.stop], e[y.start:y.stop]
            assert int(not affine) <= sum(u) <= 1 and int(not affine) <= sum(v) <= 1
            if sum(v) or homogenize:
                a[u.index(1) if sum(u) else -1, i, v.index(1) if sum(v) else -1] = c
    return a, y


def determinants(a, *, table=None):
    """Laplace expansion in the last column, reusing all smaller minors."""
    d, m, t = a.shape
    rows, powers, values = {(): 0}, {(): 0}, np.ones((1, 1), dtype=np.int32)
    for r in range(1, d + 1):
        subsets = list(combinations(range(m), r))
        terms = combinations_with_replacement(range(t), r)
        terms = {e: i for i, e in enumerate(terms)}
        out = np.zeros((len(subsets), len(terms)), dtype=np.int32)
        dest = [[terms[tuple(sorted((*e, v)))] for e in powers] for v in range(t)]
        for j in range(r):
            idx = np.array([rows[s[:j] + s[j+1:]] for s in subsets])
            coeff = a[r-1, [s[j] for s in subsets]]
            if table is None:
                coeff = (-1)**(j+r-1) * coeff
            for start in range(0, len(subsets), 128):
                block = slice(start, start + 128)
                prev = values[idx[block]]
                for v, cols in enumerate(dest):
                    if table is None:
                        out[block, cols] += prev * coeff[block, v, None]
                    else:
                        out[block, cols] ^= table[prev, coeff[block, v, None]]
        rows = {s: i for i, s in enumerate(subsets)}
        powers, values = terms, out % 31 if table is None else out
    return rows, powers, values


def pivots(binary, a, y, lm, targets=None, *, table=None, subsets=None):
    d, m, _ = a.shape
    rows, powers, values = determinants(a, table=table)
    if subsets is None:
        subsets = list(combinations(range(m), d + 1))
    lookup = np.zeros((m, len(subsets)), dtype=int)
    sign = np.zeros_like(lookup, dtype=np.int32)
    for r, s in enumerate(subsets):
        for j, i in enumerate(s):
            lookup[i, r] = rows[s[:j] + s[j+1:]]
            sign[i, r] = (-1)**j

    # Only columns down through the last queried term can affect its pivot.
    key = lambda term: (order(term[1]), term[0])
    floor = min(map(key, targets)) if targets is not None else None
    columns = {}
    for power, col in powers.items():
        for i, lead in enumerate(lm):
            e = list(lead)
            for v in power:
                if v < len(y):  # dehomogenize the optional last variable
                    e[y[v]] += 1
            term = (i, tuple(e))
            if floor is None or key(term) >= floor:
                columns[term] = col
    terms = sorted(columns, key=key, reverse=True)
    if table is not None:
        # Both cofactor signs are +1 in characteristic two.
        def vectors():
            for term in terms:
                i, _ = term
                yield np.where(sign[i], values[lookup[i], columns[term]], 0).astype(np.uint8)
        return {terms[j] for j in packed_pivots(vectors(), len(subsets), table)}
    with tempfile.TemporaryFile() as stream:
        for term in terms:
            i, _ = term
            column = values[lookup[i], columns[term]] * sign[i] % 31
            stream.write(column.astype(np.uint8).tobytes())
        stream.seek(0)
        ids = subprocess.check_output([binary, str(len(subsets))], stdin=stream)
    return {terms[int(j)] for j in ids.split()}


def extension_screen(data):
    """Only rule out full-degree augmented cofactors. No GF(31) arithmetic."""
    k, l = data['k'], data['n'] - data['k']
    for f in data['system']:
        degrees = {(sum(e[:k]), sum(e[k:])) for _, e in f}
        if (1, 1) not in degrees or not degrees <= {(1, 1), (1, 0), (0, 1), (0, 0)}:
            raise ValueError('expected affine bilinear inputs with bilinear leads')
    # A k+1 column determinant in y gains one y in the signature shift.
    return ['unresolved' if sum(e[k:]) >= k + 2 or sum(e[:k]) >= l + 2 else 'miss'
            for _, _, e in data['zeros']]


def classify(binary, name, data):
    """Return one of hit, miss, unresolved for every settled zero."""
    zeros = data['zeros']
    if data.get('field', 'gf31') != EXTENSIONS.get(name, 'gf31'):
        raise ValueError('fixture and trace field disagree')
    if name in EXTENSIONS:
        return extension_screen(data)
    if name == 'mq':
        k = data['k']
        assert any(max(sum(e[:k]), sum(e[k:])) > 1 for f in data['system'] for _, e in f)
        return ['control'] * len(zeros)
    affine = not name.endswith('-h')
    lm = leads(data['system'])
    result = ['miss'] * len(zeros)
    for left in (True, False):
        a, y = matrix(data, left, affine)
        d, m, t = a.shape
        targets = {}
        grouped = left and name.startswith("ks-")
        for j, (i, _, e) in enumerate(zeros):
            q = tuple(b - c for b, c in zip(e, lm[i]))
            assert min(q) >= 0 and sum(lm[i][:data['k']]) == sum(lm[i][data['k']:]) == 1
            degree = sum(q[y.start:y.stop])
            if degree < d or m <= d:
                continue
            if not grouped and (degree > d or comb(m, d+1) > 10000
                                or comb(m, d)*comb(t+d-1, d) > 40_000_000):
                if result[j] != 'hit':
                    result[j] = 'unresolved'
                continue
            targets[j] = (i, tuple(b if v in y else lm[i][v] for v, b in enumerate(e)))
        if grouped and targets:
            # The #1850 generator interleaves n-r kernel columns.
            _, _, n, _, r, _ = name.split('-')
            groups = int(n[1:]) - int(r[1:])
            decisions = resolve(binary, a, lm, y, groups, targets, order)
            for j in targets:
                result[j] = decisions.get(j, 'unresolved')
        elif targets:
            hits = pivots(binary, a, y, lm, targets.values())
            for j, term in targets.items():
                if term in hits:
                    result[j] = 'hit'
    return result
