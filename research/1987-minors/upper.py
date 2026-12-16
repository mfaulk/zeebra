"""Necessary kernel conditions for a leading affine KS cofactor signature."""
from collections import defaultdict
from math import comb, prod
import struct
import subprocess
import sys
import tempfile

import numpy as np

from extension import products
from ks_blocks import choices, decrease, insert
from minors import leads, matrix, order
from multiples import load, span
from report import counts, pct


SPARSE_ROWS = 260_000
MAX_ROWS = 41_000
MAX_BYTES = 1_700_000_000

# Ordinary coordinates in trace order. Each point is checked against
# the original input equations before it contributes any constraints.
POINTS = {
    'ks-m7-n7-k4-r4-s1': (30, 14, 4, 13, 11, 26, 19, 27, 18, 0, 17, 29, 14, 20, 7, 6),
    'ks-m7-n7-k4-r5-s1': (30, 14, 4, 13, 13, 7, 10, 30, 27, 5, 13, 19, 5, 6),
    'ks-m8-n8-k4-r6-s1': (30, 14, 4, 13, 7, 13, 12, 22, 29, 7, 17, 6, 19, 30, 4, 16),
    'ks-m6-n8-k5-r3-s2': (30, 26, 13, 0, 19, 29, 24, 2, 21, 25, 28, 0, 6, 13, 26, 28, 24, 27, 30, 3),
    'ks-m8-n6-k5-r3-s1': (30, 14, 4, 13, 29, 24, 19, 2, 16, 3, 23, 27, 10, 21),
    'ks-m8-n8-k5-r4-s1': (30, 14, 4, 13, 29, 9, 23, 5, 7, 10, 19, 27, 26, 28, 8, 15, 17, 25, 8, 18, 2),
}


def verified_y(data, point):
    """Return y with the homogenizer after verifying the full assignment."""
    if data.get('field', 'gf31') != 'gf31' or len(point) != data['n']:
        raise ValueError('expected a GF(31) point in trace order')
    for equation in data['system']:
        value = sum(c * prod(pow(v, r, 31) for v, r in zip(point, e, strict=True))
                    for c, e in equation)
        if value % 31:
            raise ValueError('point does not solve the trace')
    return (*point[data['k']:], 1)


def sparse_affine(binary, a, ordered, terms, q, evaluation):
    """Stream GF(31) affine columns with output monomials in descending grevlex."""
    d, m, t = a.shape
    # The homogenizer is last, so larger ordinary degrees come first.
    powers = sorted(choices((q,), t, True), key=lambda p: p[::-1])
    offsets = {p: d * j for j, p in enumerate(powers)}
    base = d * len(powers)
    height = base + (m if evaluation is not None else 0)
    if height > SPARSE_ROWS:
        raise ValueError('outside sparse affine budget')
    entries = [[(int(v), int(r), int(a[r, i, v])) for r, v in zip(*np.nonzero(a[:, i]))]
               for i in range(m)]
    with tempfile.TemporaryFile() as stream:
        for term in ordered:
            i, _ = term
            p = terms[term]
            column = [(offsets[tuple(sorted((*p, v)))] + r, c) for v, r, c in entries[i]]
            if evaluation is not None:
                column.append((base + i, prod(evaluation[v] for v in p) % 31))
            stream.write(bytes([len(column)]))
            stream.write(b''.join(struct.pack('<IB', j, c) for j, c in column))
        stream.seek(0)
        return subprocess.check_output([binary, str(height), '--sparse31'], stdin=stream)


def possible(binary, a, lm, k, h, targets, table, evaluation=None):
    """Test kernel leads in one y histogram by ascending column elimination."""
    d, m, t = a.shape
    groups = len(h)
    terms = {}
    for g, count in enumerate(h):
        if not count:
            continue
        for p in choices(decrease(h, g), t, True):
            for i in range(g, m, groups):
                e = list(lm[i])
                for v in p:
                    # The optional last variable is set to one.
                    if k + v < len(e):
                        e[k+v] += 1
                terms[i, tuple(e)] = p
    key = lambda term: (order(term[1]), term[0])
    last = max(map(key, targets))
    ordered = sorted((term for term in terms if key(term) <= last), key=key)
    # Only the affine pass appends a homogenizer.
    if table is None and t == len(lm[0]) - k + 1:
        assert groups == 1
        ids = sparse_affine(binary, a, ordered, terms, h[0], evaluation)
        return targets - {ordered[int(j)] for j in ids.split()}
    # A row untouched through the last query is zero on this prefix.
    # Index only the output powers reached by a retained column.
    used = {insert(terms[term], v, groups) for term in ordered
            for v in range(term[0] % groups, t, groups)}
    powers = {p: j for j, p in enumerate(sorted(used))}
    assert evaluation is None
    height = d * len(powers)
    if height > MAX_ROWS or height * len(ordered) > MAX_BYTES:
        raise ValueError('outside kernel block budget')
    with tempfile.TemporaryFile() as stream:
        args = [binary, str(height)]
        if table is not None:
            args.extend(['--binary', str(len(table))])
            table.tofile(stream)
        col = np.zeros((len(powers), d), dtype=np.uint8)
        for term in ordered:
            i, _ = term
            col.fill(0)
            for v in range(i % groups, t, groups):
                col[powers[insert(terms[term], v, groups)]] = a[:, i, v]
            stream.write(col.tobytes())
        stream.seek(0)
        ids = subprocess.check_output(args, stdin=stream)
    return targets - {ordered[int(j)] for j in ids.split()}


def affine_degree(data, *, evaluation=False):
    """Largest queried shifted y degree that fits the helper's height limit."""
    k = data['k']
    t = data['n'] - k
    maximum = max(sum(e[k:]) for _, _, e in data['zeros'])
    extra = len(data['system']) if evaluation else 0
    limit = SPARSE_ROWS if data.get('field', 'gf31') == 'gf31' else MAX_ROWS
    return max(q for q in range(maximum + 1) if (k + 1) * comb(t + q, q) + extra <= limit)


def screen(binary, data, groups, *, affine=False, point=None):
    """Bound direct membership and divisibility by a bounded leading term."""
    k = data['k']
    bound = max(map(int, data['products']))
    other_bound = data['n'] - k + 3
    if not k + 3 <= bound <= other_bound:
        raise ValueError('outside supported working degrees')
    other = set()
    if bound == other_bound:
        # Only constant y-Jacobian cofactors fit. If no pivot drops,
        # all have shifted x degree bound-1, above the x-side limit.
        terms, _ = span(binary, data, False, bound)
        if any(sum(e[:k]) != bound - 1 for _, e in terms):
            raise ValueError('opposite orientation may overlap')
        other.update(terms)
    field = data.get('field', 'gf31')
    table = None if field == 'gf31' else products(field)
    lm = leads(data['system'], table=table)
    a, y = matrix(data, True, True)
    for i, lead in enumerate(lm):
        if sum(lead[:k]) != 1 or sum(lead[k:]) != 1:
            raise ValueError('expected bilinear leads')
        if any(a[:, i, v].any() and i % groups != v % groups for v in range(len(y))):
            raise ValueError('equation spans kernel columns')

    queries = defaultdict(set)
    allowed = set()
    rows = []
    for i, cost, e in data['zeros']:
        if any(v < w for v, w in zip(e, lm[i], strict=True)):
            raise ValueError('invalid shifted signature')
        if sum(e) > bound:
            raise ValueError('signature above working degree')
        if (i, tuple(e)) in other:
            rows.append((None, 0, cost))
            continue
        # Divide out the x multiplier. Its common shift preserves order.
        term = (i, lm[i][:k] + tuple(e[k:]))
        if sum(e[k:]) >= k + 2 and groups != 2:
            # The two-group blocks fit even at and above full degree.
            # Keep high-degree candidates conservatively on wider inputs.
            allowed.add(term)
        else:
            h = tuple(sum(e[k+g::groups]) for g in range(groups))
            queries[h].add(term)
        rows.append((term, sum(e[:k]), cost))
    for h, targets in queries.items():
        allowed.update(possible(binary, a, lm, k, h, targets, table))

    if affine:
        evaluation = verified_y(data, point) if point is not None else None
        # Pad all multipliers through degree q-1 with one homogenizer.
        # Constants couple different histograms, so solve them together.
        q = affine_degree(data, evaluation=evaluation is not None)
        targets = {term for term in allowed if sum(term[1][k:]) <= q}
        if targets:
            padded, _ = matrix(data, True, True, homogenize=True)
            keep = possible(binary, padded, lm, k, (q,), targets, table, evaluation)
            allowed.difference_update(targets - keep)

    # Each x variable in the multiplier costs one nominal degree.
    limit = 1 + bound - (k + 3)
    return [(term is None or (term in allowed and x <= limit),
             term is None or term in allowed, cost) for term, x, cost in rows]


def degree_bounds(data, rows):
    """Group candidates by trace degree using the same budget at every degree."""
    if any(str(sum(e)) not in data['products'] for _, _, e in data['zeros']):
        raise ValueError('missing product total for a zero row degree')
    for j in (0, 1):
        labels = ('hit' if row[j] else 'miss' for row in rows)
        yield list(counts(data, labels))


def report(binary):
    print('# Upper bounds on affine KS cofactor matches (#1987)\n')
    print('See the [necessary conditions](../../docs/research/jacobian-minor-census.md). '
          'The affine check runs through shifted y degree q. Both counts are upper '
          'bounds. Inputs with verified points also require vanishing there. '
          'Divisibility allows further monomial shifts.\n')
    print('| Input | Bound | q | Zeros | Direct | Products | Share | Divisibility | Products | Share |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    names = [f'ks-m6-n6-k5-r3-s{seed}' for seed in (1, 2, 3)]
    names.extend(['ks-m6-n6-k5-r3-s1-gf16', 'ks-m6-n6-k5-r3-s1-gf256',
                  'ks-m6-n8-k5-r3-s2', 'ks-m7-n7-k4-r4-s1',
                  'ks-m7-n7-k4-r5-s1', 'ks-m8-n6-k5-r3-s1',
                  'ks-m8-n8-k4-r6-s1', 'ks-m8-n8-k5-r4-s1'])
    details = {}
    for name in names:
        data = load(name)
        _, _, n, _, r, *_ = name.split('-')
        rows = screen(binary, data, int(n[1:]) - int(r[1:]), affine=True, point=POINTS.get(name))
        total = sum(data['products'].values())
        bound = max(map(int, data['products']))
        q = affine_degree(data, evaluation=name in POINTS)
        line = f'| {name} | {bound} | {q} | {len(rows)} |'
        direct, divisible = degree_bounds(data, rows)
        details[name] = list(zip(direct, divisible, strict=True))
        for degrees in (direct, divisible):
            hits = sum(row[1] for _, row in degrees)
            work = sum(row[2] for _, row in degrees)
            line += f' {hits} | {work} | {pct(work, total)} |'
        print(line, flush=True)

    print('\n## Ceilings by shifted signature degree\n')
    print('Each degree uses the final bound for its trace. Shares divide by all '
          'zero rows or all coefficient products at that degree.')
    for name, degrees in details.items():
        print(f'\n### {name}\n')
        print('| Degree | Zeros | Direct | Direct products | Divisibility | '
              'Row share | Divisible products | All products | Product share |')
        print('|---|---:|---:|---:|---:|---:|---:|---:|---:|')
        for (degree, direct), (_, divisible) in degrees:
            zeros, hits, work, _, _, total = divisible
            print(f'| {degree} | {zeros} | {direct[1]} | {direct[2]} | {hits} | '
                  f'{pct(hits, zeros)} | {work} | {total} | {pct(work, total)} |')


if __name__ == '__main__':
    report(sys.argv[1])
