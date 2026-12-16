"""Necessary kernel conditions for a leading affine KS cofactor signature."""
from collections import defaultdict
from math import comb
import subprocess
import sys
import tempfile

import numpy as np

from extension import products
from ks_blocks import choices, decrease, insert
from minors import leads, matrix, order
from multiples import load, span
from report import pct


def possible(binary, a, lm, k, h, targets, table):
    """Test kernel leads in one y histogram by ascending column elimination."""
    d, m, t = a.shape
    groups = len(h)
    powers = {p: j for j, p in enumerate(choices(h, t, True))}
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
    height = d * len(powers)
    if height > 32000 or height * len(ordered) > 1_400_000_000:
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


def affine_degree(data):
    """Largest queried shifted y degree that fits the helper's height limit."""
    k = data['k']
    t = data['n'] - k
    maximum = max(sum(e[k:]) for _, _, e in data['zeros'])
    return max(q for q in range(maximum + 1) if (k + 1) * comb(t + q, q) <= 32000)


def screen(binary, data, groups, *, affine=False):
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
        if sum(e[k:]) >= k + 2:
            # Keep the full-degree candidates conservatively.
            allowed.add(term)
        else:
            h = tuple(sum(e[k+g::groups]) for g in range(groups))
            queries[h].add(term)
        rows.append((term, sum(e[:k]), cost))
    for h, targets in queries.items():
        allowed.update(possible(binary, a, lm, k, h, targets, table))

    if affine:
        # Pad all multipliers through degree q-1 with one homogenizer.
        # Constants couple different histograms, so solve them together.
        q = affine_degree(data)
        targets = {term for term in allowed if sum(term[1][k:]) <= q}
        if targets:
            padded, _ = matrix(data, True, True, homogenize=True)
            keep = possible(binary, padded, lm, k, (q,), targets, table)
            allowed.difference_update(targets - keep)

    # Each x variable in the multiplier costs one nominal degree.
    limit = 1 + bound - (k + 3)
    return [(term is None or (term in allowed and x <= limit),
             term is None or term in allowed, cost) for term, x, cost in rows]


def report(binary):
    print('# Upper bounds on affine KS cofactor matches (#1987)\n')
    print('See the [necessary conditions](../../docs/research/jacobian-minor-census.md). '
          'The affine check runs through shifted y degree q. Both counts are upper '
          'bounds. Divisibility allows further monomial shifts.\n')
    print('| Input | Bound | q | Zeros | Direct | Products | Share | Divisibility | Products | Share |')
    print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|')
    names = [f'ks-m6-n6-k5-r3-s{seed}' for seed in (1, 2, 3)]
    names.extend(['ks-m6-n6-k5-r3-s1-gf16', 'ks-m6-n6-k5-r3-s1-gf256',
                  'ks-m6-n8-k5-r3-s2', 'ks-m7-n7-k4-r4-s1',
                  'ks-m7-n7-k4-r5-s1', 'ks-m8-n6-k5-r3-s1',
                  'ks-m8-n8-k4-r6-s1', 'ks-m8-n8-k5-r4-s1'])
    for name in names:
        data = load(name)
        _, _, n, _, r, *_ = name.split('-')
        rows = screen(binary, data, int(n[1:]) - int(r[1:]), affine=True)
        total = sum(data['products'].values())
        bound = max(map(int, data['products']))
        line = f'| {name} | {bound} | {affine_degree(data)} | {len(rows)} |'
        for j in (0, 1):
            costs = [row[2] for row in rows if row[j]]
            line += f' {len(costs)} | {sum(costs)} | {pct(sum(costs), total)} |'
        print(line, flush=True)


if __name__ == '__main__':
    report(sys.argv[1])
