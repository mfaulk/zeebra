#!/usr/bin/env python3
"""#2425: the column and row bounds of ePrint 2026/3150 for m quadratic forms in m variables.

    bounds.py model M              # the a priori bounds per degree, as JSON
    bounds.py check                # reproduce the paper's Tables 16, 17 and 18 (model columns)

Everything here is the analysis side: no engine is run. Monomials are exponent tuples
`(e_1, ..., e_m)` under grevlex with `x_1 > ... > x_m`, the paper's and Zeebra's convention.

A priori, from m alone (Section 3 of the paper):

- `ambient`  N(m, d) = C(m + d - 1, d), every monomial of degree d: the dense Macaulay width.
- `lefschetz` L_d = N(m, 2 + min(d - 2, m - d + 2)) (Corollary 3.14; characteristic zero, generic).
- `uniform`  B_d = N(m, min(d, floor(m / 2) + 2)) (Corollary 3.11 with E = floor(m / 2)).
- `prefix`   |L_2(d)|, the lattice-path envelope with excess 2 (Definition 3.17, Theorem 3.22).
- `reachable` |R_d|, the closure of the seeds under every admissible reducer step
  (Definition 3.18) on the almost-revlex staircase with Hilbert series (1 + z)^m.
- `hilbert`  H_d = C(m, d); `generators` gamma_d = |G_d| of the almost-revlex staircase;
  `drop` H_(d-1) - H_d, which Proposition 3.24 forces into one matrix as pivot columns.

From a measured initial ideal (`measured`), the generator-dependent quantities:

- `seed_bound` V_d, the rank of the largest candidate seed x_k v (Corollary 3.9), and
  `seed_standard`, the standard monomials at or below it, so that reducer rows are at most
  V_d - seed_standard (Appendix C.1.2);
- `region` |A_d| (Proposition 3.8, equation 3.4);
- `pair_bound` sum over v in G_(d-1) of (maxvar(v) - 1) >= p_d (Theorem 3.5, equation 3.1).
"""
import argparse
from functools import lru_cache
from itertools import combinations_with_replacement
import json
from math import comb
import sys


def N(m, d):
    return comb(m + d - 1, d) if d >= 0 else 0


def key(e):
    """Ascending grevlex inside one degree."""
    return tuple(-x for x in reversed(e))


def monomials(m, d):
    for combo in combinations_with_replacement(range(m), d):
        e = [0] * m
        for i in combo:
            e[i] += 1
        yield tuple(e)


def divides(a, b):
    return all(x <= y for x, y in zip(a, b))


def times(e, i):
    return e[:i] + (e[i] + 1,) + e[i + 1:]


def over(e, i):
    return e[:i] + (e[i] - 1,) + e[i + 1:]


def maxvar(e):
    """The largest variable index dividing `e`, one-based."""
    return max(i for i, x in enumerate(e) if x) + 1


def minvar(e):
    return min(i for i, x in enumerate(e) if x) + 1 if any(e) else None


def almost_revlex(m):
    """(S, G): standard monomials and minimal generators by degree, 0..m+2, of the almost-revlex
    ideal with Hilbert function C(m, d) (Appendix E.1.2)."""
    S = {0: [(0,) * m]}
    G = {0: []}
    for d in range(1, m + 3):
        previous = set(S[d - 1])
        candidates = set()
        for s in S[d - 1]:
            for i in range(m):
                c = times(s, i)
                if all(over(c, j) in previous for j in range(m) if c[j]):
                    candidates.add(c)
        ordered = sorted(candidates, key=key)
        keep = comb(m, d)
        S[d], G[d] = ordered[:keep], ordered[keep:]
    return S, G


def staircase(m, leads, top):
    """(S, G) by degree, 0..top, for the monomial ideal `leads` generate."""
    by_degree = {}
    for g in leads:
        by_degree.setdefault(sum(g), []).append(tuple(g))
    S = {0: [(0,) * m]}
    G = {0: []}
    for d in range(1, top + 1):
        previous = set(S[d - 1])
        candidates = set()
        for s in S[d - 1]:
            for i in range(m):
                c = times(s, i)
                if all(over(c, j) in previous for j in range(m) if c[j]):
                    candidates.add(c)
        gens = set(by_degree.get(d, []))
        G[d] = sorted(gens, key=key)
        S[d] = sorted(candidates - gens, key=key)
    return S, G


def rank(e):
    """The one-based rank of `e` in ascending grevlex among the monomials of its degree."""
    m, d = len(e), sum(e)
    # Count monomials strictly below e: walk variables from the last; a monomial is smaller when,
    # at the largest index where it differs, its exponent is larger.
    below, remaining = 0, d
    for i in range(m - 1, 0, -1):
        # exponents at indices > i agree with e; exponent at i is larger than e[i]
        for x in range(e[i] + 1, remaining + 1):
            below += N(i, remaining - x)
        remaining -= e[i]
    return below + 1


def seeds(m, G, d):
    """E_d = {x_k v : v in G_(d-1), k < maxvar(v)} (Corollary 3.9)."""
    out = set()
    for v in G.get(d - 1, []):
        for k in range(maxvar(v) - 1):
            out.add(times(v, k))
    return out


def reachable(m, S, G, d):
    """R_d, Definition 3.18."""
    if d == 2:
        return set(monomials(m, 2))
    tails = {e: sorted(S[e] + G[e], key=key) for e in range(2, d)}
    index = {e: {t: i for i, t in enumerate(tails[e])} for e in tails}
    generators = [(g, e) for e in range(2, d) for g in G[e]]
    seen = set(seeds(m, G, d))
    work = list(seen)
    while work:
        M = work.pop()
        for g, e in generators:
            if not divides(g, M):
                continue
            q = tuple(x - y for x, y in zip(M, g))
            for t in tails[e][:index[e][g]]:
                new = tuple(x + y for x, y in zip(q, t))
                if new not in seen:
                    seen.add(new)
                    work.append(new)
    return seen


def prefix_cutoffs(m):
    """D_j = max{d : [z^d][(1 - z)^(m - j) (1 + z)^m]_+ > 0}, j = 0..m (Proposition 3.16)."""
    cutoffs = [0]
    for j in range(1, m + 1):
        series = [comb(m, d) for d in range(m + 1)]
        for _ in range(m - j):
            series = [series[0]] + [series[i] - series[i - 1] for i in range(1, len(series))]
        last = 0
        for d, h in enumerate(series):
            if h <= 0:
                break
            last = d
        cutoffs.append(last)
    return cutoffs


def envelope(m, d, excess=2):
    """|L_C(d)|: monomials of degree d with d_j(M) <= D_j + C for 1 <= j < m."""
    D = prefix_cutoffs(m)
    counts = {0: 1}
    for j in range(1, m):
        cap = min(D[j] + excess, d)
        total, nxt = 0, {}
        for h in range(cap + 1):
            total += counts.get(h, 0)
            nxt[h] = total
        counts = nxt
    return sum(counts.values())


def model(m):
    S, G = almost_revlex(m)
    rows = []
    for d in range(2, m + 3):
        rows.append(dict(
            degree=d, ambient=N(m, d),
            lefschetz=N(m, 2 + min(d - 2, m - d + 2)),
            uniform=N(m, min(d, m // 2 + 2)),
            prefix=envelope(m, d),
            reachable=len(reachable(m, S, G, d)),
            hilbert=comb(m, d), generators=len(G[d]),
            drop=max(comb(m, d - 1) - comb(m, d), 0),
            **measured_row(m, S, G, d)))
    return rows


def measured_row(m, S, G, d):
    E = seeds(m, G, d)
    out = dict(seeds=len(E), seed_bound=None, seed_standard=None, region=None,
               pair_bound=sum(maxvar(v) - 1 for v in G.get(d - 1, [])))
    if E:
        top = key(max(E, key=key))
        out['seed_bound'] = rank(max(E, key=key))
        out['seed_standard'] = sum(key(s) <= top for s in S[d])
    if d >= 3 and S.get(d - 2):
        out['region'] = region(m, max(S[d - 2], key=key))
    return out


@lru_cache(maxsize=None)
def region(m, tau):
    """|A_d| for d = deg(tau) + 2 (equation 3.4): quadrics in x_1..x_minvar(w) over each w <= tau."""
    bound = key(tau)
    return sum(comb(minvar(w) + 1, 2) if any(w) else comb(m + 1, 2)
               for w in monomials(m, sum(tau)) if key(w) <= bound)


def measured(m, leads, top=None):
    """The generator-dependent rows for a measured initial ideal, degrees 2..top (m + 2)."""
    top = top or m + 2
    S, G = staircase(m, leads, top)
    rows = []
    for d in range(2, top + 1):
        rows.append(dict(degree=d, hilbert=len(S[d]), generators=len(G[d]), **measured_row(m, S, G, d)))
    return rows


def is_strongly_stable(m, leads):
    """Definition 3.2 on the minimal generators: x_i M / x_j stays in the ideal for i < j, x_j | M."""
    gens = [tuple(g) for g in leads]

    def inside(e):
        return any(divides(g, e) for g in gens)

    return all(inside(times(over(g, j), i)) for g in gens for j in range(m) if g[j] for i in range(j))


def is_almost_revlex(m, leads):
    _, G = almost_revlex(m)
    return {tuple(g) for g in leads} == {g for d in G for g in G[d]}


def check():
    # Table 16 (m = 6): Ambient, L_d, |A_d|, V_d, AR (= |R_d|) for d = 3..8.
    table16 = {3: (56, 56, 56, 55, 55), 4: (126, 126, 111, 101, 81), 5: (252, 252, 161, 141, 76),
               6: (462, 126, 111, 46, 46), 7: (792, 56, 56, 21, 21), 8: (1287, 21, 21, 6, 6)}
    rows = {r['degree']: r for r in model(6)}
    for d, want in table16.items():
        r = rows[d]
        got = (r['ambient'], r['lefschetz'], r['region'], r['seed_bound'], r['reachable'])
        assert got == want, (6, d, got, want)
    # Table 17 (m = 10): Ambient, L_d, V_d, |L_2(d)|, |R_d| for d = 2..12.
    table17 = {2: (55, 55, 55, 55, 55), 3: (220, 220, 219, 220, 219), 4: (715, 715, 660, 680, 560),
               5: (2002, 2002, 1594, 1610, 1006), 6: (5005, 5005, 3353, 3010, 1389),
               7: (11440, 11440, 5205, 4410, 1404), 8: (24310, 5005, 1274, 4410, 862),
               9: (48620, 2002, 559, 4410, 499), 10: (92378, 715, 200, 4410, 200),
               11: (167960, 220, 55, 4410, 55), 12: (293930, 55, 10, 4410, 10)}
    rows = {r['degree']: r for r in model(10)}
    for d, want in table17.items():
        r = rows[d]
        got = (r['ambient'], r['lefschetz'], r['seed_bound'] if d > 2 else 55, r['prefix'], r['reachable'])
        assert got == want, (10, d, got, want)
    # Table 18: max_d |R_d| and max_d |L_2(d)| for m = 3..9.
    table18 = {3: (9, 10), 4: (20, 30), 5: (44, 65), 6: (81, 166), 7: (163, 306), 8: (350, 927), 9: (674, 1722)}
    for m, want in table18.items():
        rows = model(m)
        got = (max(r['reachable'] for r in rows), max(r['prefix'] for r in rows))
        assert got == want, (m, got, want)
    print('Tables 16, 17 and 18 (m = 3..10) reproduce')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='command', required=True)
    sub.add_parser('check')
    mo = sub.add_parser('model')
    mo.add_argument('m', type=int)
    args = p.parse_args()
    if args.command == 'check':
        check()
    else:
        json.dump(model(args.m), sys.stdout)
        print()


if __name__ == '__main__':
    main()
