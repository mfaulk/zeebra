#!/usr/bin/env python3
"""#2767 rows as `--input-only` JSON lines for tools/campaign_record.py (no sig_f4_study build).

Cyclic-n and Katsura-n as `benchmark_systems::{cyclic, katsura}` build them (n variables), and a
planted dense quadratic system `pmq-N-sS` (`pmqt-N-sS`): 2N (3N) random full-support quadratics in N variables over
2^31 - 1 with a random point as a common zero (Python's `random.Random(seed)`).
"""
import hashlib
import random
import sys

P = 2147483647


def term(c, e, names):
    f = [f'{names[i]}^{k}' if k > 1 else names[i] for i, k in enumerate(e) if k]
    if not f:
        return str(c)
    return '*'.join(([str(c)] if c != 1 else []) + f)


def text(poly, names):
    # grevlex, descending
    keys = sorted(poly, key=lambda e: (sum(e), tuple(-x for x in reversed(e))), reverse=True)
    out = ''
    for e in keys:
        c = poly[e] % P
        if c == 0:
            continue
        t = term(c, e, names)
        out += (' + ' if out else '') + t
    return out


def add(poly, e, c):
    poly[e] = (poly.get(e, 0) + c) % P


def cyclic(n):
    sys_ = []
    for w in range(1, n):
        p = {}
        for s in range(n):
            e = [0] * n
            for o in range(w):
                e[(s + o) % n] += 1
            add(p, tuple(e), 1)
        sys_.append(p)
    p = {}
    add(p, tuple([1] * n), 1)
    add(p, tuple([0] * n), -1)
    sys_.append(p)
    return sys_


def katsura(N):
    n = N - 1
    sys_ = []
    for l in range(n):
        p = {}
        for i in range(-n, n + 1):
            a, b = abs(i), abs(l - i)
            if a > n or b > n:
                continue
            e = [0] * N
            e[a] += 1
            e[b] += 1
            add(p, tuple(e), 1)
        e = [0] * N
        e[l] = 1
        add(p, tuple(e), -1)
        sys_.append(p)
    p = {}
    for i in range(-n, n + 1):
        e = [0] * N
        e[abs(i)] = 1
        add(p, tuple(e), 1)
    add(p, tuple([0] * N), -1)
    sys_.append(p)
    return sys_


def planted(n, m, seed):
    r = random.Random(seed)
    point = [r.randrange(P) for _ in range(n)]
    sys_ = []
    for _ in range(m):
        p = {}
        value = 0
        for i in range(n):
            for j in range(i, n):
                c = r.randrange(1, P)
                e = [0] * n
                e[i] += 1
                e[j] += 1
                add(p, tuple(e), c)
                value += c * point[i] * point[j]
        for i in range(n):
            c = r.randrange(1, P)
            e = [0] * n
            e[i] = 1
            add(p, tuple(e), c)
            value += c * point[i]
        add(p, tuple([0] * n), -value)
        sys_.append(p)
    return sys_


def row(name):
    fam, _, rest = name.partition('-')
    if fam == 'cyclic':
        s, n = cyclic(int(rest)), int(rest)
    elif fam == 'katsura':
        s, n = katsura(int(rest)), int(rest)
    else:  # pmq-N-sS (2N equations) or pmqt-N-sS (3N)
        n_, seed = rest.split('-')
        n = int(n_)
        s = planted(n, (3 if fam == 'pmqt' else 2) * n, int(seed[1:]))
    names = [f'x{i}' for i in range(1, n + 1)]
    gens = [text(p, names) for p in s]
    canon = (f'characteristic {P}\nextension-degree 1\norder grevlex\n'
             f'variables {",".join(names)}\n' + ''.join(f'generator {g}\n' for g in gens))
    import json
    return json.dumps(dict(field='m31', name=name, modulus=str(P),
                           digest=hashlib.sha256(canon.encode()).hexdigest(),
                           variables=names, generators=gens))


for name in sys.argv[1:]:
    print(row(name))
