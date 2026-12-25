#!/usr/bin/env python3
"""The reduced lex basis of a Feistel-MiMC chain row, derived without a Gröbner engine, and its
`reduced-basis-v1` digest: the check of Zeebra's lex basis on a cell no comparand completes.

    feistel_check.py --record RECORD.json [--expect SHA256]

The row's system is a chain in x1 .. xn: f_1 has x2 and a cubic in x1; f_i (1 < i < n) has
x_{i+1}, a cubic in x_i and x_{i-1}, each linear one alone in its term; f_n has a cubic in xn and
x_{n-1}. `check_chain` refuses a record of any other shape. Under lex with x1 > .. > xn:

- f_n gives x_{n-1} = g_{n-1}(xn), and f_i then gives x_{i-1} = g_{i-1}(xn) from g_i and g_{i+1},
  down to x1. Each step subtracts a multiple of earlier elements, so every x_i - g_i is in the
  ideal, and each f_i (i > 1) is in the ideal they generate.
- f_1 with x1 = g_1 and x2 = g_2 is a polynomial e(xn) of degree 3^n, in the ideal, and f_1 is in
  the ideal of e and the x_i - g_i.

So {x_i - g_i(xn), e(xn)} generates the same ideal. Its leading terms x1, .., x_{n-1}, xn^(3^n) are
pairwise coprime and deg g_i < 3^n, so it is the reduced lex Gröbner basis. Arithmetic is Python
integers; products go through Kronecker substitution.
"""
import argparse
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'tools'))
import m34_public_corpus as public  # noqa: E402


def multiply(a, b, p):
    """a * b mod p, coefficient lists low degree first."""
    width = ((2 * p.bit_length() + min(len(a), len(b)).bit_length()) + 7) // 8
    pack = lambda v: int.from_bytes(b''.join(c.to_bytes(width, 'little') for c in v), 'little')  # noqa: E731
    size = len(a) + len(b) - 1
    raw = (pack(a) * pack(b)).to_bytes(width * (size + 1), 'little')
    return [int.from_bytes(raw[i * width:(i + 1) * width], 'little') % p for i in range(size)]


def add(a, b, p):
    out = [0] * max(len(a), len(b))
    for i, c in enumerate(a):
        out[i] = c
    for i, c in enumerate(b):
        out[i] = (out[i] + c) % p
    return out


def scale(a, s, p):
    return [c * s % p for c in a]


def compose(cubic, g, p):
    """cubic(g), `cubic` the four coefficients of 1, y, y^2, y^3."""
    square = multiply(g, g, p)
    out = add([cubic[0]], scale(g, cubic[1], p), p)
    out = add(out, scale(square, cubic[2], p), p)
    return add(out, scale(multiply(square, g, p), cubic[3], p), p)


def check_chain(record):
    """Per equation: (the cubic in its own variable, the coefficient of the previous variable or
    None, the coefficient of the next variable or None). Raises on any other shape."""
    n, p = len(record['variables']), int(record['field']['characteristic'])
    if len(record['equations']) != n:
        raise ValueError('not one equation a variable')
    out = []
    for i, equation in enumerate(record['equations']):
        cubic, previous, following = [0, 0, 0, 0], None, None
        for term in equation:
            e, c = term['exponents'], int(term['coefficient'][0]) % p
            support = [j for j, d in enumerate(e) if d]
            if not support:
                cubic[0] = c
            elif support == [i] and e[i] <= 3:
                cubic[e[i]] = c
            elif support == [i - 1] and e[i - 1] == 1:
                previous = c
            elif support == [i + 1] and e[i + 1] == 1:
                following = c
            else:
                raise ValueError(f'equation {i + 1} has a term outside the chain: {e}')
        if not cubic[3] or (previous is None) != (i == 0) or (following is None) != (i == n - 1):
            raise ValueError(f'equation {i + 1} is not a chain equation')
        if not all(c for c in (previous, following) if c is not None):
            raise ValueError(f'equation {i + 1} has a zero link')
        out.append((cubic, previous, following))
    return out


def lex_basis(record):
    """The reduced lex basis as {exponents: coefficient} dictionaries, x1 > .. > xn."""
    n, p = len(record['variables']), int(record['field']['characteristic'])
    chain = check_chain(record)
    g = {n: [0, 1]}                                  # x_n = t
    for i in range(n, 1, -1):                        # f_i: following*x_{i+1} + cubic(x_i) + previous*x_{i-1}
        cubic, previous, following = chain[i - 1]
        rest = compose(cubic, g[i], p)
        if following is not None:
            rest = add(rest, scale(g[i + 1], following, p), p)
        g[i - 1] = scale(rest, -pow(previous, -1, p) % p, p)
    cubic, _, following = chain[0]
    eliminant = add(compose(cubic, g[1], p), scale(g[2], following, p), p)
    if len(eliminant) != 3 ** n + 1 or not eliminant[-1]:
        raise ValueError(f'the eliminant has degree {len(eliminant) - 1}, not {3 ** n}')

    def monomial(variable, degree):
        e = [0] * n
        e[variable - 1] = degree
        return tuple(e)

    basis = [{monomial(n, d): c for d, c in enumerate(eliminant) if c}]
    for i in range(1, n):
        element = {monomial(n, d): -c % p for d, c in enumerate(g[i]) if c}
        element[monomial(i, 1)] = 1
        basis.append(element)
    return basis, len(eliminant) - 1


def main():
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument('--record', required=True)
    p.add_argument('--expect', help="the engine's lex basis_sha256")
    a = p.parse_args()
    record = json.loads(pathlib.Path(a.record).read_text())
    record = record[0] if isinstance(record, list) else record
    basis, degree = lex_basis(record)
    digest = public.basis_digest(dict(record, order='lex'), basis)
    out = dict(schema='feistel-check-2278-v1', id=record['id'], characteristic=record['field']['characteristic'],
               variables=len(record['variables']), elements=len(basis), eliminant_degree=degree,
               terms=sum(len(b) for b in basis), basis_sha256=digest, expect=a.expect,
               agrees=None if a.expect is None else digest == a.expect)
    print(json.dumps(out, indent=1))
    sys.exit(0 if out['agrees'] is not False else 1)


if __name__ == '__main__':
    main()
