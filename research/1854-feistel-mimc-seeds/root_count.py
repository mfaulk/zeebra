#!/usr/bin/env python3
"""#1854: how many base-field points a Feistel-MiMC row has, with no Gröbner basis.

    research/1854-feistel-mimc-seeds/root_count.py feistel-mimc-r6@w59 feistel-mimc-r6-s1@w59 ...

The constrained output is a polynomial f of degree 3^rounds in the one free input X. The count is
deg gcd(X^p - X, f), and the points are the roots of that gcd when it has degree at most 3 (found
by trying it on the split X^p - X = X (X^((p-1)/2) - 1)(X^((p-1)/2) + 1) with random shifts).
Each point is then checked with `tools/permutation_models.py`'s permutation, which shares the
round constants with this script and nothing else. One JSON line per row.

Products are by Kronecker substitution into Python integers, so 9 rounds (degree 19,683) takes
about a minute.
"""
import json
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'tools'))
import permutation_corpus  # noqa: E402
import permutation_models as models  # noqa: E402

P = models.W59
SLOT = 2 * 64 + 24  # bits a coefficient of a product needs: two residues and up to 2^24 terms


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pack(a):
    return int.from_bytes(b''.join(c.to_bytes(SLOT // 8, 'little') for c in a), 'little')


def unpack(n, count):
    width = SLOT // 8
    raw = n.to_bytes(count * width, 'little')
    return [int.from_bytes(raw[i * width:(i + 1) * width], 'little') % P for i in range(count)]


def mul(a, b):
    if not a or not b:
        return []
    return trim(unpack(pack(a) * pack(b), len(a) + len(b) - 1))


def add(a, b):
    if len(a) < len(b):
        a, b = b, a
    return trim([(x + y) % P for x, y in zip(a, b)] + a[len(b):])


def sub(a, b):
    return add(a, [-c % P for c in b])


class Modulus:
    """Remainders by a monic f, by Newton's inverse of its reversal."""

    def __init__(self, f):
        self.f, self.n = f, len(f) - 1
        reverse, inverse, precision = f[::-1], [1], 1
        while precision < self.n:
            precision *= 2
            step = mul(mul(inverse, inverse), reverse[:precision])[:precision]
            inverse = trim(sub([2 * c % P for c in inverse], step)[:precision])
        self.inverse = inverse

    def rem(self, a):
        if len(a) <= self.n:
            return a
        k = len(a) - self.n
        quotient = mul(a[::-1][:k], self.inverse[:k])[:k]
        quotient = (quotient + [0] * (k - len(quotient)))[::-1]
        return trim(sub(a, mul(quotient, self.f))[:self.n])

    def mulmod(self, a, b):
        return self.rem(mul(a, b))

    def power(self, base, exponent):
        out = [1]
        for bit in bin(exponent)[2:]:
            out = self.mulmod(out, out)
            if bit == '1':
                out = self.mulmod(out, base)
        return out


def monic(a):
    lead = pow(a[-1], -1, P)
    return [c * lead % P for c in a]


def gcd(a, b):
    """The monic gcd, by Euclid's steps one leading term at a time."""
    a, b = list(a), list(b)
    while b:
        b = monic(b)
        while len(a) >= len(b):
            lead, shift = a[-1], len(a) - len(b)
            if lead:
                for i, c in enumerate(b):
                    a[shift + i] = (a[shift + i] - lead * c) % P
            a.pop()
            trim(a)
        a, b = b, a
    return monic(a) if a else []


def output_polynomial(rounds, seed):
    """The right output of Perm(X, seed) as a polynomial in X, lowest term first."""
    left, right = [0, 1], trim([seed % P])
    for index, constant in enumerate(models.feistel_mimc_constants(rounds, P)):
        shifted = add(left, [constant])
        right = add(right, mul(mul(shifted, shifted), shifted))
        if index + 1 < rounds:
            left, right = right, left
    return right


def roots(g, rng):
    """The roots of a squarefree product of linear factors, by equal-degree splitting."""
    if len(g) <= 1:
        return []
    if len(g) == 2:
        return [-g[0] * pow(g[1], -1, P) % P]
    modulus = Modulus(monic(g))
    while True:
        half = modulus.power([rng.randrange(P), 1], (P - 1) // 2)
        part = gcd(g, sub(half, [1]))  # the roots x with x + shift a nonzero square
        if 1 < len(part) < len(g):
            return roots(part, rng) + roots(divide(g, part), rng)


def divide(a, b):
    """a / b for a monic divisor b that divides a."""
    a, quotient = list(a), [0] * (len(a) - len(b) + 1)
    for shift in range(len(a) - len(b), -1, -1):
        lead = a[shift + len(b) - 1]
        quotient[shift] = lead
        for i, c in enumerate(b):
            a[shift + i] = (a[shift + i] - lead * c) % P
    assert not trim(a)
    return trim(quotient)


def count(row):
    name, field = row.split('@')
    primitive, parameters = permutation_corpus.parse(name, field)
    if primitive != 'feistel-mimc' or field != 'w59':
        raise ValueError(f'{row}: not a Feistel-MiMC row at w59')
    rounds, seed = parameters['rounds'], parameters['seed'] or 0
    f = output_polynomial(rounds, seed)
    assert len(f) - 1 == 3 ** rounds
    modulus = Modulus(monic(f))
    frobenius = modulus.power([0, 1], P)
    split = gcd(modulus.f, sub(frobenius, [0, 1]))
    statement = permutation_corpus.statement(name, field)
    found = sorted(roots(split, random.Random(1854))) if len(split) <= 4 else None
    if found is not None:
        assert len(found) == len(split) - 1
        assert all(models.accepts(statement, [x]) for x in found)
    return dict(row=row, statement=statement, degree=len(f) - 1, base_field_points=len(split) - 1,
                points=None if found is None else [str(x) for x in found])


def main():
    for row in sys.argv[1:]:
        print(json.dumps(count(row)), flush=True)
    return 0 if len(sys.argv) > 1 else 64


if __name__ == '__main__':
    sys.exit(main())
