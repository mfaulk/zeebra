#!/usr/bin/env python3
"""Tests of feistel_check.py over small chains: python3 research/2278-matched-cells/feistel_check_test.py"""
import itertools
import pathlib
import random
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import feistel_check as fc  # noqa: E402


def chain_record(n, p, seed):
    rng = random.Random(seed)
    equations = []
    for i in range(n):
        terms = [((i, d), rng.randrange(1, p)) for d in range(4)]
        terms += [((j, 1), rng.randrange(1, p)) for j in (i - 1, i + 1) if 0 <= j < n]
        equations.append([dict(exponents=[d if k == v else 0 for k in range(n)], coefficient=[str(c)])
                          for (v, d), c in terms])
    return dict(id=f'chain-{n}', variables=[f'x{i + 1}' for i in range(n)], order='grevlex',
                field=dict(characteristic=str(p), extension_degree=1, defining_polynomial=[]), equations=equations)


def evaluate(polynomial, point, p):
    """A {exponents: coefficient} or record-equation polynomial at `point`."""
    if isinstance(polynomial, dict):
        polynomial = [dict(exponents=e, coefficient=[c]) for e, c in polynomial.items()]
    total = 0
    for term in polynomial:
        value = int(term['coefficient'][0])
        for x, e in zip(point, term['exponents']):
            value = value * pow(x, e, p) % p
        total = (total + value) % p
    return total


class FeistelCheck(unittest.TestCase):
    def test_multiply_is_the_schoolbook_product(self):
        # The Kronecker product equals the coefficient-by-coefficient product at a 64-bit modulus.
        p, rng = 2 ** 64 - 59, random.Random(1)
        a, b = [rng.randrange(p) for _ in range(40)], [rng.randrange(p) for _ in range(23)]
        want = [0] * 62
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                want[i + j] = (want[i + j] + x * y) % p
        self.assertEqual(fc.multiply(a, b, p), want)

    def test_basis_has_the_shape_and_degree(self):
        # The basis is x_i - g_i(x_n) for i < n and one eliminant of degree 3^n in x_n.
        basis, degree = fc.lex_basis(chain_record(3, 101, 2))
        self.assertEqual((len(basis), degree), (3, 27))
        self.assertEqual(max(e[2] for e in basis[0]), 27)
        for i, element in enumerate(basis[1:]):
            self.assertEqual(element[tuple(int(k == i) for k in range(3))], 1)
            self.assertTrue(all(e[2] < 27 for e in element))

    def test_basis_and_system_have_the_same_points(self):
        # Over a small field the basis vanishes exactly where the input system does.
        for seed in range(6):
            record, p = chain_record(3, 13, seed), 13
            basis, _ = fc.lex_basis(record)
            for point in itertools.product(range(p), repeat=3):
                on_system = all(evaluate(f, point, p) == 0 for f in record['equations'])
                on_basis = all(evaluate(g, point, p) == 0 for g in basis)
                self.assertEqual(on_system, on_basis, (seed, point))

    def test_input_reduces_to_zero_modulo_the_basis(self):
        # Each input equation, with x_i replaced by g_i, is a multiple of the eliminant.
        record, p, n = chain_record(4, 10007, 3), 10007, 4
        basis, degree = fc.lex_basis(record)
        eliminant = [basis[0].get((0, 0, 0, d), 0) for d in range(degree + 1)]
        g = [[-basis[i + 1].get((0, 0, 0, d), 0) % p for d in range(degree)] for i in range(n - 1)] + [[0, 1]]
        for equation in record['equations']:
            total = [0]
            for term in equation:
                product = [int(term['coefficient'][0])]
                for v, e in enumerate(term['exponents']):
                    for _ in range(e):
                        product = fc.multiply(product, g[v], p)
                total = fc.add(total, product, p)
            while len(total) > degree:                       # remainder modulo the monic-scaled eliminant
                lead, inverse = total.pop(), pow(eliminant[-1], -1, p)
                for d in range(degree):
                    k = len(total) - degree + d
                    total[k] = (total[k] - lead * inverse * eliminant[d]) % p
            self.assertFalse(any(total))

    def test_a_system_outside_the_chain_is_refused(self):
        # A term joining two variables, or a missing link, is not a chain and raises.
        record = chain_record(3, 101, 4)
        record['equations'][1].append(dict(exponents=[1, 1, 0], coefficient=['5']))
        with self.assertRaises(ValueError):
            fc.lex_basis(record)
        record = chain_record(3, 101, 4)
        record['equations'][0] = [t for t in record['equations'][0] if t['exponents'][1] == 0]
        with self.assertRaises(ValueError):
            fc.lex_basis(record)


if __name__ == '__main__':
    unittest.main()
