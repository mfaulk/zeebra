"""The interface against Sage's own answers, over one transport. Needs Sage, and a `zeebra` binary
or the `zeebra` Python package:

    ZEEBRA=target/release/zeebra sage -python bindings/sage/tests/sage_checks.py
    ZEEBRA_TRANSPORT=inprocess sage -python bindings/sage/tests/sage_checks.py
"""

import sys
import unittest
from pathlib import Path

from sage.all import GF, PolynomialRing, QQ
from sage.rings.ideal import Katsura

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import sage_zeebra as zeebra  # noqa: E402

M31 = 2**31 - 1
BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617


class Agreement(unittest.TestCase):
    def test_katsura_matches_singular(self):
        for n in (3, 5, 6):
            ring = PolynomialRing(GF(M31), n, "x", order="degrevlex")
            system = Katsura(ring, n)
            ours = zeebra.groebner_basis(system)
            # Both are the reduced basis, which is unique.
            theirs = system.groebner_basis("singular:std")
            self.assertEqual(set(ours), set(theirs), n)
            self.assertEqual(ring.ideal(list(ours)), system)

    def test_lex_matches_singular(self):
        ring = PolynomialRing(GF(M31), 4, "x", order="lex")
        system = Katsura(ring, 4)
        self.assertEqual(
            set(zeebra.groebner_basis(system)), set(system.groebner_basis("singular:std"))
        )

    def test_bn254_basis_reduces_the_generators_to_zero(self):
        ring = PolynomialRing(GF(BN254), "a, b, c, d", order="degrevlex")
        a, b, c, d = ring.gens()
        system = ring.ideal([a**2 + b * c - 3, b**2 - a * d + 1, c**2 + a * b - 2 * a + 5, d - a * b])
        basis = zeebra.groebner_basis(system)
        self.assertIs(basis.ring(), ring)
        for generator in system.gens():
            self.assertEqual(generator.reduce(list(basis)), 0)
        self.assertTrue(ring.ideal(list(basis)).basis_is_groebner())
        for element in basis:
            self.assertIn(element, system)

    def test_variety_and_eliminant(self):
        # Names the zeebra grammar does not accept: they never reach it.
        ring = PolynomialRing(GF(32003), "x0_1, y", order="degrevlex")
        x, y = ring.gens()
        system = ring.ideal([x**2 - 4, y - x - 1])
        points = zeebra.variety(system)
        self.assertEqual(
            {(p[x], p[y]) for p in points},
            {tuple(map(ring.base_ring(), point)) for point in ((2, 3), (-2, -1))},
        )
        self.assertEqual(zeebra.eliminant(system), (y - 3) * (y + 1))
        self.assertEqual(zeebra.variety(ring.ideal([ring.one()])), [])

    def test_degenerate_ideals(self):
        ring = PolynomialRing(GF(7), "x, y", order="degrevlex")
        self.assertEqual(list(zeebra.groebner_basis(ring.ideal([ring.zero()]))), [0])
        self.assertEqual(list(zeebra.groebner_basis(ring.ideal([ring.one()]))), [1])


class Refusals(unittest.TestCase):
    def test_an_unknown_transport_is_refused(self):
        ring = PolynomialRing(GF(7), "x, y", order="degrevlex")
        with self.assertRaises(ValueError):
            zeebra.groebner_basis(ring.ideal(list(ring.gens())), transport="carrier pigeon")

    def test_an_over_budget_run_says_so(self):
        ring = PolynomialRing(GF(M31), 9, "x", order="degrevlex")
        with self.assertRaises(zeebra.ZeebraBudgetExceeded):
            zeebra.groebner_basis(Katsura(ring, 9), time_limit=0.001)

    def test_unserved_rings_are_refused(self):
        for field in (QQ, GF(2**8, "a"), GF(2**255 - 19)):
            ring = PolynomialRing(field, "x, y", order="degrevlex")
            with self.subTest(str(field)), self.assertRaises(zeebra.ZeebraUnsupported):
                zeebra.groebner_basis(ring.ideal(list(ring.gens())))
        ring = PolynomialRing(GF(7), "x, y", order="deglex")
        with self.assertRaises(zeebra.ZeebraUnsupported):
            zeebra.groebner_basis(ring.ideal(list(ring.gens())))

    def test_a_positive_dimensional_variety_is_unsupported(self):
        ring = PolynomialRing(GF(7), "x, y", order="degrevlex")
        x, y = ring.gens()
        for system in (ring.ideal([x * y]), ring.ideal([ring.zero()])):
            with self.assertRaises(zeebra.ZeebraUnsupported):
                zeebra.variety(system)


if __name__ == "__main__":
    unittest.main()
