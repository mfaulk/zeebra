"""The ideal operations (#2360, #2384) against Sage's own answers. Needs Sage, and the `zeebra` package built into
its Python:

    sage -python bindings/python/tests/sage_agreement.py

Each `agreement/<case>.ideal` is run, and a few systems written here. pytest does not collect this
file, and nothing in it runs where Sage is not installed.
"""

import unittest
from fractions import Fraction
from pathlib import Path

from sage.all import GF, ZZ, PolynomialRing, PowerSeriesRing
from sage.rings.ideal import Cyclic, Katsura

import zeebra

AGREEMENT = Path(__file__).resolve().parent / "agreement"
M31 = 2**31 - 1


def case(name):
    """`<name>.ideal` as a Sage ring and the arguments of `check`, from its lines."""
    names, field, *lines = (AGREEMENT / f"{name}.ideal").read_text().strip().split("\n")
    ring = PolynomialRing(GF(int(field)), names.split(","), order="degrevlex")
    lines = dict(line.split(": ") for line in lines)
    ideal, (by,), second, (polynomial,), eliminated = (
        [ring(g) for g in lines[key].split(", ")]
        for key in ("ideal", "by", "second", "polynomial", "eliminate")
    )
    return ring, (ideal, by, second, polynomial, eliminated, int(lines["exponent"]))


def system(ring):
    """The first two arguments of every function."""
    return [str(x) for x in ring.gens()], int(ring.characteristic())


def text(polynomials):
    return [str(f) for f in polynomials]


def lifted(ring, polynomial):
    """A polynomial the package returned, in `ring`."""
    return ring({exponents: coefficient for coefficient, exponents in polynomial})


def leading_ideal(ideal):
    return ideal.ring().ideal([g.lm() for g in ideal.groebner_basis()])


def radical(ideal):
    """The radical of a Sage ideal, which Singular computes only below 2^29.

    Above that, and only for a zero-dimensional ideal, it is the ideal with the squarefree part of
    each variable's elimination polynomial adjoined (Seidenberg), from Sage's own elimination and
    univariate arithmetic.
    """
    ring = ideal.ring()
    if ring.characteristic() < 2**29 or ideal.is_one():
        return ideal.radical()
    variables = ring.gens()
    parts = []
    for x in variables:
        (eliminant,) = ideal.elimination_ideal([y for y in variables if y != x]).gens()
        parts.append(ring(eliminant.univariate_polynomial().radical()(x)))
    return ideal + ring.ideal(parts)


class Agreement(unittest.TestCase):
    def assert_basis_of(self, ours, theirs):
        """`ours` is the reduced Gröbner basis of the Sage ideal `theirs`."""
        ring = theirs.ring()
        ours = [lifted(ring, g) for g in ours]
        self.assertEqual(ring.ideal(ours or [ring.zero()]), theirs)
        # The reduced basis is unique.
        reduced = [g for g in theirs.groebner_basis() if g != 0]
        self.assertEqual(set(ours), set(reduced))

    def check(self, ring, ideal, by, second, polynomial, eliminated, exponent):
        arguments = system(ring)
        I, J = ring.ideal(ideal), ring.ideal(second)
        with self.subTest("saturate"):
            ours = zeebra.saturate(*arguments, text(ideal), str(by))
            self.assert_basis_of(ours, I.saturation(ring.ideal([by]))[0])
        with self.subTest("ideal_quotient"):
            ours = zeebra.ideal_quotient(*arguments, text(ideal), str(by))
            self.assert_basis_of(ours, I.quotient(ring.ideal([by])))
        with self.subTest("intersect"):
            ours = zeebra.intersect(*arguments, text(ideal), text(second))
            self.assert_basis_of(ours, I.intersection(J))
        with self.subTest("krull_dimension"):
            # Sage gives the unit ideal -1.
            theirs = None if I.is_one() else int(I.dimension())
            self.assertEqual(zeebra.krull_dimension(*arguments, text(ideal)), theirs)
            kinds = {None: "unit", 0: "zero_dimensional"}
            kind = kinds.get(theirs, "positive_dimensional")
            self.assertEqual(zeebra.classify_ideal(*arguments, text(ideal)), kind)
        with self.subTest("hilbert_series"):
            self.check_hilbert_series(zeebra.hilbert_series(*arguments, text(ideal)), I)
        with self.subTest("normal_form"):
            basis = zeebra.groebner_basis(*arguments, text(ideal))
            ours = zeebra.normal_form(*arguments, str(polynomial), basis)
            self.assertEqual(lifted(ring, ours), polynomial.reduce(I.groebner_basis()))
            for generator in ideal:
                self.assertEqual(zeebra.normal_form(*arguments, str(generator), basis), [])
        with self.subTest("is_groebner_basis"):
            for polynomials in (ideal, second, list(I.groebner_basis())):
                self.assertEqual(
                    zeebra.is_groebner_basis(*arguments, text(polynomials)),
                    ring.ideal(polynomials).basis_is_groebner(),
                )
        with self.subTest("eliminate"):
            names = text(eliminated)
            remaining, ours = zeebra.eliminate(*arguments, text(ideal), names)
            self.assertEqual(remaining, [name for name in arguments[0] if name not in names])
            # Sage answers in the whole ring, so each exponent goes back to its own variable.
            at = [arguments[0].index(name) for name in remaining]
            widened = [
                [(c, tuple(dict(zip(at, e)).get(i, 0) for i in range(ring.ngens()))) for c, e in g]
                for g in ours
            ]
            self.assert_basis_of(widened, I.elimination_ideal(eliminated) if eliminated else I)
        with self.subTest("membership"):
            candidates = [polynomial, by, by * polynomial, ideal[0] * by + ideal[-1]] + second
            for f in candidates:
                self.assertEqual(zeebra.ideal_contains(*arguments, text(ideal), str(f)), f in I)
                # f is in the radical exactly when saturating by it leaves the whole ring.
                theirs = I.saturation(ring.ideal([f]))[0].is_one()
                self.assertEqual(zeebra.radical_contains(*arguments, text(ideal), str(f)), theirs)
                if ring.characteristic() < 2**29:
                    self.assertEqual(theirs, f in I.radical())
            for first, other in ((ideal, second), (second, ideal), (list((I * J).gens()), ideal)):
                theirs = all(f in ring.ideal(other) for f in ring.ideal(first).gens())
                ours = zeebra.is_subideal(*arguments, text(first), text(other))
                self.assertEqual(ours, theirs)
            self.assertEqual(zeebra.ideals_equal(*arguments, text(ideal), text(second)), I == J)
            basis = text(I.groebner_basis()) or ["0"]
            self.assertTrue(zeebra.ideals_equal(*arguments, text(ideal), basis))
            self.assertEqual(zeebra.is_proper(*arguments, text(ideal)), not I.is_one())
        with self.subTest("arithmetic"):
            self.assert_basis_of(zeebra.ideal_sum(*arguments, text(ideal), text(second)), I + J)
            self.assert_basis_of(zeebra.ideal_product(*arguments, text(ideal), text(second)), I * J)
            self.assert_basis_of(zeebra.ideal_power(*arguments, text(ideal), exponent), I**exponent)
            self.assert_basis_of(zeebra.ideal_power(*arguments, text(ideal), 0), ring.ideal(1))
        with self.subTest("radical"):
            if I.is_one() or I.dimension() == 0:
                theirs = radical(I)
                self.assert_basis_of(zeebra.radical(*arguments, text(ideal)), theirs)
                self.assertEqual(zeebra.is_radical(*arguments, text(ideal)), theirs == I)
                self.assertTrue(zeebra.is_radical(*arguments, text(theirs.gens())))
            else:
                for function in (zeebra.radical, zeebra.is_radical):
                    with self.assertRaises(zeebra.PositiveDimensionalError):
                        function(*arguments, text(ideal))
        with self.subTest("affine_hilbert_series"):
            # The affine series is the series of the homogenization, which a basis under a degree
            # order generates when each element is homogenized.
            names = [str(x) for x in ring.gens()] + ["h_"]
            projective = PolynomialRing(ring.base_ring(), names, order="degrevlex")
            h = projective.gens()[-1]
            closure = projective.ideal([projective(g).homogenize(h) for g in I.groebner_basis()])
            ours = zeebra.hilbert_series(*arguments, text(ideal), affine=True)
            self.assertEqual(ours.variables, ring.ngens() + 1)
            self.check_hilbert_series(ours, closure)

    def check_hilbert_series(self, ours, ideal):
        """`ours` against the series of the leading ideal, which is the ideal's when homogeneous."""
        if ideal.is_one():
            self.assertEqual((ours.numerator, ours.dimension(), ours.degree()), ([0], None, 0))
            return
        graded = ideal if ideal.is_homogeneous() else leading_ideal(ideal)
        self.assertEqual(ours.numerator, [int(c) for c in graded.hilbert_numerator().list()])
        series = graded.hilbert_series()
        numerator, pole_order = ours.reduced()
        # Sage normalizes the denominator to a power of t - 1.
        sign = int(series.denominator()(0))
        self.assertEqual(numerator, [sign * int(c) for c in series.numerator().list()])
        self.assertEqual(pole_order, series.denominator().degree())
        self.assertEqual(ours.dimension(), int(ideal.dimension()))
        self.assertEqual(ours.degree(), sign * int(series.numerator()(1)))
        polynomial = graded.hilbert_polynomial()
        self.assertEqual(ours.hilbert_polynomial(), [Fraction(str(c)) for c in polynomial.list()])
        t = PowerSeriesRing(ZZ, "t", default_prec=9).gen()
        expansion = sum(c * t**j for j, c in enumerate(numerator)) / (1 - t) ** pole_order
        self.assertEqual(ours.values(8), [int(v) for v in expansion.padded_list(9)])
        regularity = ours.index_of_regularity()
        for degree in range(regularity, regularity + 4):
            self.assertEqual(ours.function(degree), int(polynomial(degree)))
        if regularity:
            self.assertNotEqual(ours.function(regularity - 1), int(polynomial(regularity - 1)))

    def test_the_recorded_cases(self):
        for name in sorted(path.stem for path in AGREEMENT.glob("*.ideal")):
            ring, arguments = case(name)
            with self.subTest(name):
                self.check(ring, *arguments)

    def test_katsura_and_cyclic(self):
        for p in (2, 101, M31):
            ring = PolynomialRing(GF(p), 4, "x", order="degrevlex")
            x = ring.gens()
            for ideal in (Katsura(ring, 4), Cyclic(ring, 4)):
                with self.subTest(p=p, ideal=str(ideal.gens()[0])):
                    self.check(
                        ring,
                        list(ideal.gens()),
                        x[0] * x[1] - x[2],
                        [x[0] ** 2 - x[1], x[2] * x[3]],
                        x[0] ** 3 * x[3] + x[1] ** 2 * x[2] ** 2 + 1,
                        [x[2], x[0]],
                        2,
                    )

    def test_a_homogeneous_ideal_with_embedded_components(self):
        ring = PolynomialRing(GF(32003), "x, y, z, w", order="degrevlex")
        x, y, z, w = ring.gens()
        self.check(
            ring,
            [x**2 * y - x * y * z, x * y**2 * w, x**3 * w - x * z**2 * w],
            x * y,
            [x * w, y**2 - z * w],
            x**4 * y + z**3 * w**2,
            [y, w],
            2,
        )

    def test_radicals_in_small_characteristic(self):
        """Where the derivative of a repeated factor vanishes, and where a p-th root is taken."""
        for p, generators in (
            (2, ["x^2 + 1", "y^2 + x", "z^2 + y*z"]),
            (3, ["x^3 - y", "y^3 - 1", "z^2 - x"]),
            (5, ["x^5 - 2", "y^2 - x*y", "z^10 + z^5"]),
            (M31, ["x^2 - 1", "(y - x)^2", "z^3*(z - 1)^2"]),
            (2**64 - 2**32 + 1, ["x^2 - 1", "(y - x)^2", "z^3*(z - 1)^2"]),
        ):
            ring = PolynomialRing(GF(p), "x, y, z", order="degrevlex")
            x, y, z = ring.gens()
            ideal = [ring(g) for g in generators]
            with self.subTest(p=p):
                self.check(ring, ideal, x - y, [x - 1, y * z], x * y - z, [y], 2)


if __name__ == "__main__":
    unittest.main()
