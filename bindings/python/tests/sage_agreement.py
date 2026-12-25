"""The ideal operations (#2360, #2384, #2389) and the field elements, univariate polynomials and
matrices (#2361) against Sage's own answers. Needs Sage, and the `zeebra` package built into its
Python:

    sage -python bindings/python/tests/sage_agreement.py

Each `agreement/<case>.ideal` and `agreement/<case>.algebra` is run, and a few systems and seeded
random cases written here. pytest does not collect this file, and nothing in it runs where Sage is
not installed.
"""

import random
import unittest
from fractions import Fraction
from pathlib import Path

from sage.all import GF, ZZ, PolynomialRing, PowerSeriesRing, cyclotomic_polynomial, matrix, vector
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


def quotient_dimension(ideal):
    """The dimension of the quotient by a zero-dimensional ideal, by counting its normal basis.
    `vector_space_dimension` passes a prime above 2^29 to Singular through its image in Q."""
    return len(ideal.normal_basis())


def minimal_polynomial(ideal, u):
    """Of multiplication by `u` on the quotient by `ideal`, from its matrix on the normal basis."""
    ring = ideal.ring()
    basis = list(ideal.normal_basis())
    index = {b: i for i, b in enumerate(basis)}
    operator = matrix(ring.base_ring(), len(basis), len(basis))
    for j, b in enumerate(basis):
        for coefficient, monomial in ideal.reduce(u * b):
            operator[index[monomial], j] = coefficient
    return operator.minimal_polynomial()


def decomposition_by_form(ideal):
    """`[(primary, prime)]` of a zero-dimensional ideal, by a linear form checked to separate.

    A form `u` is accepted only when, for each factor `g^e` of its minimal polynomial, the radical
    of `I + <g(u)>` has a quotient of dimension `deg g`, which makes that quotient the field
    `k[t]/g`. This is `tools/reference/2355-primary.sage`'s construction: the method the library
    uses, carried out with Sage's linear algebra and factorization, so a weaker check than
    Singular's. `agrees_with_singular` holds the two together where both run.
    """
    ring = ideal.ring()
    k = ring.base_ring()
    for _ in range(64):
        u = sum(k.random_element() * x for x in ring.gens())
        found = []
        for g, e in minimal_polynomial(ideal, u).factor():
            prime = radical(ideal + ring.ideal(g(u)))
            if quotient_dimension(prime) != g.degree():
                break
            found.append((ideal + ring.ideal(g(u) ** e), prime))
        else:
            return found
    raise ValueError("no linear form in general position")


def primary_decomposition(ideal):
    """`([(primary, prime)], oracle)` of a zero-dimensional Sage ideal, or of the unit ideal.

    Singular's `primdec.lib` is the reference below 2^29: `primdecSY` in characteristic below 13,
    where `primdecGTZ` warns that the characteristic is too small for it and does not return on
    some ideals over GF(2), and `primdecGTZ` from 13 on. Above 2^29 `primdec.lib` refuses the
    field (`ASSUME(0, hasFieldCoefficient(basering))`), GF(2^31 - 1) included, and the reference
    is `decomposition_by_form`.
    """
    if ideal.is_one():
        return [], "unit"
    p = ideal.ring().characteristic()
    if p >= 2**29:
        return decomposition_by_form(ideal), "form"
    algorithm = "sy" if p < 13 else "gtz"
    return ideal.complete_primary_decomposition(algorithm=algorithm), "singular-" + algorithm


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
        with self.subTest("primary_decomposition"):
            if I.is_one() or I.dimension() == 0:
                self.check_primary_decomposition(arguments, ideal, I)
            else:
                for function in (zeebra.primary_decomposition, zeebra.minimal_primes):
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

    def check_primary_decomposition(self, arguments, ideal, I):
        """The components and the minimal primes of the zero-dimensional or unit `I`."""
        ring = I.ring()
        theirs, oracle = primary_decomposition(I)
        ORACLES[oracle] = ORACLES.get(oracle, 0) + 1
        ours = zeebra.primary_decomposition(*arguments, text(ideal))
        self.assertEqual(len(ours), len(theirs))
        by_prime = {frozenset(P.groebner_basis()): (Q, P) for Q, P in theirs}
        for component in ours:
            Q, P = by_prime.pop(frozenset(lifted(ring, g) for g in component.prime))
            self.assert_basis_of(component.primary, Q)
            self.assert_basis_of(component.prime, P)
            self.assertEqual(component.multiplicity, quotient_dimension(Q))
            self.assertEqual(component.residue_degree, quotient_dimension(P))
        self.assertEqual(by_prime, {})
        # Whatever the oracle: the components intersect in the ideal, and are sorted.
        meet = ring.ideal(1)
        for component in ours:
            meet = meet.intersection(ring.ideal([lifted(ring, g) for g in component.primary]))
        self.assertEqual(meet, I)
        degrees = [component.residue_degree for component in ours]
        self.assertEqual(degrees, sorted(degrees))
        primes = zeebra.minimal_primes(*arguments, text(ideal))
        self.assertEqual(primes, [component.prime for component in ours])
        if oracle.startswith("singular"):
            # Singular's own list of the primes, by the other of its two routines where it runs.
            if oracle == "singular-gtz":
                listed = I.minimal_associated_primes()
            else:
                listed = I.associated_primes(algorithm="sy")
            self.assertEqual(
                {frozenset(P.groebner_basis()) for P in listed},
                {frozenset(lifted(ring, g) for g in prime) for prime in primes},
            )
            if ring.base_ring().order() > 1000:
                def pairs(found):
                    bases = [(Q.groebner_basis(), P.groebner_basis()) for Q, P in found]
                    return {(frozenset(Q), frozenset(P)) for Q, P in bases}

                self.assertEqual(pairs(decomposition_by_form(I)), pairs(theirs))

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


    def test_primary_decompositions(self):
        """Shapes of `tools/reference/2355-primary.sage`, over each kind of field the package
        serves: components that share a residue field, the rational points no linear form over a
        small field separates, repeated factors, and generators whose derivatives vanish."""
        fields = (2, 3, 5, 13, 32003, M31, 2**64 - 2**32 + 1, zeebra.FIELDS["BN254"])
        for p in fields:
            k = GF(p)
            t = PolynomialRing(k, "t").gen()
            g = t.parent().irreducible_element(2)
            ring = PolynomialRing(k, "x, y", order="degrevlex")
            x, y = ring.gens()
            ring3 = PolynomialRing(k, "x, y, z", order="degrevlex")
            u, v, w = ring3.gens()
            shapes = {
                "conjugate": [g(x) ** 2, g(y)],
                "conjugate in three": [g(u) ** 2, g(v), (w - u) * (w - v) ** 2],
                "triangular": [(x - 1) ** 2 * g(x) ** 2 * (x + 1), (y - 2 * x) ** 2 * (y - 1)],
                "product": [f * h for f in (x**2 - y, y**2 - 2) for h in (x - 1, y - x)],
            }
            if p <= 5:
                shapes["grid"] = [(x**p - x) ** 2, y**p - y]
                shapes["frobenius"] = [x**p - 2, (y**2 - x) ** p * (y - 1)]
            for name, generators in shapes.items():
                I = generators[0].parent().ideal(generators)
                self.assertEqual(I.dimension(), 0)
                with self.subTest(p=p, shape=name):
                    arguments = system(I.ring())
                    self.check_primary_decomposition(arguments, generators, I)
                    ours = zeebra.primary_decomposition(*arguments, text(generators))
                    split = zeebra.primary_decomposition(
                        *arguments, text(generators), max_form_draws=0
                    )
                    self.assertEqual(split, ours)

    @classmethod
    def tearDownClass(cls):
        print("primary decompositions by oracle:", dict(sorted(ORACLES.items())))


#: How many primary decompositions each reference answered.
ORACLES = {}

#: A small prime, GF(2) and GF(3), the largest runtime prime, a 64-bit prime, and two 4-limb ones.
ALGEBRA_FIELDS = (2, 3, 13, 32003, M31, "Goldilocks", "BN254", "BLS12-381")


class Algebra(unittest.TestCase):
    """`zeebra.GF`, `Poly` and `Matrix` against Sage's `GF(p)`, `GF(p)[x]` and matrices."""

    def fields(self):
        for field in ALGEBRA_FIELDS:
            ours = zeebra.GF(field)
            with self.subTest(field=field):
                yield ours, GF(ours.characteristic), random.Random(2361)

    def poly(self, ring, polynomial):
        """A polynomial the package returned, in the Sage ring."""
        return ring([int(c) for c in polynomial.coefficients()])

    def ours(self, field, polynomial):
        return zeebra.Poly(field, [int(c) for c in polynomial.list()])

    def rows(self, ours):
        return [[int(entry) for entry in row] for row in ours.rows()]

    def assert_row_space(self, ours, theirs):
        """`ours` is the reduced echelon basis of the Sage row module `theirs`."""
        columns = theirs.degree()
        basis = matrix(theirs.base_ring(), ours.shape[0], columns, self.rows(ours))
        self.assertEqual(ours.shape, (theirs.dimension(), columns))
        self.assertEqual(basis.row_module(), theirs)
        self.assertEqual(basis, theirs.basis_matrix().echelon_form())

    def test_elements(self):
        for F, K, rng in self.fields():
            p = F.characteristic
            order = p - 1
            for _ in range(12):
                x, y, e = rng.randrange(p), rng.randrange(1, p), rng.randrange(-p, p * p)
                a, b, s, t = F(x), F(y), K(x), K(y)
                self.assertEqual(int(a + b), int(s + t))
                self.assertEqual(int(a - b), int(s - t))
                self.assertEqual(int(a * b), int(s * t))
                self.assertEqual(int(a / b), int(s / t))
                self.assertEqual(int(-a), int(-s))
                self.assertEqual(int(b.inverse()), int(~t))
                self.assertEqual(int(b**e), int(t**e))
                self.assertEqual(a.is_square(), s.is_square())
                root = a.sqrt()
                self.assertEqual(root is None, not s.is_square())
                if root is not None:
                    self.assertEqual(K(int(root)) ** 2, s)
                self.assertEqual(b.multiplicative_order(), int(t.multiplicative_order()))
                self.assertEqual(b.is_primitive(), t.multiplicative_order() == order)
                for n in (2, 3, 5, 12):
                    theirs = sorted(int(r) for r in s.nth_root(n, all=True))
                    self.assertEqual([int(r) for r in a.nth_roots(n)], theirs)
                    one = a.nth_root(n)
                    self.assertEqual(one is None, not theirs)
                    if one is not None:
                        self.assertIn(int(one), theirs)
            generator = F.primitive_element()
            self.assertEqual(K(int(generator)).multiplicative_order(), order)

    def test_discrete_logarithms(self):
        """Where the largest prime factor of p - 1 is within the default budget."""
        for field in (13, 32003, M31, "Goldilocks"):
            F = zeebra.GF(field)
            K, rng = GF(F.characteristic), random.Random(2361)
            with self.subTest(field=field):
                for _ in range(8):
                    x, y = (rng.randrange(1, F.characteristic) for _ in range(2))
                    base, target = K(y), K(x)
                    ours = F(x).log(F(y))
                    # Sage's log is defined when the target is in the subgroup of the base.
                    inside = target ** base.multiplicative_order() == 1
                    self.assertEqual(ours is not None, inside)
                    if inside:
                        self.assertEqual(ours, int(target.log(base)))

    def test_polynomials(self):
        for F, K, rng in self.fields():
            p = F.characteristic
            R = PolynomialRing(K, "x")
            x = R.gen()

            def sample(degree):
                return R([rng.randrange(p) for _ in range(degree)] + [rng.randrange(1, p)])

            for _ in range(6):
                f, g, h = sample(rng.randrange(1, 7)), sample(rng.randrange(1, 5)), sample(2)
                # A repeated factor, a shared factor and some planted roots.
                planted = [K(rng.randrange(p)) for _ in range(2)]
                f = f * h**2 * (x - planted[0]) * (x - planted[1])
                g = g * h
                a, b = self.ours(F, f), self.ours(F, g)
                self.assertEqual(self.poly(R, a + b), f + g)
                self.assertEqual(self.poly(R, a - b), f - g)
                self.assertEqual(self.poly(R, a * b), f * g)
                self.assertEqual(self.poly(R, b**3), g**3)
                quotient, remainder = divmod(a, b)
                self.assertEqual((self.poly(R, quotient), self.poly(R, remainder)), f.quo_rem(g))
                self.assertEqual(self.poly(R, a.gcd(b)), f.gcd(g))
                self.assertEqual(self.poly(R, a.lcm(b)), f.lcm(g).monic())
                d, u, v = (self.poly(R, part) for part in a.xgcd(b))
                self.assertEqual((d, u * f + v * g), (f.gcd(g), f.gcd(g)))
                ours = [(self.poly(R, factor), m) for factor, m in a.factor()]
                self.assertEqual(sorted(ours), sorted(f.factor()))
                self.assertEqual(int(a.leading_coefficient()), int(f.factor().unit()))
                theirs = sorted(int(r) for r in f.roots(multiplicities=False))
                self.assertEqual([int(r) for r in a.roots()], theirs)
                points = [rng.randrange(p) for _ in range(5)]
                self.assertEqual([int(v) for v in a(points)], [int(f(t)) for t in points])
                self.assertEqual(int(a(points[0])), int(f(points[0])))
                for polynomial, sage in ((a, f), (b, g), (a // b, f // g)):
                    self.assertEqual(polynomial.is_irreducible(), sage.is_irreducible())
                    self.assertEqual(polynomial.is_squarefree(), sage.is_squarefree())
                    self.assertEqual(int(polynomial.discriminant()), int(sage.discriminant()))
                self.assertEqual(int(a.resultant(b)), int(f.resultant(g)))
                c = sample(4)
                self.assertEqual(int(self.ours(F, c).resultant(b)), int(c.resultant(g)))
                modulus = sample(5)
                e = rng.randrange(p**3)
                ours = self.ours(F, c).pow_mod(e, self.ours(F, modulus))
                self.assertEqual(self.poly(R, ours), pow(c, e, modulus))
                if c.gcd(modulus) == 1:
                    ours = self.ours(F, c).inverse_mod(self.ours(F, modulus))
                    self.assertEqual(self.poly(R, ours), c.inverse_mod(modulus))
                else:
                    with self.assertRaises(ZeroDivisionError):
                        self.ours(F, c).inverse_mod(self.ours(F, modulus))
                abscissae = sorted({rng.randrange(p) for _ in range(6)})
                data = [(t, rng.randrange(p)) for t in abscissae]
                ours = zeebra.Poly.interpolate(F, data)
                self.assertEqual(self.poly(R, ours), R.lagrange_polynomial(data))
            for degree in (1, 2, 3, 6):
                ours = self.poly(R, zeebra.Poly.irreducible(F, degree))
                self.assertTrue(ours.is_irreducible() and ours.is_monic())
                self.assertEqual(ours.degree(), degree)
                if p < 2**16:
                    least = R.irreducible_element(degree, algorithm="first_lexicographic")
                    self.assertEqual(ours, least)
            for n in (1, 2, 12, 15, 26, 105):
                ours = self.poly(R, zeebra.Poly.cyclotomic(F, n))
                self.assertEqual(ours, R(cyclotomic_polynomial(n)))

    def check_matrix(self, F, K, entries, right_hand_sides):
        A = matrix(K, entries)
        M = zeebra.Matrix(F, entries)
        R = PolynomialRing(K, "x")
        self.assertEqual(M.rank(), A.rank())
        self.assert_row_space(M.kernel(), A.right_kernel())
        self.assert_row_space(M.left_kernel(), A.left_kernel())
        self.assert_row_space(M.row_space(), A.row_module())
        self.assert_row_space(M.column_space(), A.column_module())
        self.assertEqual(self.rows(M.transpose()), [list(map(int, r)) for r in A.transpose()])
        for b in right_hand_sides:
            ours = M.solve(b)
            try:
                A.solve_right(vector(K, b))
                consistent = True
            except ValueError:
                consistent = False
            self.assertEqual(ours is not None, consistent)
            if consistent:
                self.assertEqual(A * vector(K, [int(v) for v in ours]), vector(K, b))
        if A.is_square():
            self.assertEqual(int(M.det()), int(A.det()))
            self.assertEqual(self.poly(R, M.charpoly()), A.charpoly())
            self.assertEqual(self.poly(R, M.minpoly()), A.minpoly())
            theirs = sorted({int(v) for v in A.eigenvalues(extend=False)})
            self.assertEqual([int(v) for v in M.eigenvalues()], theirs)
            self.assertEqual(self.rows(M * M), [list(map(int, r)) for r in A * A])
            self.assertEqual(self.rows(M**5 + M), [list(map(int, r)) for r in A**5 + A])
            if A.is_invertible():
                self.assertEqual(self.rows(M.inverse()), [list(map(int, r)) for r in ~A])
            else:
                with self.assertRaises(ZeroDivisionError):
                    M.inverse()

    def test_matrices(self):
        for F, K, rng in self.fields():
            p = F.characteristic

            def sample(rows, columns):
                return [[rng.randrange(p) for _ in range(columns)] for _ in range(rows)]

            def product(left, right):
                return [list(map(int, row)) for row in matrix(K, left) * matrix(K, right)]

            def column(entries):
                return sample(len(entries[0]), 1)

            cases = [sample(n, n) for n in (1, 2, 4, 6)]
            # Singular and rectangular ones of low rank, and a matrix with planted eigenvalues.
            cases += [product(sample(5, 2), sample(2, 5)), product(sample(6, 3), sample(3, 4))]
            cases += [product(sample(3, 2), sample(2, 6)), sample(3, 5), sample(5, 3)]
            change = matrix(K, sample(4, 4))
            if change.is_invertible():
                diagonal = matrix(K, 4, 4, lambda i, j: [3, 3, 7, 10][i] if i == j else 0)
                cases.append([list(map(int, r)) for r in change * diagonal * ~change])
            for entries in cases:
                inside = [int(v) for (v,) in product(entries, column(entries))]
                outside = [rng.randrange(p) for _ in entries]
                self.check_matrix(F, K, entries, [inside, outside])

    def test_the_recorded_cases(self):
        """The inputs `tests/python_agreement.rs` records the Rust API's answers on."""
        for path in sorted(AGREEMENT.glob("*.algebra")):
            field, *lines = path.read_text().strip().split("\n")
            values = dict(line.split(": ", 1) for line in lines)
            F, K = zeebra.GF(int(field)), GF(int(field))
            R = PolynomialRing(K, "x")
            with self.subTest(path.stem):
                f, g = (R([int(c) for c in values[name].split(",")]) for name in "fg")
                product = self.ours(F, f) * self.ours(F, g)
                ours = [(self.poly(R, h), m) for h, m in product.factor()]
                self.assertEqual(sorted(ours), sorted((f * g).factor()))
                a, e = int(values["a"]), int(values["exponent"])
                self.assertEqual(int(F(a) ** e), int(K(a) ** e))
                shape, _, entries = values["matrix"].partition(": ")
                rows, columns = map(int, shape.split("x"))
                entries = [int(v) for v in entries.split(",")]
                entries = [entries[i * columns : (i + 1) * columns] for i in range(rows)]
                _, _, rhs = values["rhs"].partition(": ")
                rhs = [int(v) for v in rhs.split(",")]
                self.check_matrix(F, K, entries, [rhs[0::2], rhs[1::2]])


if __name__ == "__main__":
    unittest.main()
