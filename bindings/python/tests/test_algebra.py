"""Field elements, univariate polynomials and matrices (#2361)."""

import random
from pathlib import Path

import pytest

import zeebra
from zeebra import GF, Matrix, Poly

M31 = 2**31 - 1
AGREEMENT = Path(__file__).resolve().parent / "agreement"
ALGEBRA_CASES = ["gf2", "gf13", "m31", "goldilocks", "bn254", "bls12-381"]
FIELDS = [2, 3, 13, 32003, M31, "Goldilocks", "BN254", "BLS12-381"]


def algebra_case(case):
    """`<case>.algebra` as `(field, arguments)`, and the answers the Rust API recorded."""
    field, *lines = (AGREEMENT / f"{case}.algebra").read_text().strip().split("\n")
    arguments = dict(line.split(": ", 1) for line in lines)
    answers = {}
    for line in (AGREEMENT / f"{case}.algebra.answer").read_text().rstrip("\n").split("\n"):
        name, _, value = line.partition(": ")
        answers[name] = value
    return GF(int(field)), arguments, answers


def integers(text):
    return [int(value) for value in text.split(",")] if text else []


def listed(values):
    """Elements as the answer files write a set of them: decimal, sorted as text."""
    return ",".join(sorted(str(int(value)) for value in values)) or "none"


def coefficients(polynomial):
    return ",".join(str(int(c)) for c in polynomial.coefficients()) or "0"


def flat(matrix):
    rows, columns = matrix.shape
    return f"{rows}x{columns}: " + ",".join(str(int(entry)) for entry in matrix.entries())


def matrix_of(field, text):
    shape, _, entries = text.partition(": ")
    rows, columns = map(int, shape.split("x"))
    entries = integers(entries)
    return Matrix(field, [entries[i * columns : (i + 1) * columns] for i in range(rows)])


def budgeted(function):
    """What the answer files write for a value the default budget does not reach."""
    try:
        return function()
    except zeebra.BudgetExceeded:
        return "budget"


@pytest.mark.parametrize("case", ALGEBRA_CASES)
def test_agrees_with_the_rust_api(case):
    """tests/python_agreement.rs holds the recorded answers to the Rust API, over the library's
    compile-time fields where the package below 2^31 uses the runtime one."""
    F, arguments, answers = algebra_case(case)
    a, b = F(int(arguments["a"])), F(int(arguments["b"]))
    exponent, degree = int(arguments["exponent"]), int(arguments["root"])

    assert str(a + b) == answers["add"]
    assert str(a - b) == answers["sub"]
    assert str(a * b) == answers["mul"]
    assert str(a / b) == answers["div"]
    assert str(-a) == answers["neg"]
    assert str(a.inverse()) == answers["inverse"]
    assert str(a**exponent) == answers["pow"]
    assert str(a.is_square()).lower() == answers["is_square"]
    root = a.sqrt()
    assert listed([] if root is None else {root, -root}) == answers["sqrt"]
    assert str(budgeted(a.multiplicative_order)) == answers["multiplicative_order"]
    assert str(budgeted(a.is_primitive)).lower() == answers["is_primitive"]
    assert str(budgeted(lambda: (a**exponent).log(a))) == answers["log"]
    assert budgeted(lambda: listed((a**degree).nth_roots(degree))) == answers["nth_roots"]

    f, g = Poly(F, integers(arguments["f"])), Poly(F, integers(arguments["g"]))
    points = integers(arguments["points"])
    assert coefficients(f + g) == answers["poly_add"]
    assert coefficients(f - g) == answers["poly_sub"]
    assert coefficients(f * g) == answers["poly_mul"]
    quotient, remainder = divmod(f, g)
    assert coefficients(quotient) == answers["poly_quotient"]
    assert coefficients(remainder) == answers["poly_remainder"]
    assert coefficients(f.gcd(g)) == answers["poly_gcd"]
    assert coefficients(f.lcm(g)) == answers["poly_lcm"]
    assert " | ".join(coefficients(part) for part in f.xgcd(g)) == answers["poly_xgcd"]
    factors = [f"{coefficients(factor)}^{m}" for factor, m in (f * g).factor()]
    assert "; ".join(sorted(factors)) == answers["poly_factor"]
    assert listed((f * g).roots()) == answers["poly_roots"]
    values = f(points)
    assert ",".join(str(value) for value in values) == answers["poly_evaluate"]
    assert [f(point) for point in points] == values
    through = Poly.interpolate(F, zip(points, values))
    assert coefficients(through) == answers["poly_interpolate"]
    assert str(f.is_irreducible()).lower() == answers["poly_is_irreducible"]
    assert str((f * g).is_squarefree()).lower() == answers["poly_is_squarefree"]
    assert str(f.resultant(g)) == answers["poly_resultant"]
    assert str(f.discriminant()) == answers["poly_discriminant"]
    try:
        inverse = coefficients(g.inverse_mod(f))
    except ZeroDivisionError:
        inverse = "none"
    assert inverse == answers["poly_inverse_mod"]
    assert coefficients(g.pow_mod(exponent, f)) == answers["poly_pow_mod"]
    assert coefficients(Poly.irreducible(F, f.degree())) == answers["poly_irreducible"]
    assert coefficients(Poly.cyclotomic(F, 12)) == answers["poly_cyclotomic"]

    M, rhs = matrix_of(F, arguments["matrix"]), matrix_of(F, arguments["rhs"])
    assert str(M.rank()) == answers["matrix_rank"]
    assert str(M.det()) == answers["matrix_det"]
    try:
        inverse = flat(M.inverse())
    except ZeroDivisionError:
        inverse = "singular"
    assert inverse == answers["matrix_inverse"]
    assert flat(M.kernel()) == answers["matrix_kernel"]
    assert flat(M.left_kernel()) == answers["matrix_left_kernel"]
    assert flat(M.row_space()) == answers["matrix_row_space"]
    assert flat(M.column_space()) == answers["matrix_column_space"]
    solution = M.solve(rhs)
    assert ("inconsistent" if solution is None else flat(solution)) == answers["matrix_solve"]
    assert coefficients(M.charpoly()) == answers["matrix_charpoly"]
    assert coefficients(M.minpoly()) == answers["matrix_minpoly"]
    assert listed(M.eigenvalues()) == answers["matrix_eigenvalues"]
    assert flat(M * M) == answers["matrix_square"]
    assert flat(M**5) == answers["matrix_pow"]
    assert flat(M + M * M) == answers["matrix_sum"]


def test_a_field_is_a_prime_or_a_name():
    F = GF(13)
    assert (F.characteristic, F.order) == (13, 13)
    assert F == GF(13) and F != GF(7) and len({F, GF(13), GF(F)}) == 1
    assert repr(F) == "GF(13)"
    bn = GF("BN254")
    assert bn.characteristic == zeebra.FIELDS["BN254"]
    assert bn == GF(zeebra.FIELDS["BN254"])
    assert repr(bn) == "GF('BN254')"
    for composite in (1, 0, -7, 15, 2**31 - 3):
        with pytest.raises(zeebra.InputError):
            GF(composite)
    with pytest.raises(zeebra.InputError):
        GF("BN255")
    # Primes past 2^31 - 1 that have no name: the next one, and a 64-bit one.
    for unserved in (2**31 + 11, 2**64 - 59):
        with pytest.raises(zeebra.UnsupportedError):
            GF(unserved)
    with pytest.raises(AttributeError):
        F.characteristic = 7


@pytest.mark.parametrize("field", FIELDS)
def test_field_axioms_on_random_elements(field):
    F = GF(field)
    p = F.characteristic
    rng = random.Random(2361)
    for _ in range(20):
        x, y, z = (rng.randrange(p) for _ in range(3))
        a, b, c = F(x), F(y), F(z)
        assert int(a + b) == (x + y) % p and int(a - b) == (x - y) % p
        assert int(a * b) == x * y % p and int(-a) == -x % p
        assert (a + b) * c == a * c + b * c
        if y:
            assert (a / b) * b == a and int(b.inverse()) == pow(y, -1, p)
            assert b**-3 == (b * b * b).inverse()
        exponent = rng.randrange(p * p)
        assert int(a**exponent) == pow(x, exponent, p)
        # Fermat.
        assert a**p == a
        square = a * a
        assert square.is_square() and square.sqrt() in (a, -a)
        assert a.is_square() == (x == 0 or p == 2 or pow(x, (p - 1) // 2, p) == 1)
        assert (a.sqrt() is None) == (not a.is_square())


def test_elements_mix_with_integers_and_not_with_other_fields():
    F = GF(13)
    a = F(5)
    assert (a + 10, 10 + a, a - 6, 6 - a, 3 * a, a * 3) == (2, 2, 12, 1, 2, 2)
    assert (a / 2, 1 / a, a**2, a**0, F(0) ** 0) == (9, 8, 12, 1, 1)
    assert a == 5 and a == 18 and a != 6 and a == F(18) and a != GF(7)(5)
    assert int(a) == 5 and str(a) == "5" and repr(a) == "GF(13)(5)" and hash(a) == hash(5)
    assert F(-1) == 12 and bool(a) and not F(13)
    # An element is an integer where one is wanted: as a coefficient of the solving functions.
    assert zeebra.solutions(["x"], 13, [[(1, (1,)), (a, (0,))]]) == [(8,)]
    for bad in (lambda: a + GF(7)(1), lambda: a * GF("BN254")(1), lambda: F(GF(7)(1))):
        with pytest.raises(zeebra.InputError):
            bad()
    for bad in (lambda: a / 0, lambda: F(0).inverse(), lambda: F(0) ** -1, lambda: 1 / F(13)):
        with pytest.raises(ZeroDivisionError):
            bad()
    with pytest.raises(TypeError):
        a + 1.5
    with pytest.raises(AttributeError):
        a.field = GF(7)


def test_orders_logarithms_and_roots():
    F = GF(13)
    assert [F(v).multiplicative_order() for v in (1, 12, 3, 5, 2)] == [1, 2, 3, 4, 12]
    assert F(2).is_primitive() and not F(3).is_primitive()
    generator = F.primitive_element()
    assert generator.is_primitive()
    assert (F(2) ** 7).log(2) == 7 and F(1).log(2) == 0
    # 3 generates the subgroup of order 3, which 2 is not in.
    assert F(2).log(3) is None and F(9).log(3) == 2 and F(0).log(2) is None
    assert F(8).nth_roots(3) == [2, 5, 6] and F(8).nth_root(3) in (2, 5, 6)
    assert F(2).nth_root(3) is None and F(2).nth_roots(3) == []
    assert F(0).nth_roots(5) == [0]
    with pytest.raises(zeebra.InputError):
        F(0).multiplicative_order()
    with pytest.raises(zeebra.InputError):
        F(4).nth_root(0)

    # Goldilocks: p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537 factors at once.
    G = GF("Goldilocks")
    g = G.primitive_element()
    assert g.multiplicative_order() == G.order - 1
    assert (g**123456789012345).log(g) == 123456789012345
    root_of_unity = g ** ((G.order - 1) // 2**32)
    assert root_of_unity.multiplicative_order() == 2**32
    with pytest.raises(zeebra.BudgetExceeded):
        G(1).nth_roots(2**32)
    assert len(G(1).nth_roots(2**10)) == 2**10

    # BN254: p - 1 factors under the default budget, so orders are exact. Its largest prime factor
    # has 93 bits, so a logarithm to a base whose order holds it is refused at once.
    B = GF("BN254")
    assert B(-1).multiplicative_order() == 2
    assert B(5).multiplicative_order() == B.order - 1 and B(5).is_primitive()
    assert B.primitive_element().is_primitive()
    two_adic = B(5) ** ((B.order - 1) // 2**28)
    assert two_adic.multiplicative_order() == 2**28
    assert (two_adic**1000003).log(two_adic) == 1000003
    with pytest.raises(zeebra.BudgetExceeded):
        B(7).log(5)


def random_poly(F, rng, degree):
    p = F.characteristic
    return Poly(F, [rng.randrange(p) for _ in range(degree)] + [rng.randrange(1, p)])


@pytest.mark.parametrize("field", FIELDS)
def test_polynomial_identities(field):
    F = GF(field)
    p = F.characteristic
    rng = random.Random(2361)
    x = F.x()
    for _ in range(5):
        f, g, h = (random_poly(F, rng, rng.randrange(1, 7)) for _ in range(3))
        assert (f + g) * h == f * h + g * h and f - f == 0 and -f + f == Poly(F)
        quotient, remainder = divmod(f * g + h, g)
        assert quotient * g + remainder == f * g + h and remainder.degree() < g.degree()
        assert (f * g) // g == f and (f * g) % g == 0
        d, u, v = (f * h).xgcd(g * h)
        assert d == (f * h).gcd(g * h) == u * f * h + v * g * h
        assert d % h == 0 and d.leading_coefficient() == 1
        assert f.lcm(g) * f.gcd(g) == f * g * (f * g).leading_coefficient().inverse()
        # A factorization multiplies back, and each factor is irreducible.
        product = f * g * g
        rebuilt = Poly(F, [product.leading_coefficient()])
        for factor, multiplicity in product.factor():
            assert factor.is_irreducible() and factor.leading_coefficient() == 1
            rebuilt *= factor**multiplicity
        assert rebuilt == product
        assert not product.is_squarefree() and product.discriminant() == 0
        # The roots are the points where the polynomial vanishes.
        zeros = sorted({rng.randrange(p) for _ in range(4)})
        with_zeros = f
        for zero in zeros:
            with_zeros *= x - zero
        found = with_zeros.roots()
        assert set(zeros) <= {int(r) for r in found} and found == sorted(found, key=int)
        assert all(with_zeros(r) == 0 for r in found)
        assert with_zeros(zeros) == [0] * len(zeros)
        assert (f.resultant(with_zeros // f) == 0) == any(f(zero) == 0 for zero in zeros)
        # Interpolation inverts evaluation at more points than the degree.
        points = sorted({rng.randrange(p) for _ in range(12)})[: f.degree() + 1]
        if len(points) == f.degree() + 1:
            assert Poly.interpolate(F, zip(points, f(points))) == f
        modulus = Poly.irreducible(F, 5)
        assert modulus.is_irreducible() and modulus.degree() == 5
        assert (f % modulus).inverse_mod(modulus) * f % modulus == 1
        assert f.pow_mod(11, modulus) == f**11 % modulus
        # The field of p^5 elements: Frobenius has order 5 on x.
        assert x.pow_mod(p**5, modulus) == x


def test_a_polynomial_is_built_read_and_printed():
    F = GF(13)
    x = F.x()
    f = 2 * x**3 - x + 14
    assert f == Poly(F, [1, 12, 0, 2]) == Poly(F, [1, -1, 0, 2, 0, 0]) and x == Poly.x(F)
    assert (str(f), repr(f)) == ("2*x^3 + 12*x + 1", "Poly(GF(13), [1, 12, 0, 2])")
    assert (str(Poly(F)), str(x**2 + x), str(Poly(F, [7]))) == ("0", "x^2 + x", "7")
    assert (f.degree(), Poly(F).degree(), Poly(F, [5]).degree()) == (3, -1, 0)
    assert f.coefficients() == [1, 12, 0, 2] and Poly(F).coefficients() == []
    assert (f[0], f[3], f[9], f.leading_coefficient()) == (1, 2, 0, 2)
    assert Poly(F).leading_coefficient() == 0 and not Poly(F) and f
    assert f == f + F(0) and Poly(F, [5]) == 5 == Poly(F, [5]) and f != 5
    assert len({f, Poly(F, [1, 12, 0, 2])}) == 1
    assert (f(2), f(F(2)), f([0, 1]), f([])) == (2, 2, [1, 2], [])
    assert (1 - x, 3 + x, F(2) * x, x * F(2)) == (
        Poly(F, [1, 12]),
        Poly(F, [3, 1]),
        Poly(F, [0, 2]),
        Poly(F, [0, 2]),
    )
    assert divmod(1, x) == (Poly(F), Poly(F, [1])) and x**0 == 1
    # Over GF(13), x^2 + 1 = (x - 5)(x + 5) and x^4 - 1 splits.
    assert (x**2 + 1).factor() == [(x + 5, 1), (x + 8, 1)]
    assert (x**4 - 1).roots() == [1, 5, 8, 12]
    assert ((x - 1) ** 3 * (x**2 + 2)).factor() == [(x + 12, 3), (x**2 + 2, 1)]
    assert Poly(F, [7]).factor() == [] and Poly(F, [7]).roots() == []
    assert not Poly(F, [7]).is_irreducible() and not Poly(F).is_irreducible()
    assert Poly(F).gcd(Poly(F)) == 0 and Poly(F).gcd(2 * x) == x
    assert Poly.cyclotomic(F, 6) == x**2 - x + 1
    assert Poly.interpolate(F, []) == 0
    assert Poly.interpolate(F, [(1, 1), (2, 4), (3, 9)]) == x**2
    assert (x + 1).inverse_mod(x**2 + 1) == 6 * x + 7


def test_a_polynomial_refuses_what_has_no_answer():
    F = GF(13)
    x = F.x()
    for bad in (Poly(F).factor, Poly(F).roots, lambda: Poly.irreducible(F, 0)):
        with pytest.raises(zeebra.InputError):
            bad()
    for bad in (lambda: Poly.interpolate(F, [(1, 2), (14, 3)]), lambda: x + GF(7).x()):
        with pytest.raises(zeebra.InputError):
            bad()
    for bad in (
        lambda: x // Poly(F),
        lambda: divmod(x, 0),
        lambda: (x + 1).inverse_mod(x**2 - 1),
        lambda: x.pow_mod(3, Poly(F)),
    ):
        with pytest.raises(ZeroDivisionError):
            bad()
    for bad in (lambda: x**-1, lambda: Poly.cyclotomic(F, 0), lambda: Poly.cyclotomic(F, 2**32)):
        with pytest.raises(zeebra.InputError):
            bad()
    for bad in (lambda: Poly(F, "x + 1"), lambda: x + "1", lambda: x.gcd([1, 2])):
        with pytest.raises(TypeError):
            bad()


def random_matrix(F, rng, rows, columns):
    p = F.characteristic
    return Matrix(F, [[rng.randrange(p) for _ in range(columns)] for _ in range(rows)])


@pytest.mark.parametrize("field", FIELDS)
def test_matrix_identities(field):
    F = GF(field)
    rng = random.Random(2361)
    identity = Matrix.identity(F, 4)
    for _ in range(4):
        A, B = random_matrix(F, rng, 4, 4), random_matrix(F, rng, 4, 4)
        assert (A * B).det() == A.det() * B.det() and A.transpose().det() == A.det()
        assert A * identity == A == identity * A and A + B - B == A and A**3 == A * A * A
        if A.det() != 0:
            assert A * A.inverse() == identity and A.rank() == 4 and A.kernel().shape == (0, 4)
        else:
            with pytest.raises(ZeroDivisionError):
                A.inverse()
        # Cayley-Hamilton, and the minimal polynomial divides the characteristic one.
        characteristic, minimal = A.charpoly(), A.minpoly()
        assert characteristic.degree() == 4 and characteristic % minimal == 0
        assert characteristic(0) == A.det()
        for polynomial in (characteristic, minimal):
            total, power = Matrix(F, [[0] * 4] * 4), identity
            for coefficient in polynomial.coefficients():
                total, power = total + coefficient * power, power * A
            assert total == Matrix(F, [[0] * 4] * 4)
        assert A.eigenvalues() == characteristic.roots()

        # A matrix of rank at most 2, 5 by 4: kernels, images and a consistent system.
        low = random_matrix(F, rng, 5, 2) * random_matrix(F, rng, 2, 4)
        rank = low.rank()
        kernel, cokernel = low.kernel(), low.left_kernel()
        assert kernel.shape == (4 - rank, 4) and cokernel.shape == (5 - rank, 5)
        assert low * kernel.transpose() == Matrix(F, [[0] * (4 - rank)] * 5)
        assert cokernel * low == Matrix(F, [[0] * 4] * (5 - rank))
        assert low.row_space().shape == (rank, 4) and low.column_space().shape == (rank, 5)
        assert low.row_space().rank() == rank == low.transpose().rank()
        v = [rng.randrange(F.characteristic) for _ in range(4)]
        b = low * v
        solution = low.solve(b)
        assert low * solution == b and len(solution) == 4
        many = low.solve(low * B)
        assert low * many == low * B and many.shape == (4, 4)


def test_a_matrix_is_built_read_and_printed():
    F = GF(13)
    M = Matrix(F, [[1, 2, 3], [4, 5, 6]])
    assert M.shape == (2, 3) and M[1, 2] == 6 and M.rows() == [[1, 2, 3], [4, 5, 6]]
    assert M.entries() == [1, 2, 3, 4, 5, 6]
    assert M.transpose() == Matrix(F, [[1, 4], [2, 5], [3, 6]])
    assert (repr(M), str(M)) == ("Matrix(GF(13), [[1, 2, 3], [4, 5, 6]])", "[1 2 3]\n[4 5 6]")
    assert str(Matrix(F, [[1, 12]])) == "[ 1 12]"
    assert M == Matrix(F, [[14, 2, 3], [4, 5, -7]]) and M != M.transpose()
    assert len({M, Matrix(F, M.rows())}) == 1
    assert 2 * M == M * 2 == M * F(2) == M + M and -M + M == Matrix(F, [[0] * 3] * 2)
    assert M * [1, 1, 1] == [6, 2] and (M @ M.transpose()) == Matrix(F, [[1, 6], [6, 12]])
    assert M.rank() == 2 and M.kernel() == Matrix(F, [[1, 11, 1]])
    assert M.left_kernel().shape == (0, 2)

    # The unique solution, one of several, and none.
    A = Matrix(F, [[2, 1], [1, 3]])
    assert A.det() == 5 and A.inverse() * A == Matrix.identity(F, 2)
    assert A.solve([3, 5]) == [6, 4] and A * [6, 4] == [3, 5]
    singular = Matrix(F, [[1, 2], [2, 4]])
    assert singular.solve([1, 2]) == [1, 0] and singular.solve([1, 3]) is None
    assert singular.solve(Matrix(F, [[1, 1], [2, 3]])) is None
    assert singular.det() == 0 and singular.kernel() == Matrix(F, [[1, 6]])
    # A Jordan block: the minimal polynomial is the characteristic one, and the identity's is not.
    x = F.x()
    jordan = Matrix(F, [[3, 1], [0, 3]])
    assert jordan.charpoly() == jordan.minpoly() == (x - 3) ** 2 and jordan.eigenvalues() == [3]
    assert Matrix.identity(F, 3).minpoly() == x - 1
    assert Matrix.identity(F, 3).charpoly() == (x - 1) ** 3
    rotation = Matrix(GF(7), [[0, -1], [1, 0]])
    assert rotation.eigenvalues() == [] and rotation**4 == Matrix.identity(GF(7), 2)

    empty = Matrix(F, [])
    assert empty.shape == (0, 0) and empty.rank() == 0 and empty.det() == 1
    assert empty.charpoly() == 1 and Matrix(F, [[], []]).shape == (2, 0)


def test_a_matrix_refuses_what_has_no_answer():
    F = GF(13)
    M = Matrix(F, [[1, 2, 3], [4, 5, 6]])
    square = Matrix(F, [[1, 2], [3, 4]])
    for bad in (
        lambda: Matrix(F, [[1, 2], [3]]),
        M.det,
        M.inverse,
        M.charpoly,
        M.minpoly,
        M.eigenvalues,
        lambda: M**2,
        lambda: M * M,
        lambda: M + square,
        lambda: M - square,
        lambda: M * [1, 2],
        lambda: M.solve([1, 2, 3]),
        lambda: M.solve(Matrix(F, [[1], [2], [3]])),
        lambda: square + Matrix(GF(7), [[1, 2], [3, 4]]),
        lambda: square**-1,
    ):
        with pytest.raises(zeebra.InputError):
            bad()
    for bad in (lambda: M + 1, lambda: M * "v", lambda: M[0], lambda: M.solve(5)):
        with pytest.raises(TypeError):
            bad()
    for bad in (lambda: M[2, 0], lambda: M[0, 3], lambda: M[-1, 0]):
        with pytest.raises(IndexError):
            bad()
    with pytest.raises(AttributeError):
        M.shape = (3, 2)


def test_one_prime_after_another():
    """The runtime prime changes under the objects, which carry residues and not field elements."""
    a, b = GF(13)(7), GF(M31)(7)
    f, g = GF(13).x() ** 2 + 1, GF(7).x() ** 2 + 1
    for _ in range(3):
        assert a * a == 10 and b * b == 49
        assert len(f.factor()) == 2 and len(g.factor()) == 1
        assert zeebra.solutions(["x"], 11, ["x^2 - 3"]) == [(5,), (6,)]
