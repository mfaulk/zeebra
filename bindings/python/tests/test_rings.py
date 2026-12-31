"""The ring objects (#2396): `zeebra.PolynomialRing`, its elements and its ideals."""

import random
import threading
from pathlib import Path

import pytest
from test_zeebra import IDEAL_CASES, ideal_case, integers, optional, render

import zeebra
from zeebra import GF, PolynomialRing

AGREEMENT = Path(__file__).resolve().parent / "agreement"
BN254 = zeebra.FIELDS["BN254"]


def shown(ideal):
    """An ideal as the recorded answers write one: its reduced basis, sorted as text."""
    variables = ideal.ring.names
    return ", ".join(sorted(render(g.terms(), variables) for g in ideal.groebner_basis())) or "0"


@pytest.mark.parametrize("case", IDEAL_CASES)
def test_ideals_agree_with_the_rust_api(case):
    """The answers tests/python_agreement.rs records, which the string functions are held to."""
    variables, field, arguments, answers = ideal_case(case)
    R = PolynomialRing(field, variables)
    I, J = R.ideal(arguments["ideal"]), R.ideal(arguments["second"])
    by, polynomial = R(arguments["by"][0]), R(arguments["polynomial"][0])
    exponent = int(arguments["exponent"][0])

    def flag(name):
        return answers[name] == "true"

    assert shown(I.saturate(by)) == answers["saturate"]
    assert shown(I.quotient(by)) == answers["ideal_quotient"]
    assert shown(I.intersect(J)) == answers["intersect"]
    assert I.dimension() == I.krull_dimension() == optional(answers["krull_dimension"])
    assert I.classify() == answers["classify_ideal"]
    assert I.is_proper() == flag("is_proper")

    series = I.hilbert_series()
    assert str(series) == answers["hilbert_series"]
    assert series.numerator == integers(answers["hilbert_numerator"])
    assert series == zeebra.hilbert_series(variables, field, arguments["ideal"])
    affine = I.hilbert_series(affine=True)
    assert str(affine) == answers["affine_hilbert_series"]
    assert affine.values(8) == integers(answers["affine_hilbert_values"])

    assert (render(I.reduce(polynomial).terms(), variables) or "0") == answers["normal_form_by_basis"]
    assert I.is_groebner_basis() == flag("is_groebner_basis")
    assert R.ideal(I.groebner_basis() or [0]).is_groebner_basis()
    # The elimination ideal stays in the ring, with generators that hold none of the variables.
    kept = I.eliminate(arguments["eliminate"])
    assert shown(kept) == answers["eliminate"]
    assert I.contains(polynomial) == (polynomial in I) == flag("ideal_contains")
    assert I.radical_contains(by) == flag("radical_contains")
    assert I.is_subideal(J) == flag("is_subideal")
    assert I.equals(J) == (I == J) == flag("ideals_equal")
    assert (I != J) != flag("ideals_equal")
    assert shown(I + J) == answers["ideal_sum"]
    assert shown(I * J) == answers["ideal_product"]
    assert shown(I**exponent) == answers["ideal_power"]

    if answers["radical"] == "positive_dimensional":
        for method in (I.radical, I.is_radical, I.primary_decomposition, I.minimal_primes):
            with pytest.raises(zeebra.PositiveDimensionalError):
                method()
        return
    assert shown(I.radical()) == answers["radical"]
    assert I.is_radical() == flag("is_radical")
    components = I.primary_decomposition()
    rows = [f"{shown(c.primary)} | {shown(c.prime)} | {c[2]} | {c[3]}" for c in components]
    assert ("; ".join(rows) or "none") == answers["primary_decomposition"]
    primes = I.minimal_primes()
    assert ("; ".join(map(shown, primes)) or "none") == answers["minimal_primes"]
    assert all(p == c.prime for p, c in zip(primes, components))


def ring_case(case):
    names, characteristic, *lines = (AGREEMENT / f"{case}.ring").read_text().strip().split("\n")
    rows = dict(line.split(": ", 1) for line in lines)
    answers = (AGREEMENT / f"{case}.ring.answer").read_text().rstrip("\n").split("\n")
    field = GF(int(characteristic), modulus=[int(c) for c in rows["modulus"].split(",")])
    ring = PolynomialRing(field, names.split(","), rows["order"])
    return ring, rows, dict(line.split(": ", 1) for line in answers)


def test_ideals_over_an_extension_field_agree_with_the_rust_api():
    """The answers tests/runtime_ring.rs records from the library's PolynomialRing over GF(9)."""
    R, rows, answers = ring_case("gf9")
    assert R.field == GF(3, 2) and R.field.order == 9

    def basis(ideal):
        return ", ".join(sorted(map(str, ideal.groebner_basis()))) or "0"

    I, J = R.ideal(rows["ideal"].split(", ")), R.ideal(rows["second"].split(", "))
    by, polynomial = R(rows["by"]), R(rows["polynomial"])
    points = sorted("(" + ", ".join(map(str, point)) + ")" for point in I.solutions())
    assert basis(I) == answers["groebner_basis"]
    assert "; ".join(points) == answers["solutions"]
    assert str(I.reduce(polynomial)) == answers["reduce"]
    assert str(I.contains(polynomial)).lower() == answers["contains"]
    assert basis(I.saturate(by)) == answers["saturate"]
    assert basis(I.quotient(by)) == answers["quotient"]
    assert basis(I.intersect(J)) == answers["intersect"]
    assert basis(I.eliminate(rows["eliminate"].split(", "))) == answers["eliminate"]
    assert str(I.dimension()) == answers["dimension"]
    assert str(J.dimension()) == answers["second_dimension"]
    assert basis(I.radical()) == answers["radical"]
    assert str(I.hilbert_series()) == answers["hilbert_series"]

    # What follows from those: every generator vanishes at every point, and the derived questions.
    for point in I.solutions():
        assert not any(g(*point) for g in I.gens)
    assert I.one_solution() in I.solutions()
    assert not I.is_radical() and I.radical().is_radical()
    assert I.is_subideal(I.radical()) and not I.radical().is_subideal(I)
    assert I.radical_contains(I.radical().gens[0])
    assert I.classify() == "zero_dimensional" and J.classify() == "positive_dimensional"
    # The quotient has dimension 8 and six points, and the eliminant in z has degree 7.
    eliminant = I.eliminant()
    assert eliminant.degree() == 7 and eliminant in I and str(eliminant.leading_term()) == "z^7"
    assert not any(eliminant(*point) for point in I.solutions())
    assert [str(g.leading_term()) for g in I.lex_basis()][0].startswith("z^")
    with pytest.raises(zeebra.UnsupportedError, match="prime fields"):
        I.primary_decomposition()
    with pytest.raises(zeebra.UnsupportedError, match="prime fields"):
        I.minimal_primes()


def test_a_ring_names_its_field_variables_and_order():
    R = PolynomialRing(GF(101), ["x", "y"], order="lex")
    assert (R.field, R.names, R.order) == (GF(101), ("x", "y"), "lex")
    assert repr(R) == "PolynomialRing(GF(101), ['x', 'y'], order='lex')"
    same = PolynomialRing(101, "x, y", "lex")
    assert R == same and hash(R) == hash(same) and len({R, same}) == 1
    assert R != PolynomialRing(101, "x, y") and R != PolynomialRing(103, "x, y", "lex")
    assert R != PolynomialRing(101, "y, x", "lex") and R != 5
    assert PolynomialRing(7, "x").order == "grevlex"
    assert PolynomialRing(7, "x", "degrevlex").order == "grevlex"
    assert PolynomialRing(7, "x", "grlex").order == "deglex"
    assert PolynomialRing("BN254", "x, y").field.characteristic == BN254
    x, y = R.gens
    assert (str(x), str(y), x.ring) == ("x", "y", R) and x.ring is R
    assert R.zero == 0 and R.one == 1 and not R.zero and R.one
    with pytest.raises(AttributeError, match="immutable"):
        R.field = GF(7)

    for arguments, message in [
        ((7, ["x", "x"]), "named twice"),
        ((7, ["x"], "wat"), "unknown order"),
        ((7, ["2x"]), "2x"),
        ((7, []), "variable"),
        ((15, ["x"]), "not prime"),
    ]:
        with pytest.raises(zeebra.InputError, match=message):
            PolynomialRing(*arguments)
    # A prime is served to 14 variables and a wide field to 10.
    PolynomialRing(7, [f"x{i}" for i in range(14)])
    for field, width in [(7, 15), ("BN254", 11), (GF(2, 2), 11)]:
        with pytest.raises(zeebra.UnsupportedError):
            PolynomialRing(field, [f"x{i}" for i in range(width)])
    with pytest.raises(zeebra.InputError, match="generator"):
        R.generator


def test_elements_take_pythons_operators():
    R = PolynomialRing(GF(13), ["x", "y"])
    x, y = R.gens
    f = x**2 + 3 * x * y - 1
    assert str(f) == repr(f) == "x^2+3*x*y+12"
    assert f == R("x^2 + 3*x*y - 1") == R("x**2 + 3*x*y + 12") == R(f.terms()) == R(f)
    assert f.terms() == [(1, (2, 0)), (3, (1, 1)), (12, (0, 0))]
    assert (f.degree(), R.zero.degree(), R(5).degree()) == (2, -1, 0)
    assert (str(f.leading_term()), R.zero.leading_term()) == ("x^2", 0)
    assert (f + 1, 1 + f, f - f, 1 - x, -x, +x) == (R("x^2+3*x*y"), f + 1, 0, R("12*x+1"), 12 * x, x)
    assert (x + y) * (x - y) == x**2 - y**2 and x**0 == 1 and (x * 14) == x
    assert (2**70 * x) == (2**70 % 13) * x and (x - 2**70) == x - (2**70 % 13)
    assert f(2, 3) == (4 + 18 - 1) % 13 and int(f(2, 3)) == 8 and f("2", R(3)) == 8
    assert f.substitute("y", x) == 4 * x**2 - 1 and f.substitute("x", 0) == 12
    assert R(5).is_constant() and not x.is_constant()
    assert hash(R(5)) == hash(5) and hash(f) == hash(R(str(f))) and len({f, R(str(f)), x}) == 2
    assert (x == "x") is False and x != y and x != 1

    for operation in (lambda: x + "y", lambda: x + 1.5, lambda: x * None, lambda: x**-1):
        with pytest.raises((TypeError, OverflowError)):
            operation()
    with pytest.raises(zeebra.InputError):
        x**2 % 5 if False else pow(x, 2, 5)
    for operation, message in [
        (lambda: R("x + q"), "q"),
        (lambda: R(1.5), "not an element"),
        (lambda: int(x), "not a constant"),
        (lambda: f(1), "coordinate"),
        (lambda: f(x, 1), "not a constant"),
        (lambda: f.substitute("q", 1), "q"),
        (lambda: R([(1, (1, 2, 3))]), "exponents"),
        (lambda: R([(1, (-1, 0))]), "negative"),
    ]:
        with pytest.raises(zeebra.InputError, match=message):
            operation()
    # An element of another ring is not mixed in.
    other = PolynomialRing(GF(17), ["x", "y"]).gens[0]
    with pytest.raises(TypeError):
        x + other
    assert x != other
    with pytest.raises(zeebra.InputError):
        R(other)


def test_arithmetic_identities_on_random_elements():
    rng = random.Random(2396)
    for field in (2, 13, 2147483629, "Goldilocks", "BN254", GF(2, 8), GF(3, 5), GF(65521, 2)):
        R = PolynomialRing(field, ["x", "y", "z"])
        p = R.field.characteristic

        def element():
            coefficient = [rng.randrange(p) for _ in range(R.field.degree)]
            terms = []
            for _ in range(4):
                c = coefficient if R.field.degree > 1 else coefficient[0]
                terms.append((c, tuple(rng.randrange(3) for _ in R.names)))
                coefficient = [rng.randrange(p) for _ in coefficient]
            return sum((R([term]) for term in terms), R.zero)

        for _ in range(5):
            f, g, h = element(), element(), element()
            assert f + g == g + f and f * g == g * f
            assert (f + g) * h == f * h + g * h and (f * g) * h == f * (g * h)
            assert f - g == f + (-g) and f - f == 0 and f * 1 == f and f + 0 == f
            assert f**3 == f * f * f and R(str(f)) == f and R(f.terms()) == f
            assert p * f == 0
            point = [R(rng.randrange(p)) for _ in R.names]
            assert (f * g + h)(*point) == f(*point) * g(*point) + h(*point)


def test_an_extension_field_and_its_generator():
    K = GF(2, 2)
    assert (K.characteristic, K.degree, K.modulus, K.name, K.order) == (2, 2, (1, 1, 1), "a", 4)
    assert repr(K) == "GF(2, 2)" and K == GF(2, 2) == GF(2, modulus=[1, 1, 1]) == GF(K)
    assert hash(K) == hash(GF(2, 2)) and K != GF(2) and K != GF(2, 2, name="b")
    aes = GF(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])
    assert repr(aes) == "GF(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])" and aes != GF(2, 8)
    assert repr(GF(3, 2, name="b")) == "GF(3, 2, name='b')"
    assert GF(7) == GF(7, 1) and GF(7).degree == 1 and GF(7).modulus is None and GF(7).order == 7

    R = PolynomialRing(K, ["x", "y"], "lex")
    a, (x, y) = R.generator, R.gens
    f = (a + 1) * x * y + a * x + 3
    assert str(f) == "(a+1)*x*y+a*x+1"
    assert f.terms() == [((1, 1), (1, 1)), ((0, 1), (1, 0)), ((1, 0), (0, 0))]
    assert R(f.terms()) == f == R("(a+1)*x*y + a*x + 1") and (x + a) ** 2 == x**2 + a + 1
    assert a**2 == a + 1 and a**3 == 1 and int(a**3) == 1 and hash(a**3) == hash(1)
    with pytest.raises(zeebra.InputError, match="not a constant of the prime field"):
        int(a)
    b = PolynomialRing(GF(3, 2, name="b"), "x").generator
    assert str(b**2) == "b+1"

    # FIPS 197, section 4.2: {57} * {83} = {c1} in the AES field.
    S = PolynomialRing(aes, "x")
    byte = lambda value: S([([value >> i & 1 for i in range(8)], (0,))])  # noqa: E731
    assert byte(0x57) * byte(0x83) == byte(0xC1)

    # The prime field's ring embeds, and so does a Conway subfield's.
    over_gf2 = PolynomialRing(2, ["x", "y"], "lex")
    g = over_gf2("x*y + 1")
    assert R(g) == x * y + 1 and g + a == a + g == x * y + a + 1 and (g + a).ring is R
    assert g == R(g) and hash(g) == hash(R(g))
    big = PolynomialRing(GF(2, 4), ["x", "y"], "lex")
    assert big(a * x) == big.generator**5 * big.gens[0]
    with pytest.raises(zeebra.InputError, match="embed|map"):
        PolynomialRing(GF(2, 3), ["x", "y"], "lex")(a * x)

    for arguments, error, message in [
        ((2, 2, [1, 0, 1]), zeebra.InputError, "irreducible"),
        ((2, 3, [1, 1, 1]), zeebra.InputError, "degree"),
        ((2, 9), zeebra.InputError, "9"),
        ((15, 2), zeebra.InputError, "prime"),
        (("BN254", 2), zeebra.UnsupportedError, "not served"),
    ]:
        with pytest.raises(error, match=message):
            GF(*arguments)
    with pytest.raises(zeebra.InputError, match="named twice|generator"):
        PolynomialRing(K, ["a", "x"])
    for refused in (lambda: K(1), K.primitive_element):
        with pytest.raises(zeebra.UnsupportedError, match="prime fields"):
            refused()
    assert K.x() == zeebra.Poly(K, [0, 1])
    with pytest.raises(zeebra.UnsupportedError, match="prime fields"):
        zeebra.Matrix(K, [[1]])
    with pytest.raises(zeebra.UnsupportedError, match="prime fields"):
        zeebra.FieldElement(K, 1)


def test_an_ideal_is_its_generators():
    R = PolynomialRing(GF(101), "x, y", order="lex")
    x, y = R.gens
    I = R.ideal(x**2 + y**2 - 2, "x - y")
    assert I.ring is R and I.gens == (x**2 + y**2 - 2, x - y)
    assert repr(I) == f"Ideal(x^2+y^2+99, x+100*y) of {R!r}"
    assert R.ideal([x, y]) == R.ideal(x, y) == Ideal_of(R, "x", "y")
    assert [str(g) for g in I.groebner_basis()] == ["y^2+100", "x+100*y"]
    assert [tuple(map(int, p)) for p in I.solutions()] == [(1, 1), (100, 100)]
    assert I.one_solution() == (1, 1) and R.ideal(x**2 - 2, y).one_solution() is None
    assert R.ideal(y**2 - 2, x).solutions() == []
    assert str(I.eliminant()) == "y^2+100" and I.eliminate(x).gens == (y**2 - 1,)
    assert R.ideal(1).dimension() is None and R.ideal(0).dimension() == 2
    assert R.ideal(0).groebner_basis() == [] and R.ideal(0).eliminate("x") == R.ideal(0)
    assert I**0 == R.ideal(1) and I**1 == I and I + I == I
    assert I.lex_basis() == I.groebner_basis()
    grevlex = PolynomialRing(GF(101), "x, y")
    assert [str(g) for g in grevlex.ideal("x^2+y^2-2", "x-y").lex_basis()] == ["y^2+100", "x+100*y"]

    with pytest.raises(zeebra.InputError, match="at least one generator"):
        R.ideal()
    with pytest.raises(zeebra.InputError, match="different rings"):
        I + grevlex.ideal("x")
    with pytest.raises(zeebra.PositiveDimensionalError):
        R.ideal(x * y).solutions()
    with pytest.raises(zeebra.PositiveDimensionalError):
        R.ideal(x).eliminant()
    with pytest.raises(zeebra.InputError):
        I.eliminate("q")
    with pytest.raises(AttributeError, match="immutable"):
        I.gens = ()
    with pytest.raises(TypeError):
        hash(I)
    assert I != 5 and I != grevlex.ideal("x")


def Ideal_of(ring, *generators):
    return zeebra.Ideal(ring, generators)


def test_ideals_take_the_budgets():
    R = PolynomialRing(2147483629, "x, y, z")
    I = R.ideal("x^2*y + z^3 + 1", "y^3 + x*z + 2", "z^2*x + y^2*x + 3")
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        I.groebner_basis(max_matrix_rows=1)
    assert stopped.value.limit == "max_matrix_rows"
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        I.dimension(time_limit=1e-6)
    assert stopped.value.limit == "time_limit"
    for bad in ({"time_limit": -1}, {"threads": 0}, {"max_matrix_rows": 0}):
        with pytest.raises(zeebra.InputError):
            I.groebner_basis(**bad)
    with pytest.raises(TypeError):
        I.groebner_basis(max_wat=1)
    small = PolynomialRing(13, "x, y").ideal("x^2", "y^2")
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        small.radical(max_quotient_dimension=1)
    assert stopped.value.limit == "max_quotient_dimension"
    assert small.radical(threads=1, time_limit=60) == small.ring.ideal("x", "y")


def test_rings_over_different_fields_coexist():
    """No object holds a runtime field element: elements of rings over two primes and two
    extension fields are used alternately, and from threads at once."""
    fields = [GF(101), GF(103), GF(2, 2), GF(3, 2), GF("Goldilocks")]
    rings = [PolynomialRing(field, ["x", "y"], "lex") for field in fields]
    elements = [R("x^2 + y + 1") for R in rings]
    for _ in range(3):
        for R, f in zip(rings, elements):
            assert f * f == R("x^2 + y + 1") ** 2 and f.ring is R
    expected = [len(R.ideal(f, "x - y").solutions()) for R, f in zip(rings, elements)]
    # Over GF(4) the roots of x^2 + x + 1 are the generator and its conjugate; over GF(9) it
    # is (x - 1)^2.
    assert expected[2:4] == [2, 1] and all(count in (0, 2) for count in expected[:2])
    failures = []

    def work(R, f, count):
        try:
            for _ in range(20):
                assert len(R.ideal(f, "x - y").solutions()) == count
                assert (f + 1) * (f - 1) == f * f - 1
        except Exception as error:  # noqa: BLE001
            failures.append(error)

    threads = [threading.Thread(target=work, args=a) for a in zip(rings, elements, expected)]
    for thread in threads:
        thread.start()
    for thread in threads:
        thread.join()
    assert not failures


def test_the_string_functions_and_the_ring_objects_agree():
    variables, p = ["x", "y", "z"], 65521
    system = ["x^2 + y*z - 3", "y^2 - x*z + 1", "z^2 + x*y - 2*x + 5"]
    I = PolynomialRing(p, variables).ideal(system)
    assert [g.terms() for g in I.groebner_basis()] == zeebra.groebner_basis(variables, p, system)
    assert [g.terms() for g in I.lex_basis()] == zeebra.lex_basis(variables, p, system)
    assert I.eliminant().terms() == zeebra.eliminant(variables, p, system)
    points = [tuple(map(int, point)) for point in I.solutions()]
    assert points == zeebra.solutions(variables, p, system)
