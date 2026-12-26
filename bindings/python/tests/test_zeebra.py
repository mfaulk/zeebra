from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from threading import Event, Thread

import pytest

import zeebra

M31 = 2**31 - 1
AGREEMENT = Path(__file__).resolve().parent / "agreement"


def katsura(n, p):
    """Katsura-n: n + 1 variables, 2^n points over the closure."""
    names = [f"x{i}" for i in range(n + 1)]

    def x(i):
        return names[abs(i)] if abs(i) <= n else None

    system = ["+".join([names[0]] + [f"2*{v}" for v in names[1:]]) + "-1"]
    for m in range(n):
        products = [f"{x(i)}*{x(m - i)}" for i in range(-n, n + 1) if x(m - i)]
        system.append("+".join(products) + f"-{x(m)}")
    return names, p, system


def evaluate(polynomial, point, p):
    total = 0
    for coefficient, exponents in polynomial:
        for value, e in zip(point, exponents):
            coefficient = coefficient * pow(value, e, p) % p
        total += coefficient
    return total % p


def render(polynomial, variables):
    """A polynomial as the Rust API prints it."""

    def term(coefficient, exponents):
        factors = [v if e == 1 else f"{v}^{e}" for v, e in zip(variables, exponents) if e]
        if coefficient != 1 or not factors:
            factors.insert(0, str(coefficient))
        return "*".join(factors)

    return "+".join(term(*t) for t in polynomial)


@pytest.mark.parametrize("case", ["quickstart", "bn254"])
def test_agrees_with_the_rust_api(case):
    """tests/python_agreement.rs holds the recorded answers to the Rust API."""
    arguments = zeebra.parse_msolve((AGREEMENT / f"{case}.ms").read_text())
    basis, points = (AGREEMENT / f"{case}.answer").read_text().strip().split("\n\n")
    ours = [render(g, arguments[0]) for g in zeebra.groebner_basis(*arguments)]
    assert sorted(ours) == basis.split("\n")
    points = sorted(tuple(map(int, line.split(","))) for line in points.split("\n"))
    assert zeebra.solutions(*arguments) == points
    assert zeebra.one_solution(*arguments) in points


IDEAL_CASES = [
    "line-and-point",
    "unit",
    "gf2",
    "fat-point",
    "twisted-cubic",
    "double-points",
    "goldilocks",
    "bn254-points",
    "conjugate-points",
    "goldilocks-points",
]


def ideal_case(case):
    """`<case>.ideal` as `(variables, field, arguments)`, and the answers the Rust API recorded."""
    names, field, *lines = (AGREEMENT / f"{case}.ideal").read_text().strip().split("\n")
    arguments = {}
    for line in lines:
        name, _, value = line.partition(": ")
        arguments[name] = value.split(", ")
    answers = {}
    # A row may end in an empty value, so only the newline is taken off.
    for line in (AGREEMENT / f"{case}.answer").read_text().rstrip("\n").split("\n"):
        name, _, value = line.partition(": ")
        answers[name] = value
    return names.split(","), int(field), arguments, answers


def integers(text):
    return [int(value) for value in text.split(",")]


def optional(text):
    return None if text == "none" else int(text)


@pytest.mark.parametrize("case", IDEAL_CASES)
def test_ideal_operations_agree_with_the_rust_api(case):
    """tests/python_agreement.rs holds the recorded answers to the Rust API."""
    variables, field, arguments, answers = ideal_case(case)
    ring = variables, field
    ideal, (by,), (polynomial,) = arguments["ideal"], arguments["by"], arguments["polynomial"]

    def shown(basis, variables=variables):
        return ", ".join(sorted(render(g, variables) for g in basis)) or "0"

    assert shown(zeebra.saturate(*ring, ideal, by)) == answers["saturate"]
    assert shown(zeebra.ideal_quotient(*ring, ideal, by)) == answers["ideal_quotient"]
    assert shown(zeebra.intersect(*ring, ideal, arguments["second"])) == answers["intersect"]
    assert zeebra.krull_dimension(*ring, ideal) == optional(answers["krull_dimension"])
    assert zeebra.classify_ideal(*ring, ideal) == answers["classify_ideal"]

    series = zeebra.hilbert_series(*ring, ideal)
    assert str(series) == answers["hilbert_series"]
    assert series.variables == len(variables)
    assert series.numerator == integers(answers["hilbert_numerator"])
    assert series.values(8) == integers(answers["hilbert_values"])
    assert [series.function(d) for d in range(9)] == series.values(8)
    numerator, pole_order = answers["hilbert_reduced"].split(" / ")
    assert series.reduced() == (integers(numerator), int(pole_order))
    assert series.dimension() == optional(answers["hilbert_dimension"])
    assert series.degree() == int(answers["hilbert_degree"])
    coefficients = [Fraction(c) for c in answers["hilbert_polynomial"].split(",") if c]
    assert series.hilbert_polynomial() == coefficients
    assert series.index_of_regularity() == int(answers["index_of_regularity"])

    def remainder(divisors):
        return render(zeebra.normal_form(*ring, polynomial, divisors), variables) or "0"

    assert remainder(ideal) == answers["normal_form"]
    basis = zeebra.groebner_basis(*ring, ideal)
    assert remainder(basis) == answers["normal_form_by_basis"]
    assert zeebra.is_groebner_basis(*ring, ideal) == (answers["is_groebner_basis"] == "true")
    assert zeebra.is_groebner_basis(*ring, basis)

    def flag(name):
        return answers[name] == "true"

    second, exponent = arguments["second"], int(arguments["exponent"][0])
    remaining, kept = zeebra.eliminate(*ring, ideal, arguments["eliminate"])
    assert remaining == [v for v in variables if v not in arguments["eliminate"]]
    assert shown(kept, remaining) == answers["eliminate"]
    assert zeebra.ideal_contains(*ring, ideal, polynomial) == flag("ideal_contains")
    assert zeebra.radical_contains(*ring, ideal, by) == flag("radical_contains")
    assert zeebra.is_subideal(*ring, ideal, second) == flag("is_subideal")
    assert zeebra.ideals_equal(*ring, ideal, second) == flag("ideals_equal")
    assert zeebra.is_proper(*ring, ideal) == flag("is_proper")
    assert shown(zeebra.ideal_sum(*ring, ideal, second)) == answers["ideal_sum"]
    assert shown(zeebra.ideal_product(*ring, ideal, second)) == answers["ideal_product"]
    assert shown(zeebra.ideal_power(*ring, ideal, exponent)) == answers["ideal_power"]
    if answers["radical"] == "positive_dimensional":
        assert answers["is_radical"] == "positive_dimensional"
        for function in (zeebra.radical, zeebra.is_radical):
            with pytest.raises(zeebra.PositiveDimensionalError):
                function(*ring, ideal)
    else:
        assert shown(zeebra.radical(*ring, ideal)) == answers["radical"]
        assert zeebra.is_radical(*ring, ideal) == flag("is_radical")

    if answers["primary_decomposition"] == "positive_dimensional":
        assert answers["minimal_primes"] == "positive_dimensional"
        for function in (zeebra.primary_decomposition, zeebra.minimal_primes):
            with pytest.raises(zeebra.PositiveDimensionalError):
                function(*ring, ideal)
    else:
        # In the library's order, which the draws do not change.
        components = zeebra.primary_decomposition(*ring, ideal)
        rows = [f"{shown(c.primary)} | {shown(c.prime)} | {c[2]} | {c[3]}" for c in components]
        assert ("; ".join(rows) or "none") == answers["primary_decomposition"]
        primes = zeebra.minimal_primes(*ring, ideal)
        assert ("; ".join(map(shown, primes)) or "none") == answers["minimal_primes"]
        assert primes == [c.prime for c in components]

    affine = zeebra.hilbert_series(*ring, ideal, affine=True)
    assert str(affine) == answers["affine_hilbert_series"]
    assert affine.numerator == integers(answers["affine_hilbert_numerator"])
    assert affine.variables == int(answers["affine_hilbert_variables"]) == len(variables) + 1
    assert affine.values(8) == integers(answers["affine_hilbert_values"])
    assert affine.dimension() == optional(answers["affine_hilbert_dimension"])
    assert affine.degree() == int(answers["affine_hilbert_degree"])
    coefficients = [Fraction(c) for c in answers["affine_hilbert_polynomial"].split(",") if c]
    assert affine.hilbert_polynomial() == coefficients


def test_elimination_returns_the_ring_that_remains():
    # The curve (t^2, t^3): its image is the cusp.
    ring = ["t", "x", "y"], 32003
    curve = ["x - t^2", "y - t^3"]
    assert zeebra.eliminate(*ring, curve, ["t"]) == (
        ["x", "y"],
        [[(1, (3, 0)), (32002, (0, 2))]],
    )
    # The variables that remain keep their order, whatever order the others are named in.
    remaining, basis = zeebra.eliminate(*ring, curve, ["y", "t"])
    assert (remaining, basis) == (["x"], [])
    assert zeebra.eliminate(*ring, curve, ["t", "y"]) == (remaining, basis)
    # Eliminating nothing is the Gröbner basis, and the answer is one the other functions take.
    assert zeebra.eliminate(*ring, curve, []) == (ring[0], zeebra.groebner_basis(*ring, curve))
    remaining, cusp = zeebra.eliminate(*ring, curve, ["t"])
    assert zeebra.krull_dimension(remaining, 32003, cusp) == 1
    # Eliminating everything leaves the constants: 1 for the unit ideal and nothing otherwise.
    assert zeebra.eliminate(*ring, curve, ["t", "x", "y"]) == ([], [])
    assert zeebra.eliminate(*ring, curve + ["t", "x - 1"], ["t", "x", "y"]) == ([], [[(1, ())]])
    # Over a wide field: y^2 - 2*y - 3, the eliminant in the ring of y alone.
    p = zeebra.FIELDS["BN254"]
    points = ["x", "y"], "BN254", ["x^2 - 4", "y - x - 1"]
    assert zeebra.eliminate(*points, ["x"]) == (["y"], [[(1, (2,)), (p - 2, (1,)), (p - 3, (0,))]])
    assert [(c, (0, e)) for c, (e,) in zeebra.eliminate(*points, ["x"])[1][0]] == zeebra.eliminant(
        *points
    )
    for eliminated in (["z"], ["t", "t"]):
        with pytest.raises(zeebra.InputError):
            zeebra.eliminate(*ring, curve, eliminated)
    with pytest.raises(TypeError):
        zeebra.eliminate(*ring, curve, "t")


def test_membership_and_the_arithmetic_of_ideals():
    ring = ["x", "y"], 32003
    ideal = ["x*y - 1", "y^2 - 1"]
    # x - y = y*(x*y - 1) - x*(y^2 - 1), which no generator's leading term shows.
    assert zeebra.ideal_contains(*ring, ideal, "x - y")
    assert not zeebra.ideal_contains(*ring, ideal, "x")
    assert zeebra.ideal_contains(*ring, ideal, [])
    # (x + y)^4 is in <x^2, y^3> and x + y is not.
    squares = ["x^2", "y^3"]
    assert zeebra.radical_contains(*ring, squares, "x + y")
    assert not zeebra.ideal_contains(*ring, squares, "x + y")
    assert zeebra.ideal_contains(*ring, squares, "x^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 + y^4")
    assert not zeebra.radical_contains(*ring, squares, "x + 1")
    assert zeebra.is_subideal(*ring, squares, ["x", "y"])
    assert not zeebra.is_subideal(*ring, ["x", "y"], squares)
    assert zeebra.ideals_equal(*ring, ideal, ["x - y", "y^2 - 1"])
    assert zeebra.ideals_equal(*ring, ideal, zeebra.groebner_basis(*ring, ideal))
    assert not zeebra.ideals_equal(*ring, ideal, squares)
    assert zeebra.is_proper(*ring, ideal)
    assert zeebra.is_proper(*ring, ["0"])
    assert not zeebra.is_proper(*ring, ideal + ["x"])

    x, y = [(1, (1, 0))], [(1, (0, 1))]
    assert zeebra.ideal_sum(*ring, ["x"], ["y"]) == [y, x]
    assert zeebra.ideal_product(*ring, ["x", "y"], ["x"]) == [[(1, (1, 1))], [(1, (2, 0))]]
    # The product is inside the intersection, which here is larger: it is <x>.
    assert zeebra.intersect(*ring, ["x", "y"], ["x"]) == [x]
    assert zeebra.ideal_power(*ring, ["x", "y"], 2) == [
        [(1, (0, 2))],
        [(1, (1, 1))],
        [(1, (2, 0))],
    ]
    assert zeebra.ideal_power(*ring, ideal, 1) == zeebra.groebner_basis(*ring, ideal)
    assert zeebra.ideal_power(*ring, ideal, 0) == [[(1, (0, 0))]]
    assert zeebra.ideal_power(*ring, ["0"], 0) == [[(1, (0, 0))]]
    assert zeebra.ideal_power(*ring, ["0"], 3) == []
    cube = zeebra.ideal_power(*ring, ideal, 3)
    square = zeebra.ideal_power(*ring, ideal, 2)
    assert zeebra.ideals_equal(*ring, cube, zeebra.ideal_product(*ring, square, ideal))
    assert zeebra.is_subideal(*ring, cube, square)
    for exponent in (-1, 2**32):
        with pytest.raises(zeebra.InputError):
            zeebra.ideal_power(*ring, ideal, exponent)
    with pytest.raises(TypeError):
        zeebra.ideal_power(*ring, ideal, 1.5)
    with pytest.raises(zeebra.InputError):
        zeebra.ideal_sum(*ring, ideal, [])
    with pytest.raises(TypeError):
        zeebra.is_subideal(*ring, ideal, "x")


def test_the_radical_of_a_zero_dimensional_ideal():
    # Over GF(2), x^2 + 1 = (x + 1)^2 has derivative zero, and y^2 + x = (y + 1)^2 on x = 1.
    ring = ["x", "y"], 2
    fat = ["x^2 + 1", "y^2 + x"]
    assert zeebra.radical(*ring, fat) == [[(1, (0, 1)), (1, (0, 0))], [(1, (1, 0)), (1, (0, 0))]]
    assert not zeebra.is_radical(*ring, fat)
    assert zeebra.is_radical(*ring, zeebra.radical(*ring, fat))
    # Two simple points, and then one of them doubled.
    ring = ["x", "y"], "Goldilocks"
    simple, doubled = ["x^2 - 1", "y - x"], ["x^2 - 1", "y^2 - 2*x*y + x^2"]
    assert zeebra.is_radical(*ring, simple)
    assert zeebra.radical(*ring, simple) == zeebra.groebner_basis(*ring, simple)
    assert not zeebra.is_radical(*ring, doubled)
    assert zeebra.radical(*ring, doubled) == zeebra.groebner_basis(*ring, simple)
    # The radical is what radical membership tests, and has one dimension for each point.
    assert zeebra.radical_contains(*ring, doubled, "y - x")
    assert not zeebra.ideal_contains(*ring, doubled, "y - x")
    assert zeebra.hilbert_series(*ring, doubled).degree() == 4
    assert zeebra.hilbert_series(*ring, zeebra.radical(*ring, doubled)).degree() == 2
    # The unit ideal is its own radical.
    assert zeebra.radical(*ring, ["1"]) == [[(1, (0, 0))]]
    assert zeebra.is_radical(*ring, ["x", "x - 1"])
    for system in (["x*y"], ["0"]):
        for function in (zeebra.radical, zeebra.is_radical):
            with pytest.raises(zeebra.PositiveDimensionalError):
                function(*ring, system)


def test_the_radical_takes_its_limits():
    ring = ["x", "y"], 101
    doubled = ["x^2 - 1", "y^2 - 2*x*y + x^2"]
    for function in (zeebra.radical, zeebra.is_radical):
        # Four dimensions: two points, each doubled.
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*ring, doubled, max_quotient_dimension=3)
        assert stopped.value.limit == "max_quotient_dimension"
        function(*ring, doubled, max_quotient_dimension=4)
        for name in ("max_workspace_bytes", "max_work_units"):
            with pytest.raises(zeebra.BudgetExceeded) as stopped:
                function(*ring, doubled, **{name: 1})
            assert stopped.value.limit == name
            with pytest.raises(zeebra.InputError):
                function(*ring, doubled, **{name: 0})
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*katsura(8, M31), max_matrix_rows=20)
        assert stopped.value.limit == "max_matrix_rows"
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*katsura(8, M31), time_limit=1e-4)
        assert stopped.value.limit == "time_limit"
    # 2^6 simple points: within the default of 128, and over a limit of 63.
    assert zeebra.is_radical(*katsura(6, 32003), threads=1)
    with pytest.raises(zeebra.BudgetExceeded):
        zeebra.is_radical(*katsura(6, 32003), max_quotient_dimension=63)
    # The other functions do not take the radical's limits.
    with pytest.raises(TypeError):
        zeebra.is_proper(*ring, doubled, max_quotient_dimension=4)


def test_the_primary_decomposition_of_a_zero_dimensional_ideal():
    # x = 0 with y = 0, four times over, and the two points x = 1, y = 1 and y = -1.
    ring = ["x", "y"], 32003
    ideal = ["x^3 - x^2", "y^2 - x"]
    x, y, one = (1, (1, 0)), (1, (0, 1)), (1, (0, 0))
    minus = (32002, (0, 0))
    components = zeebra.primary_decomposition(*ring, ideal)
    assert components == [
        ([[(1, (0, 2)), (32002, (1, 0))], [(1, (2, 0))]], [[y], [x]], 4, 1),
        ([[y, one], [x, minus]], [[y, one], [x, minus]], 1, 1),
        ([[y, minus], [x, minus]], [[y, minus], [x, minus]], 1, 1),
    ]
    origin = components[0]
    assert isinstance(origin, zeebra.PrimaryComponent)
    assert (origin.primary, origin.prime) == (origin[0], origin[1])
    assert (origin.multiplicity, origin.residue_degree) == (4, 1)
    assert zeebra.minimal_primes(*ring, ideal) == [c.prime for c in components]
    # The components intersect in the ideal, and the primes in its radical.
    meet = components[0].primary
    for component in components[1:]:
        meet = zeebra.intersect(*ring, meet, component.primary)
    assert meet == zeebra.groebner_basis(*ring, ideal)
    assert sum(c.multiplicity for c in components) == zeebra.hilbert_series(*ring, ideal).degree()
    for component in components:
        assert zeebra.radical(*ring, component.primary) == component.prime
        assert zeebra.primary_decomposition(*ring, component.prime) == [
            (component.prime, component.prime, component.residue_degree, component.residue_degree)
        ]
    # Over GF(2) no linear form separates the four points of the plane, each tripled here; the
    # answer is the same on every call, whatever was drawn.
    ring = ["x", "y"], 2
    grid = ["x^6 + x^5 + x^4 + x^3", "y^2 + y"]
    components = zeebra.primary_decomposition(*ring, grid)
    assert [(c.multiplicity, c.residue_degree) for c in components] == [(3, 1)] * 4
    for limits in ({}, {"max_form_draws": 0}, {"max_form_draws": 9, "threads": 1}):
        assert zeebra.primary_decomposition(*ring, grid, **limits) == components
        assert zeebra.minimal_primes(*ring, grid, **limits) == [c.prime for c in components]
    # A residue field of degree 2: x is a primitive cube root of one.
    ring = ["x", "y"], 2
    (cube,) = zeebra.primary_decomposition(*ring, ["x^4 + x^2 + 1", "y + x"])
    assert (cube.multiplicity, cube.residue_degree) == (4, 2)
    # The unit ideal has no component, and an ideal with infinitely many points is refused.
    for function in (zeebra.primary_decomposition, zeebra.minimal_primes):
        assert function(*ring, ["x", "x + 1"]) == []
        for system in (["x*y"], ["0"]):
            with pytest.raises(zeebra.PositiveDimensionalError):
                function(*ring, system)


def test_the_primary_decomposition_takes_its_limits():
    ring = ["x", "y"], 101
    doubled = ["x^2 - 1", "y^2 - 2*x*y + x^2"]
    for function in (zeebra.primary_decomposition, zeebra.minimal_primes):
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*ring, doubled, max_quotient_dimension=3)
        assert stopped.value.limit == "max_quotient_dimension"
        assert len(function(*ring, doubled, max_quotient_dimension=4)) == 2
        for name in ("max_workspace_bytes", "max_work_units"):
            with pytest.raises(zeebra.BudgetExceeded) as stopped:
                function(*ring, doubled, **{name: 1})
            assert stopped.value.limit == name
        for name in ("max_quotient_dimension", "max_workspace_bytes", "max_work_units"):
            with pytest.raises(zeebra.InputError):
                function(*ring, doubled, **{name: 0})
        for name in ("max_form_draws", "max_element_draws"):
            with pytest.raises(zeebra.InputError):
                function(*ring, doubled, **{name: -1})
            with pytest.raises(TypeError):
                function(*ring, doubled, **{name: 1.5})
        # Over GF(2), x and y are both primitive cube roots of one, y = x or y = x + 1, and no
        # variable tells the two primes apart: without a form, only a drawn element does.
        conjugate = ["x", "y"], 2, ["x^2 + x + 1", "y^2 + y + 1"]
        assert len(function(*conjugate, max_form_draws=0)) == 2
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*conjugate, max_form_draws=0, max_element_draws=0)
        assert stopped.value.limit == "max_element_draws"
        with pytest.raises(TypeError):
            function(*ring, doubled, seed=1)
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*katsura(8, M31), max_matrix_rows=20)
        assert stopped.value.limit == "max_matrix_rows"
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            function(*katsura(8, M31), time_limit=1e-4)
        assert stopped.value.limit == "time_limit"
    # The other functions do not take the draws.
    with pytest.raises(TypeError):
        zeebra.radical(*ring, doubled, max_form_draws=4)


def test_the_affine_hilbert_series_counts_up_to_a_degree():
    # Six points: y is a cube root of one and x a square root of y.
    ring = ["x", "y"], 32003
    points = ["x^2 - y", "y^3 - 1"]
    affine = zeebra.hilbert_series(*ring, points, affine=True)
    assert affine.variables == 3
    assert affine.values(4) == [1, 3, 5, 6, 6]
    assert affine.hilbert_polynomial() == [6]
    assert affine.degree() == 6
    # The affine dimension, 0, plus one.
    assert affine.dimension() == 1
    # It is the running sum of the series of the leading terms.
    graded = zeebra.hilbert_series(*ring, points)
    assert graded == zeebra.hilbert_series(*ring, points, affine=False)
    running = [sum(graded.values(4)[: d + 1]) for d in range(5)]
    assert affine.values(4) == running
    # A line in the plane: degree 1, and a Hilbert polynomial of degree 1.
    line = zeebra.hilbert_series(*ring, ["x - y - 1"], affine=True)
    assert (line.dimension(), line.degree(), line.hilbert_polynomial()) == (2, 1, [1, 1])
    assert zeebra.hilbert_series(*ring, ["1"], affine=True).dimension() is None
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        zeebra.hilbert_series(*katsura(8, M31), affine=True, time_limit=1e-4)
    assert stopped.value.limit == "time_limit"


def test_ideal_operations_on_one_system():
    # V(x*y, x^2 - x) is the line x = 0 and the point (1, 0).
    ring = ["x", "y"], 32003
    ideal = ["x*y", "x^2 - x"]
    assert zeebra.saturate(*ring, ideal, "x") == [[(1, (0, 1))], [(1, (1, 0)), (32002, (0, 0))]]
    # One division by x takes one power off; the saturation takes them all.
    assert zeebra.ideal_quotient(*ring, ["x^2*y"], "x") == [[(1, (1, 1))]]
    assert zeebra.saturate(*ring, ["x^2*y"], "x") == [[(1, (0, 1))]]
    assert zeebra.intersect(*ring, ["x"], ["y"]) == [[(1, (1, 1))]]
    assert zeebra.krull_dimension(*ring, ideal) == 1
    assert zeebra.krull_dimension(*ring, ["x", "y"]) == 0
    assert zeebra.krull_dimension(*ring, ["0"]) == 2
    assert zeebra.krull_dimension(*ring, ["x", "x - 1"]) is None
    assert zeebra.classify_ideal(*ring, ideal) == "positive_dimensional"
    assert zeebra.classify_ideal(*ring, ["x^2 - 1", "y - x"]) == "zero_dimensional"
    assert zeebra.classify_ideal(*ring, ["1"]) == "unit"
    assert zeebra.normal_form(*ring, "x^2*y + y + 3", ideal) == [(1, (0, 1)), (3, (0, 0))]
    assert zeebra.normal_form(*ring, "x^3 - x", ideal) == []
    assert not zeebra.is_groebner_basis(*ring, ["x*y - 1", "y^2 - 1"])
    assert zeebra.is_groebner_basis(*ring, ["x - y", "y^2 - 1"])


def test_a_hilbert_series_reads_like_the_rust_one():
    # The twisted cubic: a curve of degree 3 in projective space.
    cubic = ["x*z - y^2", "y*w - z^2", "x*w - y*z"]
    series = zeebra.hilbert_series(["x", "y", "z", "w"], 32003, cubic)
    assert isinstance(series, zeebra.HilbertSeries)
    assert str(series) == "(1 + 2*t) / (1 - t)^2"
    assert repr(series) == "HilbertSeries(numerator=[1, 0, -3, 2], variables=4)"
    assert series.reduced() == ([1, 2], 2)
    assert (series.dimension(), series.degree()) == (2, 3)
    assert series.hilbert_polynomial() == [1, 3]
    assert series.index_of_regularity() == 0
    assert series.values(3) == [1, 4, 7, 10]
    assert series.ideal_dimension(2) == 3
    assert series == zeebra.hilbert_series(["x", "y", "z", "w"], 7, cubic)
    assert series != zeebra.hilbert_series(["x", "y", "z", "w"], 7, cubic[:2])
    # Six points: the Hilbert polynomial is zero, and the degree counts them.
    points = zeebra.hilbert_series(["x", "y"], 32003, ["x^2 - y", "y^3 - 1"])
    assert (points.dimension(), points.degree(), points.hilbert_polynomial()) == (0, 6, [])
    assert zeebra.hilbert_series(["x"], 7, ["1"]).dimension() is None
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        series.values(10**7)
    assert stopped.value.limit is None
    with pytest.raises(zeebra.UnsupportedError):
        series.function(2**63)


def test_a_returned_polynomial_is_accepted_as_input():
    ring = ["x", "y", "z"], "BN254"
    system = ["x^2 + y*z - 3", "y^2 - x*z + 1", "z^2 + x*y - 2*x + 5"]
    basis = zeebra.groebner_basis(*ring, system)
    assert zeebra.groebner_basis(*ring, basis) == basis
    assert zeebra.is_groebner_basis(*ring, basis)
    assert not zeebra.is_groebner_basis(*ring, basis[1:])
    for generator in system:
        assert zeebra.normal_form(*ring, generator, basis) == []
    # Coefficients are taken modulo the field, as a string's are.
    assert zeebra.normal_form(["x"], 7, [(-1, (1,)), (9, (0,))], ["x^2"]) == [(6, (1,)), (2, (0,))]
    assert zeebra.normal_form(["x"], 7, [], ["x"]) == []
    with pytest.raises(zeebra.InputError):
        zeebra.normal_form(["x", "y"], 7, [(1, (1,))], ["x"])
    with pytest.raises(zeebra.InputError):
        zeebra.normal_form(["x"], 7, [(1, (-1,))], ["x"])


def test_a_saturation_is_the_stable_quotient():
    # I : g^∞ is where the chain I : g, (I : g) : g, ... stops.
    ring = ["x", "y", "z"], 101
    ideal, g = ["x^3*y - x^3*z", "x^2*y^2 - x^2", "y*z^2 - y"], "x"
    quotient = zeebra.groebner_basis(*ring, ideal)
    while True:
        following = zeebra.ideal_quotient(*ring, quotient, g)
        if following == quotient:
            break
        quotient = following
    assert zeebra.saturate(*ring, ideal, g) == quotient
    # I = (I : g^∞) ∩ (I + <g^k>) once k reaches the saturation exponent.
    assert zeebra.intersect(*ring, quotient, ideal + ["x^3"]) == zeebra.groebner_basis(*ring, ideal)


def test_ideal_operations_take_the_budgets():
    hard = katsura(8, M31)
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        zeebra.krull_dimension(*hard, time_limit=1e-4)
    assert stopped.value.limit == "time_limit"
    for name in ("max_matrix_rows", "max_matrix_columns", "max_live_nonzeros", "max_live_bytes"):
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            zeebra.saturate(*hard, "x0", **{name: 20})
        assert stopped.value.limit == name
        assert "20" in str(stopped.value)
    assert zeebra.classify_ideal(*katsura(4, M31), threads=1) == "zero_dimensional"
    with pytest.raises(TypeError):
        zeebra.normal_form(["x"], 7, "x", ["x"], time_limit=1)


def test_ideal_operations_refuse_what_they_do_not_serve():
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.krull_dimension(["x"], 2**255 - 19, ["x"])
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.saturate([f"x{i}" for i in range(15)], 7, ["x0"], "x1")
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.intersect([f"x{i}" for i in range(11)], "BN254", ["x0"], ["x1"])
    assert zeebra.saturate([f"x{i}" for i in range(14)], 7, ["x0*x1"], "x1") == [
        [(1, (1,) + (0,) * 13)]
    ]
    # The widest ring of each kind, and one variable more.
    for count, field in ((14, 7), (10, "BLS12-381")):
        names = [f"x{i}" for i in range(count)]
        assert zeebra.eliminate(names, field, ["x0 - x1", "x1^2"], names[1:]) == (
            ["x0"],
            [[(1, (2,))]],
        )
        assert zeebra.radical_contains(names, field, ["x0^2", "x1"], "x0")
        assert zeebra.radical(names, field, [f"{names[0]}^2"] + names[1:]) == [
            [(1, tuple(int(i == j) for j in range(count)))] for i in reversed(range(count))
        ]
        point = [[(1, tuple(int(i == j) for j in range(count)))] for i in reversed(range(count))]
        fat = [f"{names[0]}^2"] + names[1:]
        assert zeebra.minimal_primes(names, field, fat) == [point]
        (component,) = zeebra.primary_decomposition(names, field, fat)
        assert (component.prime, component.multiplicity, component.residue_degree) == (point, 2, 1)
        wider = names + ["y"]
        for refused in (
            lambda: zeebra.eliminate(wider, field, ["x0"], ["y"]),
            lambda: zeebra.ideal_contains(wider, field, ["x0"], "y"),
            lambda: zeebra.ideal_power(wider, field, ["x0"], 2),
            lambda: zeebra.is_radical(wider, field, wider),
            lambda: zeebra.primary_decomposition(wider, field, wider),
            lambda: zeebra.minimal_primes(wider, field, wider),
        ):
            with pytest.raises(zeebra.UnsupportedError):
                refused()
    # A 64-bit prime the solving tasks serve at fixed widths.
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.is_proper([f"x{i}" for i in range(4)], 2**64 - 59, ["x0"])
    for arguments in (
        (["x"], 15, ["x"], "x"),
        (["x"], 7, ["x"], ""),
        (["x"], 7, ["x"], "y"),
        (["x"], 7, [], "x"),
    ):
        with pytest.raises(zeebra.InputError):
            zeebra.saturate(*arguments)
    with pytest.raises(zeebra.InputError):
        zeebra.intersect(["x"], 7, ["x"], [])
    with pytest.raises(TypeError):
        zeebra.intersect(["x"], 7, ["x"], "x")


def test_every_task_on_one_system():
    system = (["x", "y"], 32003, ["x**2 - 4", "y - x - 1"])
    assert zeebra.groebner_basis(*system) == [
        [(1, (1, 0)), (32002, (0, 1)), (1, (0, 0))],
        [(1, (0, 2)), (32001, (0, 1)), (32000, (0, 0))],
    ]
    assert zeebra.lex_basis(*system) == [
        [(1, (0, 2)), (32001, (0, 1)), (32000, (0, 0))],
        [(1, (1, 0)), (32002, (0, 1)), (1, (0, 0))],
    ]
    assert zeebra.eliminant(*system) == [(1, (0, 2)), (32001, (0, 1)), (32000, (0, 0))]
    assert zeebra.solutions(*system) == [(2, 3), (32001, 32002)]
    assert zeebra.one_solution(["x"], 7, ["x^2 - 3"]) is None
    assert zeebra.solutions(["x"], 7, ["1"]) == []


@pytest.mark.parametrize("field", ["Goldilocks", "BN254", "BLS12-381"])
def test_named_fields(field):
    p = zeebra.FIELDS[field]
    assert zeebra.solutions(["x", "y"], field, ["x + 1", "y - 2"]) == [(p - 1, 2)]
    assert zeebra.solutions(["x"], p, [f"x - {p + 5}"]) == [(5,)]


def test_many_primes_in_one_process():
    """Each prime below 2^31 replaces the last one's modulus."""
    for p in (2, 3, 7, 101, 65521, 32003, M31, 7919, 101):
        assert zeebra.solutions(["x", "y"], p, ["x - 1", "x*y + 1"]) == [(1, p - 1)]


def test_concurrent_solves_over_different_primes():
    primes = [7919, 65521, 32003, M31, 104729] * 6
    expected = {p: zeebra.groebner_basis(*katsura(4, p), threads=1) for p in set(primes)}
    with ThreadPoolExecutor(8) as pool:
        found = pool.map(lambda p: zeebra.groebner_basis(*katsura(4, p), threads=2), primes)
        for p, basis in zip(primes, found):
            assert basis == expected[p]


def test_the_gil_is_released_during_a_solve():
    """While a solve runs in one thread, this one keeps taking turns. A solve that held the GIL
    would give it a turn or two however long it ran, so the solve is made longer until it lasts
    for several turns: on a fast machine katsura-8 is over in a few milliseconds."""

    def turns_during(n):
        started, finished = Event(), Event()

        def solve():
            started.set()
            zeebra.groebner_basis(*katsura(n, M31), threads=1)
            finished.set()

        thread = Thread(target=solve)
        thread.start()
        started.wait()
        turns = 0
        while not finished.wait(0.001):
            turns += 1
        thread.join()
        return turns

    assert any(turns_during(n) > 5 for n in (8, 9, 10))


def test_a_basis_vanishes_at_the_solutions():
    system = katsura(3, 32003)
    basis = zeebra.groebner_basis(*system)
    points = zeebra.solutions(*system)
    assert points
    assert all(evaluate(g, point, 32003) == 0 for g in basis for point in points)


def test_budgets_raise_and_name_the_limit():
    hard = katsura(8, M31)
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        zeebra.groebner_basis(*hard, time_limit=1e-4)
    assert stopped.value.limit == "time_limit"
    for name in ("max_matrix_rows", "max_matrix_columns", "max_live_nonzeros", "max_live_bytes"):
        with pytest.raises(zeebra.BudgetExceeded) as stopped:
            zeebra.groebner_basis(*hard, **{name: 20})
        assert stopped.value.limit == name
        assert "20" in str(stopped.value)


def test_unsupported_input():
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.solutions(["x"], 2**255 - 19, ["x"])
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.solutions(["x"], 2**61 - 1, ["x"])
    with pytest.raises(zeebra.UnsupportedError):
        zeebra.groebner_basis([f"x{i}" for i in range(15)], 7, ["x0"])
    with pytest.raises(zeebra.PositiveDimensionalError):
        zeebra.solutions(["x", "y"], 7, ["x*y"])


@pytest.mark.parametrize(
    "arguments",
    [
        (["x"], 15, ["x"]),
        (["x"], 1, ["x"]),
        (["x"], "GF(7)", ["x"]),
        (["x"], 7, []),
        (["x"], 7, [""]),
        (["x"], 7, ["x +"]),
        (["x"], 7, ["y"]),
        (["x", "x"], 7, ["x"]),
        ([], 7, ["1"]),
    ],
)
def test_bad_input(arguments):
    with pytest.raises(zeebra.InputError):
        zeebra.groebner_basis(*arguments)


def test_bad_arguments():
    for budget in ({"time_limit": 0}, {"time_limit": float("nan")}, {"threads": 0}):
        with pytest.raises(zeebra.InputError):
            zeebra.groebner_basis(["x"], 7, ["x"], **budget)
    with pytest.raises(TypeError):
        zeebra.groebner_basis(["x"], 7, ["x"], max_memory=1)
    with pytest.raises(TypeError):
        zeebra.groebner_basis("xy", 7, ["x"])
    for text in ("", "x\n0\nx\n", "x\n2^8/283\nx\n"):
        with pytest.raises(zeebra.InputError):
            zeebra.parse_msolve(text)
