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


IDEAL_CASES = ["line-and-point", "unit", "gf2", "twisted-cubic", "goldilocks", "bn254-points"]


def ideal_case(case):
    """`<case>.ideal` as `(variables, field, arguments)`, and the answers the Rust API recorded."""
    names, field, *lines = (AGREEMENT / f"{case}.ideal").read_text().strip().split("\n")
    arguments = {}
    for line in lines:
        name, _, value = line.partition(": ")
        arguments[name] = value.split(", ")
    answers = {}
    for line in (AGREEMENT / f"{case}.answer").read_text().strip().split("\n"):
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

    def shown(basis):
        return ", ".join(sorted(render(g, variables) for g in basis))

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
    started, finished = Event(), Event()

    def solve():
        started.set()
        zeebra.groebner_basis(*katsura(8, M31), threads=1)
        finished.set()

    thread = Thread(target=solve)
    thread.start()
    started.wait()
    turns = 0
    while not finished.wait(0.001):
        turns += 1
    thread.join()
    assert turns > 5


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
