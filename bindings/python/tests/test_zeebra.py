from concurrent.futures import ThreadPoolExecutor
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
