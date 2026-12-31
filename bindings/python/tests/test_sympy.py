"""The SymPy adapter (#2665), against ``sympy.groebner`` where that serves the same input."""

import subprocess
import sys

import pytest

import zeebra


def test_import_without_sympy():
    script = """
import sys
sys.modules['sympy'] = None  # an import of it now fails, installed or not
import zeebra
assert zeebra.solutions(["x"], 7, ["x - 3"]) == [(3,)]
try:
    import zeebra.sympy
except ImportError as error:
    assert "zeebra[sympy]" in str(error), error
else:
    raise AssertionError("zeebra.sympy imported without SymPy")
"""
    subprocess.run([sys.executable, "-c", script], check=True)


sympy = pytest.importorskip("sympy")

from sympy import GF, I, Poly, QQ, Rational, Symbol, ZZ, pi, sin, sqrt, symbols  # noqa: E402

from zeebra.sympy import groebner  # noqa: E402

x, y, z = symbols("x y z")
BN254 = zeebra.FIELDS["BN254"]


def test_the_guide_example():
    basis = groebner([x**2 + y**2 - 2, x - y], x, y, modulus=101, order="lex")
    assert all(isinstance(g, Poly) for g in basis)
    assert set(basis) == {Poly(x - y, x, y, modulus=101), Poly(y**2 - 1, x, y, modulus=101)}


SYSTEMS = {
    "circle": [x**2 + y**2 + z**2 - 1, x * y - z, x - y + 2 * z],
    "cyclic-3": [x + y + z, x * y + y * z + z * x, x * y * z - 1],
    "negative and large": [-5 * x**2 + 103 * y, -x * y - 1, z + 10**30],
    "unexpanded": [(x - y) * (x + y) - z, (x + 1) ** 2, y * (z - 3)],
    "positive-dimensional": [x * z - y**2, x**2 - y * z],
    "mixed inputs": [
        x**2 - y,
        Poly(y**2 - 3, y),
        Poly(z * x - 1, z, x, modulus=101),
        Poly(z**2 + x, x, y, z, domain=ZZ),
    ],
    "a zero generator": [0, x - y, Poly(0, x)],
    "unit": [x, x + 1],
    "constant": [5, x],
    "vanishes modulo p": [101 * x],
    "zero": [0],
}


@pytest.mark.parametrize("order", ["grevlex", "lex"])
@pytest.mark.parametrize("gens", [(x, y, z), (z, y, x)], ids=["xyz", "zyx"])
@pytest.mark.parametrize("name", SYSTEMS)
def test_agrees_with_sympy(name, gens, order):
    system = SYSTEMS[name]
    basis = groebner(system, *gens, modulus=101, order=order)
    # SymPy does not mix domains, so it is given expressions.
    expressions = [f.as_expr() if isinstance(f, Poly) else f for f in system]
    expected = sympy.groebner(expressions, *gens, modulus=101, order=order).polys
    assert set(basis) == set(expected)
    assert len(basis) == len(expected)
    for g in basis:
        assert g.gens == gens and g.get_modulus() == 101


def test_the_default_order_is_grevlex():
    system = [x**2 - y, x * y - z]
    assert groebner(system, x, y, z, modulus=7) == groebner(
        system, x, y, z, modulus=7, order="grevlex"
    )
    assert groebner(system, x, y, z, modulus=7) != groebner(
        system, x, y, z, modulus=7, order="lex"
    )


def test_symbols_survive_by_identity_not_by_name():
    real, plain, odd = Symbol("x", real=True), Symbol("x"), Symbol("a b^2*c")
    (f, g, h) = groebner([real - 1, plain - 2, odd - 3], real, plain, odd, modulus=7, order="lex")
    assert f.gens == (real, plain, odd)
    assert f.gens[0].is_real and f.gens[1].is_real is None
    assert [f, g, h] == [Poly(s - c, *f.gens, modulus=7) for s, c in zip(f.gens, (1, 2, 3))]


def test_a_wide_prime_and_a_symmetric_or_plain_domain():
    assert groebner([2 * x - 1], x, modulus=BN254) == [
        Poly(x - pow(2, -1, BN254), x, modulus=BN254)
    ]
    plain = Poly(x + 6, x, domain=GF(7, symmetric=False))
    assert groebner([plain], x, modulus=7) == [Poly(x - 1, x, modulus=7)]


@pytest.mark.parametrize(
    "system, message",
    [
        ([Poly(x, x, modulus=7)], "GF\\(7\\)"),
        ([x + z], "z"),
        ([Poly(x + z, x, z)], "z"),
        ([Poly(x + z, x)], "z"),
        ([x / 2], "coefficients"),
        ([Rational(1, 2)], "coefficients"),
        ([Poly(x, x, domain=QQ)], "QQ"),
        ([0.5 * x], "coefficients"),
        ([1.0 * x], "coefficients"),
        ([I * x], "coefficients"),
        ([sqrt(2) * x], "coefficients"),
        ([pi * x], "coefficients"),
        ([sympy.oo], "coefficients"),
        ([1 / x], "not a polynomial"),
        ([sin(x)], "not a polynomial"),
        ([Poly(sin(x) + 1)], "sin"),
        ([x ** y], "not a polynomial"),
        ([sympy.Eq(x, 1)], "not a polynomial"),
        (["x - 1"], "not a polynomial"),
        ([0.5], "not a polynomial"),
        ([True], "not a polynomial"),
        ([], "at least one"),
    ],
)
def test_rejected_generators(system, message):
    with pytest.raises(zeebra.InputError, match=message):
        groebner(system, x, y, modulus=101)


@pytest.mark.parametrize("system", ["x - 1", x - 1, Poly(x, x)])
def test_a_system_is_a_sequence(system):
    with pytest.raises(TypeError, match="sequence"):
        groebner(system, x, modulus=101)


@pytest.mark.parametrize(
    "gens, options, message",
    [
        ((), {"modulus": 7}, "generator"),
        ((x, x), {"modulus": 7}, "twice"),
        (("x",), {"modulus": 7}, "Symbol"),
        ((x**2,), {"modulus": 7}, "Symbol"),
        ((x,), {"modulus": 8}, "prime"),
        ((x,), {"modulus": 1}, "characteristic"),
        ((x,), {"modulus": 7, "order": "grlex"}, "order"),
        ((x,), {"modulus": 7, "threads": 0}, "threads"),
    ],
)
def test_rejected_arguments(gens, options, message):
    with pytest.raises(zeebra.InputError, match=message):
        groebner([x - 1], *gens, **options)


def test_the_modulus_is_required():
    with pytest.raises(TypeError, match="modulus"):
        groebner([x - 1], x)


def test_the_library_s_own_refusals_come_through():
    many = symbols("t:15")
    with pytest.raises(zeebra.UnsupportedError):
        groebner([many[0]], *many, modulus=101)
    with pytest.raises(zeebra.BudgetExceeded) as stopped:
        groebner(SYSTEMS["circle"], x, y, z, modulus=101, max_matrix_rows=1)
    assert stopped.value.limit == "max_matrix_rows"
