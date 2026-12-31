"""Gröbner bases of SymPy polynomials over a prime field (docs/guide/python.md, *SymPy*).

Installed with ``pip install 'zeebra[sympy]'``; ``import zeebra`` does not load it.
"""

import operator

try:
    from sympy import Expr, Poly, Symbol
    from sympy.polys.polyerrors import BasePolynomialError
except ImportError as error:
    raise ImportError("zeebra.sympy needs SymPy: pip install 'zeebra[sympy]'") from error

from . import InputError
from ._rings import PolynomialRing

__all__ = ["groebner"]

_ORDERS = ("grevlex", "lex")


def groebner(system, *gens, modulus, order="grevlex", **budgets):
    """The reduced Gröbner basis of ``system`` over ``GF(modulus)``, as a list of SymPy ``Poly``
    in ``gens``, by decreasing leading monomial as SymPy lists one. The zero ideal's is empty.

    ``system`` is a sequence of SymPy expressions with integer coefficients, integers, and
    ``Poly`` over ``ZZ`` or ``GF(modulus)``. ``gens`` are its symbols, greatest first, and
    ``order`` is ``"grevlex"`` or ``"lex"``. The budgets are those of the package's functions.
    """
    if not gens:
        raise InputError("name every generator: groebner(system, x, y, modulus=p)")
    for gen in gens:
        if not isinstance(gen, Symbol):
            raise InputError(f"a generator must be a SymPy Symbol, not {gen!r}")
    if len(set(gens)) != len(gens):
        raise InputError("a generator is given twice")
    if order not in _ORDERS:
        raise InputError(f"unknown order {order!r}; the orders are 'grevlex' and 'lex'")
    if isinstance(system, (str, Expr, Poly)):
        raise TypeError("the system is a sequence of polynomials, not one polynomial")
    modulus = operator.index(modulus)

    # Symbols are matched by position: two may share a name, and a name need not be an identifier.
    ring = PolynomialRing(modulus, [f"x{i}" for i in range(len(gens))], order)
    ideal = ring.ideal([_terms(f, gens, modulus) for f in system])
    basis = ideal.groebner_basis(**budgets)
    return [
        Poly.from_dict({e: c for c, e in g.terms()}, *gens, modulus=modulus)
        for g in reversed(basis)
    ]


def _terms(polynomial, gens, modulus):
    """A generator as ``(coefficient, exponents)`` terms in ``gens``."""
    if isinstance(polynomial, Poly):
        undeclared = [g for g in polynomial.gens if g not in gens]
        undeclared += polynomial.free_symbols_in_domain
        _reject_undeclared(polynomial, undeclared)
        domain = polynomial.domain
        if domain.is_FiniteField:
            if domain.characteristic() != modulus:
                raise InputError(
                    f"{polynomial} is over GF({domain.characteristic()}), not GF({modulus})"
                )
        elif not domain.is_ZZ:
            raise InputError(f"{polynomial} is over {domain}; the domain must be ZZ or GF({modulus})")
    else:
        polynomial = _from_expression(polynomial, gens)

    positions = [gens.index(g) for g in polynomial.gens]
    terms = []
    for monomial, coefficient in polynomial.terms():
        exponents = [0] * len(gens)
        for position, exponent in zip(positions, monomial):
            exponents[position] = exponent
        terms.append((int(coefficient), exponents))
    return terms


def _from_expression(expression, gens):
    if isinstance(expression, int) and not isinstance(expression, bool):
        return Poly(expression, *gens)
    if not isinstance(expression, Expr):
        raise InputError(f"{expression!r} is not a polynomial: give a SymPy expression or Poly")
    _reject_undeclared(expression, expression.free_symbols.difference(gens))
    try:
        polynomial = Poly(expression, *gens)
    except BasePolynomialError as error:
        raise InputError(f"{expression} is not a polynomial in {gens}: {error}") from None
    if not polynomial.domain.is_ZZ:
        raise InputError(f"the coefficients of {expression} must be integers")
    return polynomial


def _reject_undeclared(polynomial, undeclared):
    if undeclared:
        names = ", ".join(sorted(map(str, undeclared)))
        raise InputError(f"{polynomial} has undeclared generators: {names}")
