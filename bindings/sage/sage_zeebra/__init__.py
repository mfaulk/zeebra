"""Sage interface to Zeebra, through the `zeebra` command line (docs/guide/sage.md)."""

from . import cli
from .cli import (
    ZeebraBadInput,
    ZeebraBudgetExceeded,
    ZeebraError,
    ZeebraInternalError,
    ZeebraNotFound,
    ZeebraUnsupported,
)

__all__ = [
    "groebner_basis",
    "variety",
    "eliminant",
    "ZeebraError",
    "ZeebraNotFound",
    "ZeebraBadInput",
    "ZeebraUnsupported",
    "ZeebraBudgetExceeded",
    "ZeebraInternalError",
]


def _checked_ring(ideal):
    """The ideal's ring, if it is multivariate over a prime field."""
    from sage.rings.polynomial.multi_polynomial_ring_base import MPolynomialRing_base

    ring = ideal.ring()
    if not isinstance(ring, MPolynomialRing_base):
        raise ZeebraUnsupported(f"{ring} is not a multivariate polynomial ring")
    field = ring.base_ring()
    if not field.is_finite() or not field.is_field():
        raise ZeebraUnsupported(f"{field} is not a finite field")
    if field.order() != field.characteristic():
        raise ZeebraUnsupported(f"{field} is an extension field, which zeebra does not serve")
    return ring


def _run(task, ideal, options):
    """Run `task` on the nonzero generators, of which there must be at least one."""
    ring = ideal.ring()
    system = [
        [(int(c), tuple(map(int, e))) for e, c in g.dict().items()]
        for g in ideal.gens()
        if g
    ]
    return cli.run(task, ring.ngens(), int(ring.characteristic()), system, **options)


def _polynomials(output, ring):
    field = ring.base_ring()
    return [
        ring({exponents: field(c) for c, exponents in terms})
        for terms in cli.parse_polynomials(output, ring.ngens())
    ]


def groebner_basis(ideal, **options):
    """The reduced Gröbner basis under the ring's order, ``degrevlex`` or ``lex``.

    ``lex`` converts by FGLM and so needs a zero-dimensional ideal. The keyword arguments, here
    and on the other functions, are ``time_limit`` (seconds), ``threads`` and ``binary``.
    """
    from sage.rings.polynomial.multi_polynomial_sequence import PolynomialSequence

    ring = _checked_ring(ideal)
    tasks = {"degrevlex": "gb", "lex": "lex"}
    order = ring.term_order().name()
    if ring.ngens() > 1 and order not in tasks:
        raise ZeebraUnsupported(f"the term order {order} is not degrevlex or lex")
    if ideal.is_zero():
        basis = [ring.zero()]
    else:
        # In one variable every order is the same.
        output = _run(tasks.get(order, "gb"), ideal, options)
        basis = sorted(_polynomials(output, ring), reverse=True)
    return PolynomialSequence(ring, basis, immutable=True)


def variety(ideal, **options):
    """Every point over the base field, as dictionaries from generators to values."""
    ring = _checked_ring(ideal)
    if ideal.is_zero():
        raise ZeebraUnsupported("the zero ideal is positive-dimensional")
    field = ring.base_ring()
    points = cli.parse_points(_run("solutions", ideal, options), ring.ngens())
    return [dict(zip(ring.gens(), map(field, point))) for point in points]


def eliminant(ideal, **options):
    """The monic generator of the elimination ideal in the last variable, in the ideal's ring."""
    ring = _checked_ring(ideal)
    if ideal.is_zero():
        raise ZeebraUnsupported("the zero ideal is positive-dimensional")
    (polynomial,) = _polynomials(_run("eliminant", ideal, options), ring)
    return polynomial
