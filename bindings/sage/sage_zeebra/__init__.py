"""Sage interface to Zeebra (docs/guide/sage.md).

Every function takes ``transport``: ``"subprocess"`` runs the `zeebra` binary, and ``"inprocess"``
calls the `zeebra` Python package. The default is ``$ZEEBRA_TRANSPORT``, else ``"subprocess"``.
"""

import os

from . import cli, inprocess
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


def _subprocess(task, width, *arguments, **options):
    output = cli.run(task, width, *arguments, **options)
    parse = cli.parse_points if task == "solutions" else cli.parse_polynomials
    return parse(output, width)


_TRANSPORTS = {"subprocess": _subprocess, "inprocess": inprocess.run}


def _run(task, ideal, options):
    """Run `task` on the nonzero generators, of which there must be at least one.

    The points of ``solutions``, else a list of polynomials, as `cli` represents them.
    """
    options = dict(options)
    transport = options.pop("transport", None) or os.environ.get("ZEEBRA_TRANSPORT") or "subprocess"
    if transport not in _TRANSPORTS:
        raise ValueError(f"unknown transport {transport!r}; choose from {sorted(_TRANSPORTS)}")
    ring = ideal.ring()
    system = [
        [(int(c), tuple(map(int, e))) for e, c in g.dict().items()]
        for g in ideal.gens()
        if g
    ]
    run = _TRANSPORTS[transport]
    return run(task, ring.ngens(), int(ring.characteristic()), system, **options)


def _polynomials(answer, ring):
    field = ring.base_ring()
    return [ring({exponents: field(c) for c, exponents in terms}) for terms in answer]


def groebner_basis(ideal, **options):
    """The reduced Gröbner basis under the ring's order, ``degrevlex`` or ``lex``.

    ``lex`` converts by FGLM and so needs a zero-dimensional ideal. The keyword arguments, here
    and on the other functions, are ``time_limit`` (seconds), ``threads``, ``transport`` and, for the
    subprocess, ``binary``.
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
        answer = _run(tasks.get(order, "gb"), ideal, options)
        basis = sorted(_polynomials(answer, ring), reverse=True)
    return PolynomialSequence(ring, basis, immutable=True)


def variety(ideal, **options):
    """Every point over the base field, as dictionaries from generators to values."""
    ring = _checked_ring(ideal)
    if ideal.is_zero():
        raise ZeebraUnsupported("the zero ideal is positive-dimensional")
    field = ring.base_ring()
    return [
        dict(zip(ring.gens(), map(field, point))) for point in _run("solutions", ideal, options)
    ]


def eliminant(ideal, **options):
    """The monic generator of the elimination ideal in the last variable, in the ideal's ring."""
    ring = _checked_ring(ideal)
    if ideal.is_zero():
        raise ZeebraUnsupported("the zero ideal is positive-dimensional")
    (polynomial,) = _polynomials(_run("eliminant", ideal, options), ring)
    return polynomial
