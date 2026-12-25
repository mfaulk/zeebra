"""Gröbner bases and polynomial system solving over prime fields (docs/guide/python.md).

A system is ``(variables, field, generators)``: the variable names, greatest first; a prime, or one
of the names in :data:`FIELDS`; and the generators as strings such as ``"x^2 - 3*y + 1"``.

A polynomial comes back as a list of ``(coefficient, exponents)`` terms, leading term first, and a
point as a tuple of integers. Coefficients and coordinates are residues in ``[0, p)``. The zero
polynomial is the empty list. A polynomial in that form is accepted wherever a string is.

Every function that computes a basis takes the budgets as keyword arguments: ``time_limit``
(seconds), ``threads``, ``max_live_bytes``, ``max_live_nonzeros``, ``max_matrix_rows`` and
``max_matrix_columns``.
"""

import math
import operator

from . import _native
from ._native import HilbertSeries, __version__

__all__ = [
    "FIELDS",
    "groebner_basis",
    "lex_basis",
    "eliminant",
    "solutions",
    "one_solution",
    "saturate",
    "ideal_quotient",
    "intersect",
    "krull_dimension",
    "classify_ideal",
    "hilbert_series",
    "HilbertSeries",
    "normal_form",
    "is_groebner_basis",
    "parse_msolve",
    "ZeebraError",
    "InputError",
    "UnsupportedError",
    "PositiveDimensionalError",
    "BudgetExceeded",
    "InternalError",
    "__version__",
]

_MODULI = {name: int(modulus) for name, modulus in _native.FIELDS}

#: The fields that have a name, and their characteristics.
FIELDS = {
    "Goldilocks": _MODULI["Goldilocks"],
    "BN254": _MODULI["BN254 scalar field"],
    "BLS12-381": _MODULI["BLS12-381 scalar field"],
}


class ZeebraError(Exception):
    """A call that gave no answer."""


class InputError(ZeebraError, ValueError):
    """A malformed system, or a characteristic that is not prime."""


class UnsupportedError(ZeebraError):
    """The field is not served at this number of variables, or a Hilbert value does not fit the
    128-bit integers the engine counts in."""


class PositiveDimensionalError(UnsupportedError):
    """The ideal has infinitely many points over the algebraic closure, and the task needs finitely
    many."""


class BudgetExceeded(ZeebraError):
    """A budget stopped the computation. Says nothing about the ideal.

    ``limit`` is the keyword argument of the budget that ran out, or ``None`` for a limit
    that no keyword raises, such as one of the order conversion. The message carries the figures.
    """

    def __init__(self, message, limit=None):
        super().__init__(message)
        self.limit = limit


class InternalError(ZeebraError):
    """The engine failed. Please report it with the system."""


_ERRORS = {
    "input": InputError,
    "unsupported": UnsupportedError,
    "positive_dimensional": PositiveDimensionalError,
    "internal": InternalError,
}


def _positive(name, value):
    value = operator.index(value)
    if value <= 0:
        raise InputError(f"{name} must be positive, not {value}")
    return value


def _text(polynomial, variables, field):
    """A polynomial in the grammar: a string, or the terms a task returns."""
    if isinstance(polynomial, (list, tuple)):
        terms = []
        for coefficient, exponents in polynomial:
            if len(exponents) != len(variables):
                raise InputError(
                    f"a term has {len(exponents)} exponents for {len(variables)} variables"
                )
            factors = [str(operator.index(coefficient) % field)]
            for name, exponent in zip(variables, exponents):
                if _exponent(exponent):
                    factors.append(f"{name}^{_exponent(exponent)}")
            terms.append("*".join(factors))
        return "+".join(terms) or "0"
    # `**` is Python's and SymPy's spelling of the grammar's `^`.
    return str(polynomial).replace("**", "^")


def _exponent(value):
    value = operator.index(value)
    if value < 0:
        raise InputError(f"an exponent must not be negative, not {value}")
    return value


def _ring(variables, field):
    if isinstance(variables, str):
        raise TypeError("variables and generators are sequences of strings, not one string")
    variables = [str(v) for v in variables]
    if not variables:
        raise InputError("the system needs at least one variable")
    if len(set(variables)) != len(variables):
        raise InputError("a variable is declared twice")
    if isinstance(field, str):
        if field not in FIELDS:
            raise InputError(f"unknown field {field!r}; the named fields are {sorted(FIELDS)}")
        field = FIELDS[field]
    field = operator.index(field)
    if field < 2:
        raise InputError(f"{field} is not the characteristic of a finite field")
    return variables, field


def _generators(system, variables, field):
    if isinstance(system, str):
        raise TypeError("variables and generators are sequences of strings, not one string")
    system = [_text(g, variables, field) for g in system]
    if not system or not all(g.strip() for g in system):
        raise InputError("the system needs at least one generator, and none may be empty")
    return system


def _budgets(
    *,
    time_limit=None,
    threads=None,
    max_live_bytes=None,
    max_live_nonzeros=None,
    max_matrix_rows=None,
    max_matrix_columns=None,
):
    if time_limit is not None:
        time_limit = float(time_limit)
        if not (math.isfinite(time_limit) and time_limit > 0):
            raise InputError(f"time_limit must be positive seconds, not {time_limit}")
    budgets = {
        "max_live_bytes": max_live_bytes,
        "max_live_nonzeros": max_live_nonzeros,
        "max_matrix_rows": max_matrix_rows,
        "max_matrix_columns": max_matrix_columns,
    }
    budgets = [(name, _positive(name, v)) for name, v in budgets.items() if v is not None]
    threads = None if threads is None else _positive("threads", threads)
    return time_limit, threads, budgets


def _answer(outcome):
    if outcome["kind"] == "budget":
        raise BudgetExceeded(outcome["message"], outcome["limit"])
    if outcome["kind"] != "ok":
        raise _ERRORS[outcome["kind"]](outcome["message"])
    return outcome


def _run(task, variables, field, system, **budgets):
    variables, field = _ring(variables, field)
    system = _generators(system, variables, field)
    budgets = _budgets(**budgets)
    return variables, _answer(_native.solve(task, variables, str(field), system, *budgets))


def _operate(operation, variables, field, system, other=(), **budgets):
    """An ideal operation; ``other`` is its second argument, as polynomials."""
    variables, field = _ring(variables, field)
    system = _generators(system, variables, field)
    other = [_text(g, variables, field) for g in other]
    if not all(g.strip() for g in other):
        raise InputError("a polynomial is empty")
    budgets = _budgets(**budgets)
    outcome = _native.operate(operation, variables, str(field), system, other, *budgets)
    return variables, _answer(outcome)


def _polynomial(text, variables):
    if text == "0":
        return []
    index = {name: i for i, name in enumerate(variables)}
    terms = []
    for term in text.split("+"):
        coefficient, exponents = 1, [0] * len(variables)
        for factor in term.strip().split("*"):
            if factor.isdigit():
                coefficient = int(factor)
            else:
                name, _, exponent = factor.partition("^")
                exponents[index[name]] += int(exponent or 1)
        terms.append((coefficient, tuple(exponents)))
    return terms


def _grevlex(polynomial):
    exponents = polynomial[0][1]
    return sum(exponents), tuple(-e for e in reversed(exponents))


def groebner_basis(variables, field, system, **budgets):
    """The reduced Gröbner basis under grevlex, by increasing leading monomial."""
    variables, outcome = _run("groebner_basis", variables, field, system, **budgets)
    return sorted((_polynomial(g, variables) for g in outcome["basis"]), key=_grevlex)


def lex_basis(variables, field, system, **budgets):
    """The reduced lex basis of a zero-dimensional ideal, by increasing leading monomial."""
    variables, outcome = _run("lex_basis", variables, field, system, **budgets)
    return sorted((_polynomial(g, variables) for g in outcome["basis"]), key=lambda p: p[0][1])


def eliminant(variables, field, system, **budgets):
    """The monic polynomial in the last variable that generates the elimination ideal."""
    variables, outcome = _run("eliminant", variables, field, system, **budgets)
    return _polynomial(outcome["eliminant"], variables)


def solutions(variables, field, system, **budgets):
    """Every point over the prime field, in increasing order."""
    _, outcome = _run("solutions", variables, field, system, **budgets)
    return sorted(tuple(map(int, point)) for point in outcome["solutions"])


def one_solution(variables, field, system, **budgets):
    """One point over the prime field, or ``None`` if there is none."""
    _, outcome = _run("one_solution", variables, field, system, **budgets)
    points = outcome["solutions"]
    return tuple(map(int, points[0])) if points else None


def _basis(variables, outcome):
    return sorted((_polynomial(g, variables) for g in outcome["basis"]), key=_grevlex)


def saturate(variables, field, system, by, **budgets):
    """The saturation ``I : by^∞``, every ``f`` with ``by^k * f`` in the ideal for some ``k``, as
    its reduced grevlex basis. It removes the components on which ``by`` vanishes."""
    return _basis(*_operate("saturate", variables, field, system, [by], **budgets))


def ideal_quotient(variables, field, system, by, **budgets):
    """The quotient ``I : by``, every ``f`` with ``by * f`` in the ideal, as its reduced grevlex
    basis."""
    return _basis(*_operate("ideal_quotient", variables, field, system, [by], **budgets))


def intersect(variables, field, first, second, **budgets):
    """The intersection of the ideals ``first`` and ``second`` generate, as its reduced grevlex
    basis."""
    second = _generators(second, *_ring(variables, field))
    return _basis(*_operate("intersect", variables, field, first, second, **budgets))


def krull_dimension(variables, field, system, **budgets):
    """The Krull dimension of the quotient ring: 0 for finitely many points over the algebraic
    closure, the number of variables for the zero ideal, and ``None`` for the unit ideal."""
    return _operate("krull_dimension", variables, field, system, **budgets)[1]["value"]


def classify_ideal(variables, field, system, **budgets):
    """``"unit"``, ``"zero_dimensional"`` or ``"positive_dimensional"``."""
    return _operate("classify_ideal", variables, field, system, **budgets)[1]["value"]


def hilbert_series(variables, field, system, **budgets):
    """The :class:`HilbertSeries` of the quotient by the ideal's leading terms under grevlex.

    For a homogeneous ideal that is the Hilbert series of the quotient ring. For any other it
    counts, degree by degree, the standard monomials: the ring filtered by degree.
    """
    return _operate("hilbert_series", variables, field, system, **budgets)[1]["value"]


def normal_form(variables, field, polynomial, divisors):
    """The remainder of ``polynomial`` on division by ``divisors`` under grevlex.

    Against a Gröbner basis it is the unique representative of the polynomial modulo the ideal,
    and zero exactly for a member. The divisors are used as given: no basis is computed.
    """
    variables, outcome = _operate("normal_form", variables, field, divisors, [polynomial])
    return _polynomial(outcome["value"], variables)


def is_groebner_basis(variables, field, polynomials):
    """Whether ``polynomials`` are a Gröbner basis under grevlex of the ideal they generate, by
    Buchberger's criterion. It costs more than computing the basis."""
    return _operate("is_groebner_basis", variables, field, polynomials)[1]["value"]


def parse_msolve(text):
    """msolve-format text as ``(variables, field, system)``, the arguments of every task:
    ``groebner_basis(*parse_msolve(text))``."""
    try:
        variables, characteristic, system = _native.parse_msolve(text)
    except ValueError as error:
        raise InputError(str(error)) from None
    return variables, int(characteristic), system
