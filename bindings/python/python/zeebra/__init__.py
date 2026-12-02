"""Gröbner bases and polynomial system solving over prime fields (docs/guide/python.md).

A system is ``(variables, field, generators)``: the variable names, greatest first; a prime, or one
of the names in :data:`FIELDS`; and the generators as strings such as ``"x^2 - 3*y + 1"``.

A polynomial comes back as a list of ``(coefficient, exponents)`` terms, leading term first, and a
point as a tuple of integers. Coefficients and coordinates are residues in ``[0, p)``.

Every task takes the budgets as keyword arguments: ``time_limit`` (seconds), ``threads``,
``max_live_bytes``, ``max_live_nonzeros``, ``max_matrix_rows`` and ``max_matrix_columns``.
"""

import math
import operator

from . import _native
from ._native import __version__

__all__ = [
    "FIELDS",
    "groebner_basis",
    "lex_basis",
    "eliminant",
    "solutions",
    "one_solution",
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
    """The field is not served at this number of variables."""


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


def _run(
    task,
    variables,
    field,
    system,
    *,
    time_limit=None,
    threads=None,
    max_live_bytes=None,
    max_live_nonzeros=None,
    max_matrix_rows=None,
    max_matrix_columns=None,
):
    if isinstance(variables, str) or isinstance(system, str):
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
    # `**` is Python's and SymPy's spelling of the grammar's `^`.
    system = [str(g).replace("**", "^") for g in system]
    if not system or not all(g.strip() for g in system):
        raise InputError("the system needs at least one generator, and none may be empty")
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

    outcome = _native.solve(task, variables, str(field), system, time_limit, threads, budgets)
    if outcome["kind"] == "budget":
        raise BudgetExceeded(outcome["message"], outcome["limit"])
    if outcome["kind"] != "ok":
        raise _ERRORS[outcome["kind"]](outcome["message"])
    return variables, outcome


def _polynomial(text, variables):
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


def parse_msolve(text):
    """msolve-format text as ``(variables, field, system)``, the arguments of every task:
    ``groebner_basis(*parse_msolve(text))``."""
    try:
        variables, characteristic, system = _native.parse_msolve(text)
    except ValueError as error:
        raise InputError(str(error)) from None
    return variables, int(characteristic), system
