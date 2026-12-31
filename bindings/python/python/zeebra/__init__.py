"""Gröbner bases, polynomial system solving and ideal operations over prime fields, with field
elements, univariate polynomials and matrices beside them (docs/guide/python.md).

A system is ``(variables, field, generators)``: the variable names, greatest first; a prime, or one
of the names in :data:`FIELDS`; and the generators as strings such as ``"x^2 - 3*y + 1"``.

A polynomial comes back as a list of ``(coefficient, exponents)`` terms, leading term first, and a
point as a tuple of integers. Coefficients and coordinates are residues in ``[0, p)``. The zero
polynomial is the empty list. A polynomial in that form is accepted wherever a string is.

Every function that computes a basis takes the budgets as keyword arguments: ``time_limit``
(seconds), ``threads``, ``max_live_bytes``, ``max_live_nonzeros``, ``max_matrix_rows`` and
``max_matrix_columns``. :func:`radical` and :func:`is_radical` take three more, and
:func:`primary_decomposition` and :func:`minimal_primes` those and two of their own.
"""

import math
import operator
from typing import NamedTuple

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
    "eliminate",
    "ideal_contains",
    "radical_contains",
    "is_subideal",
    "ideals_equal",
    "is_proper",
    "ideal_sum",
    "ideal_product",
    "ideal_power",
    "radical",
    "is_radical",
    "primary_decomposition",
    "minimal_primes",
    "PrimaryComponent",
    "parse_msolve",
    "GF",
    "PolynomialRing",
    "RingElement",
    "Ideal",
    "IdealComponent",
    "FieldElement",
    "Poly",
    "Matrix",
    "field_array_class",
    "ntt",
    "intt",
    "finite_convolve",
    "LinearCode",
    "ReedSolomon",
    "CodeError",
    "BCHCode",
    "BchCode",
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
    """The ideal has infinitely many points over the algebraic closure, and the task or the
    operation needs finitely many."""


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


def _operate(
    operation, variables, field, system, other=(), argument=None, limits=(), checked=(), **budgets
):
    """An ideal operation. ``other`` is its second argument as polynomials; ``argument`` is one
    that is not a polynomial, already as strings; ``limits`` are budgets beyond the common ones,
    and ``checked`` are more of those, already validated."""
    variables, field = _ring(variables, field)
    system = _generators(system, variables, field)
    if argument is None:
        argument = [_text(g, variables, field) for g in other]
        if not all(g.strip() for g in argument):
            raise InputError("a polynomial is empty")
    time_limit, threads, budgets = _budgets(**budgets)
    budgets += [(name, _positive(name, v)) for name, v in limits if v is not None]
    budgets += checked
    outcome = _native.operate(
        operation, variables, str(field), system, argument, time_limit, threads, budgets
    )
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


def _sorted(variables, basis):
    return sorted((_polynomial(g, variables) for g in basis), key=_grevlex)


def _basis(variables, outcome):
    return _sorted(variables, outcome["basis"])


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


def hilbert_series(variables, field, system, affine=False, **budgets):
    """The :class:`HilbertSeries` of the quotient by the ideal's leading terms under grevlex.

    For a homogeneous ideal that is the Hilbert series of the quotient ring. For any other it
    counts, degree by degree, the standard monomials: the ring filtered by degree.

    With ``affine=True`` it is the affine Hilbert series, for an ideal that need not be
    homogeneous: ``function(d)`` counts the standard monomials of degree at most ``d``. That is
    the series of the ideal's homogenization, in one more variable, so ``dimension()`` is the
    Krull dimension plus one and ``degree()`` the degree of the projective closure.
    """
    operation = "affine_hilbert_series" if affine else "hilbert_series"
    return _operate(operation, variables, field, system, **budgets)[1]["value"]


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


def eliminate(variables, field, system, eliminated, **budgets):
    """The elimination ideal: the members of the ideal in which none of the variables named in
    ``eliminated`` appears. It cuts out the closure of the projection of the variety onto the
    other coordinates.

    Returns ``(remaining, basis)``: the variables that remain, in their order, and the reduced
    grevlex basis in that ring, each term's exponents being of the remaining variables only.
    Eliminating every variable leaves ``[]`` and a basis that is the constant 1 for the unit
    ideal and empty for any other.
    """
    declared, _ = _ring(variables, field)
    if isinstance(eliminated, str):
        raise TypeError("the variables to eliminate are a sequence of names, not one string")
    eliminated = [str(name) for name in eliminated]
    for name in eliminated:
        if name not in declared:
            raise InputError(f"{name!r} is not a variable of the ring")
    if len(set(eliminated)) != len(eliminated):
        raise InputError("a variable is eliminated twice")
    _, outcome = _operate("eliminate", variables, field, system, argument=eliminated, **budgets)
    remaining = [name for name in declared if name not in eliminated]
    return remaining, _basis(remaining, outcome)


def ideal_contains(variables, field, system, polynomial, **budgets):
    """Whether ``polynomial`` is in the ideal. To test many against one ideal, pass them together
    as the first argument of :func:`is_subideal`."""
    _, outcome = _operate("ideal_contains", variables, field, system, [polynomial], **budgets)
    return outcome["value"]


def radical_contains(variables, field, system, polynomial, **budgets):
    """Whether ``polynomial`` is in the radical of the ideal: whether some power of it is in the
    ideal, which is whether it vanishes at every point of the variety over the algebraic closure.
    The radical is not computed, and the ideal may have any dimension."""
    _, outcome = _operate("radical_contains", variables, field, system, [polynomial], **budgets)
    return outcome["value"]


def is_subideal(variables, field, first, second, **budgets):
    """Whether the ideal ``first`` generates is inside the one ``second`` generates."""
    second = _generators(second, *_ring(variables, field))
    return _operate("is_subideal", variables, field, first, second, **budgets)[1]["value"]


def ideals_equal(variables, field, first, second, **budgets):
    """Whether ``first`` and ``second`` generate the same ideal."""
    second = _generators(second, *_ring(variables, field))
    return _operate("ideals_equal", variables, field, first, second, **budgets)[1]["value"]


def is_proper(variables, field, system, **budgets):
    """Whether the ideal is not the whole ring: whether the system has a solution over the
    algebraic closure. The zero ideal is proper."""
    return _operate("is_proper", variables, field, system, **budgets)[1]["value"]


def ideal_sum(variables, field, first, second, **budgets):
    """The sum ``I + J``, generated by both lists together, as its reduced grevlex basis. Its
    variety is the intersection of the two."""
    second = _generators(second, *_ring(variables, field))
    return _basis(*_operate("ideal_sum", variables, field, first, second, **budgets))


def ideal_product(variables, field, first, second, **budgets):
    """The product ``I * J``, generated by the products of a generator of each, as its reduced
    grevlex basis. It is inside the intersection and has the same radical."""
    second = _generators(second, *_ring(variables, field))
    return _basis(*_operate("ideal_product", variables, field, first, second, **budgets))


def ideal_power(variables, field, system, exponent, **budgets):
    """The power ``I^exponent`` as its reduced grevlex basis. ``I^0`` is the unit ideal."""
    exponent = operator.index(exponent)
    if not 0 <= exponent < 2**32:
        raise InputError(f"the exponent must be in [0, 2^32), not {exponent}")
    argument = [str(exponent)]
    return _basis(*_operate("ideal_power", variables, field, system, argument=argument, **budgets))


def radical(
    variables,
    field,
    system,
    *,
    max_quotient_dimension=None,
    max_workspace_bytes=None,
    max_work_units=None,
    **budgets,
):
    """The radical of a zero-dimensional ideal, every ``f`` with a power in the ideal, as its
    reduced grevlex basis. It is the ideal of the points of the variety over the algebraic closure,
    each counted once.

    Raises :class:`PositiveDimensionalError` for an ideal with infinitely many points, the zero
    ideal included. ``max_quotient_dimension`` bounds the number of points with multiplicity
    (default 128), and ``max_workspace_bytes`` and ``max_work_units`` the memory and the field
    operations of each variable's minimal polynomial.
    """
    limits = [
        ("max_quotient_dimension", max_quotient_dimension),
        ("max_workspace_bytes", max_workspace_bytes),
        ("max_work_units", max_work_units),
    ]
    return _basis(*_operate("radical", variables, field, system, limits=limits, **budgets))


def is_radical(
    variables,
    field,
    system,
    *,
    max_quotient_dimension=None,
    max_workspace_bytes=None,
    max_work_units=None,
    **budgets,
):
    """Whether a zero-dimensional ideal is its own radical: whether every point of the variety
    over the algebraic closure is a simple one. Takes what :func:`radical` takes, and raises as it
    does."""
    limits = [
        ("max_quotient_dimension", max_quotient_dimension),
        ("max_workspace_bytes", max_workspace_bytes),
        ("max_work_units", max_work_units),
    ]
    return _operate("is_radical", variables, field, system, limits=limits, **budgets)[1]["value"]


class PrimaryComponent(NamedTuple):
    """One primary component ``Q`` of a zero-dimensional ideal, with its prime ``P``, the radical
    of ``Q``. A tuple ``(primary, prime, multiplicity, residue_degree)`` with named fields."""

    #: The reduced grevlex basis of ``Q``.
    primary: list
    #: The reduced grevlex basis of ``P``, a maximal ideal.
    prime: list
    #: The dimension of the quotient by ``Q``: the points of ``V(Q)`` over the algebraic closure,
    #: each counted with its multiplicity.
    multiplicity: int
    #: The degree of the residue field over ``GF(p)``, the dimension of the quotient by ``P``:
    #: the number of points of ``V(Q)`` over the algebraic closure, which are conjugate. It
    #: divides ``multiplicity``.
    residue_degree: int


def _primary_limits(
    max_quotient_dimension, max_workspace_bytes, max_work_units, max_form_draws, max_element_draws
):
    limits = [
        ("max_quotient_dimension", max_quotient_dimension),
        ("max_workspace_bytes", max_workspace_bytes),
        ("max_work_units", max_work_units),
    ]
    limits = [(name, _positive(name, value)) for name, value in limits if value is not None]
    # Zero draws is a choice, not a missing budget.
    draws = (("max_form_draws", max_form_draws), ("max_element_draws", max_element_draws))
    for name, value in draws:
        if value is not None:
            value = operator.index(value)
            if value < 0:
                raise InputError(f"{name} must not be negative, not {value}")
            limits.append((name, value))
    return limits


def primary_decomposition(
    variables,
    field,
    system,
    *,
    max_quotient_dimension=None,
    max_workspace_bytes=None,
    max_work_units=None,
    max_form_draws=None,
    max_element_draws=None,
    **budgets,
):
    """The primary decomposition of a zero-dimensional ideal: a list of
    :class:`PrimaryComponent`, one for each associated prime, whose primary ideals intersect in
    the ideal. Their multiplicities sum to the dimension of the quotient ring.

    The decomposition is unique, and the components come sorted by residue degree and then by
    their primes. The unit ideal has none. Raises :class:`PositiveDimensionalError` for an ideal
    with infinitely many points, the zero ideal included.

    The elements the ideal is split on are drawn at random, from the operating system and with no
    seed: the draws change the route and the time and never the answer, because every component is
    certified primary before it is returned. ``max_form_draws`` (default 4) is how many linear
    forms are tried for one that separates every component, before the ideal is split
    recursively; 0 splits recursively at once. ``max_element_draws`` (default 64) is how many
    random elements are tried on one piece the variables do not split; running out raises
    :class:`BudgetExceeded`, never a partial answer, and 0 refuses such a piece at once. The
    other three limits are :func:`radical`'s, applied to each minimal polynomial.
    """
    limits = _primary_limits(
        max_quotient_dimension,
        max_workspace_bytes,
        max_work_units,
        max_form_draws,
        max_element_draws,
    )
    variables, outcome = _operate(
        "primary_decomposition", variables, field, system, checked=limits, **budgets
    )
    return [
        PrimaryComponent(
            _sorted(variables, primary), _sorted(variables, prime), multiplicity, residue_degree
        )
        for primary, prime, multiplicity, residue_degree in outcome["value"]
    ]


def minimal_primes(
    variables,
    field,
    system,
    *,
    max_quotient_dimension=None,
    max_workspace_bytes=None,
    max_work_units=None,
    max_form_draws=None,
    max_element_draws=None,
    **budgets,
):
    """The minimal primes of a zero-dimensional ideal, each a maximal ideal as its reduced grevlex
    basis. They are the associated primes, and their intersection is the radical.

    They come in the order of :func:`primary_decomposition`'s components, and are those
    components' primes, computed from the radical. Takes what :func:`primary_decomposition` takes,
    and raises as it does.
    """
    limits = _primary_limits(
        max_quotient_dimension,
        max_workspace_bytes,
        max_work_units,
        max_form_draws,
        max_element_draws,
    )
    variables, outcome = _operate(
        "minimal_primes", variables, field, system, checked=limits, **budgets
    )
    return [_sorted(variables, prime) for prime in outcome["value"]]


def parse_msolve(text):
    """msolve-format text as ``(variables, field, system)``, the arguments of every task:
    ``groebner_basis(*parse_msolve(text))``."""
    try:
        variables, characteristic, system = _native.parse_msolve(text)
    except ValueError as error:
        raise InputError(str(error)) from None
    return variables, int(characteristic), system


# Last, because the module takes this one's errors and helpers.
from ._algebra import GF, FieldElement, Matrix, Poly  # noqa: E402
from ._rings import Ideal, IdealComponent, PolynomialRing, RingElement  # noqa: E402
from ._field_array import field_array_class  # noqa: E402
from ._transforms import finite_convolve, intt, ntt  # noqa: E402
from ._codes import BCHCode, BchCode, CodeError, LinearCode, ReedSolomon  # noqa: E402
