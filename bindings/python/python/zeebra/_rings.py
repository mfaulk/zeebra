"""Polynomial rings as objects (docs/guide/python.md): a ring, its elements with Python's
operators, and the ideals of the ring.

A ring names its field, its variables and its order once. An object holds plain data and its
ring, never a field element of the library, so rings over different fields coexist. Every
operation is one call into the Rust library, which converts on the way in and out: a loop over
many element operations pays that each time.
"""

from typing import NamedTuple

from . import (
    InputError,
    PositiveDimensionalError,
    UnsupportedError,
    _budgets,
    _native,
    _primary_limits,
)
from . import minimal_primes as _minimal_primes
from . import primary_decomposition as _primary_decomposition
from ._algebra import GF
from ._native import RingElement

__all__ = ["PolynomialRing", "RingElement", "Ideal", "IdealComponent"]


class PolynomialRing(_native._Ring):
    """The polynomial ring over ``field`` in the variables ``names``, greatest first, under
    ``order``: ``"grevlex"``, ``"lex"`` or ``"deglex"``.

    ``field`` is a :class:`GF`, or what :class:`GF` takes: a prime or a named field. ``names`` is
    a sequence of names, or one string with commas. A prime up to ``2^31 - 1`` is served to 14
    variables, a named field and an extension field to 10.

    Calling the ring makes an element: ``R("x^2 + 3*y")``, ``R(5)``, an element of a ring over a
    subfield in the same variables and order, or the ``(coefficient, exponents)`` terms an element
    gives. ``R.gens`` are the variables: ``x, y = R.gens``.
    """

    __slots__ = ("field",)

    def __new__(cls, field, names, order="grevlex"):
        if not isinstance(field, GF):
            field = GF(field)
        if isinstance(names, str):
            names = [name.strip() for name in names.split(",")]
        names = [str(name) for name in names]
        if not names:
            raise InputError("a ring needs at least one variable")
        modulus = None if field.modulus is None else list(field.modulus)
        self = super().__new__(cls, str(field.characteristic), modulus, field.name, names, str(order))
        object.__setattr__(self, "field", field)
        return self

    def __setattr__(self, name, value):
        raise AttributeError("a ring is immutable")

    @property
    def gens(self):
        """The variables as elements, in the ring's variable order."""
        return tuple(self.variables())

    @property
    def generator(self):
        """The generator of an extension field, as a constant of the ring."""
        return self.field_generator()

    @property
    def zero(self):
        return self.coerce(0)

    @property
    def one(self):
        return self.coerce(1)

    def __call__(self, value):
        if isinstance(value, (list, tuple)):
            return self._from_terms(value)
        return self.coerce(value)

    def _from_terms(self, terms):
        names, width = self.names, self.field.degree
        parts = []
        for coefficient, exponents in terms:
            if len(exponents) != len(names):
                raise InputError(f"a term has {len(exponents)} exponents for {len(names)} variables")
            if isinstance(coefficient, (list, tuple)):
                if self.field.modulus is None or len(coefficient) > width:
                    raise InputError(f"{coefficient!r} is not a coefficient over {self.field!r}")
                powers = (f"{int(c)}*{self.field.name}^{i}" for i, c in enumerate(coefficient))
                factors = ["(" + "+".join(powers) + ")"]
            else:
                factors = [f"({int(coefficient) % self.field.characteristic})"]
            factors += [f"{name}^{_exponent(e)}" for name, e in zip(names, exponents)]
            parts.append("*".join(factors))
        return self.parse("+".join(parts) or "0")

    def ideal(self, *generators):
        """The ideal the generators span: elements, or what the ring makes elements from, as
        arguments or as one list."""
        if len(generators) == 1 and isinstance(generators[0], (list, tuple, set, frozenset)):
            generators = tuple(generators[0])
        return Ideal(self, generators)

    def __eq__(self, other):
        return self.same_ring(other)

    def __ne__(self, other):
        return not self.same_ring(other)

    def __hash__(self):
        return hash((self.field, self.names, self.order))

    def __repr__(self):
        return f"PolynomialRing({self.field!r}, {list(self.names)!r}, order={self.order!r})"


def _exponent(value):
    value = int(value)
    if value < 0:
        raise InputError(f"an exponent must not be negative, not {value}")
    return value


class IdealComponent(NamedTuple):
    """One primary component ``Q`` of a zero-dimensional ideal, with its prime ``P``. A tuple
    ``(primary, prime, multiplicity, residue_degree)`` of two ideals and two integers, the fields
    of :class:`PrimaryComponent`."""

    primary: "Ideal"
    prime: "Ideal"
    multiplicity: int
    residue_degree: int


class Ideal:
    """An ideal of a :class:`PolynomialRing`, made by ``R.ideal(...)``.

    It is its generators: nothing is computed until an operation is asked for. An operation that
    answers with an ideal answers with generators, which are a Gröbner basis under the ring's
    order where the library computes one. ``+``, ``*`` and ``**`` are the sum, the product and
    the power; ``==`` is equality of ideals; ``f in I`` is membership.

    Every method that computes takes the budgets of the package's functions as keyword
    arguments.
    """

    __slots__ = ("ring", "gens")

    def __init__(self, ring, generators):
        if not isinstance(ring, PolynomialRing):
            raise TypeError("an ideal is an ideal of a PolynomialRing")
        generators = tuple(ring(g) for g in generators)
        if not generators:
            raise InputError("an ideal needs at least one generator; R.ideal(0) is the zero ideal")
        object.__setattr__(self, "ring", ring)
        object.__setattr__(self, "gens", generators)

    def __setattr__(self, name, value):
        raise AttributeError("an ideal is immutable")

    def __repr__(self):
        return f"Ideal({', '.join(map(str, self.gens))}) of {self.ring!r}"

    def _run(self, operation, argument=None, checked=(), **budgets):
        """One operation of the library's ideal. ``checked`` are budgets beyond the common
        ones, already validated."""
        time_limit, threads, budgets = _budgets(**budgets)
        budgets += checked
        return _native.ring_ideal(
            operation, self.ring, list(self.gens), argument, time_limit, threads, budgets
        )

    def _of(self, generators):
        return Ideal(self.ring, generators or [self.ring.zero])

    def _own(self, other):
        if isinstance(other, Ideal):
            if other.ring != self.ring:
                raise InputError("the ideals are of different rings")
            return other
        if isinstance(other, (list, tuple)):
            return Ideal(self.ring, other)
        return Ideal(self.ring, [other])

    # Bases and solving.

    def groebner_basis(self, **budgets):
        """The reduced Gröbner basis under the ring's order, by increasing leading monomial."""
        return self._run("groebner_basis", **budgets)[::-1]

    def lex_basis(self, **budgets):
        """The reduced lex basis, by increasing leading monomial, as elements of the ring with the
        same field and variables under ``"lex"``."""
        ring = PolynomialRing(self.ring.field, self.ring.names, "lex")
        return ring.ideal([str(g) for g in self.gens]).groebner_basis(**budgets)

    def eliminant(self, **budgets):
        """The monic polynomial in the last variable that generates the elimination ideal."""
        basis = self.eliminate(self.ring.names[:-1], **budgets).gens
        if len(basis) != 1 or not basis[0]:
            raise PositiveDimensionalError("no polynomial in the last variable alone is in the ideal")
        return basis[0]

    def solutions(self, **budgets):
        """Every point with coordinates in the ring's field, as tuples of constants of the ring,
        in increasing order of their coordinates' terms. The ideal must be zero-dimensional."""
        points = self._run("solve", **budgets)
        return sorted(points, key=lambda point: [c.terms() for c in point])

    def one_solution(self, **budgets):
        """One point with coordinates in the ring's field, or ``None`` if there is none."""
        points = self.solutions(**budgets)
        return points[0] if points else None

    # Operations that answer with an ideal.

    def saturate(self, by, **budgets):
        """``I : by^∞``, every ``f`` with ``by^k * f`` in the ideal for some ``k``."""
        return self._of(self._run("saturate", self.ring(by), **budgets))

    def quotient(self, by, **budgets):
        """``I : by``, every ``f`` with ``by * f`` in the ideal."""
        return self._of(self._run("quotient", self.ring(by), **budgets))

    def intersect(self, other, **budgets):
        """The intersection with another ideal of the ring."""
        return self._of(self._run("intersect", list(self._own(other).gens), **budgets))

    def eliminate(self, variables, **budgets):
        """The elements that hold none of ``variables``, names or variables of the ring, as an
        ideal of the same ring."""
        if isinstance(variables, (str, RingElement)):
            variables = [variables]
        names = [str(v) for v in variables]
        return self._of(self._run("eliminate", names, **budgets))

    def radical(
        self,
        max_quotient_dimension=None,
        max_workspace_bytes=None,
        max_work_units=None,
        **budgets,
    ):
        """``√I``, for a zero-dimensional ideal. The three budgets are :func:`radical`'s."""
        limits = _primary_limits(
            max_quotient_dimension, max_workspace_bytes, max_work_units, None, None
        )
        return self._of(self._run("radical", checked=limits, **budgets))

    def __add__(self, other):
        return Ideal(self.ring, self.gens + self._own(other).gens)

    def __mul__(self, other):
        other = self._own(other)
        return Ideal(self.ring, [f * g for f in self.gens for g in other.gens])

    def __pow__(self, exponent):
        power = Ideal(self.ring, [1])
        for _ in range(_natural(exponent)):
            power = power * self
        return power

    # Questions.

    def reduce(self, f, **budgets):
        """The remainder of ``f`` on division by the reduced Gröbner basis: the canonical
        representative of ``f`` modulo the ideal. (:func:`normal_form` divides by a list as it
        stands.)"""
        return self._run("normal_form", self.ring(f), **budgets)

    def contains(self, f, **budgets):
        """Whether ``f`` is in the ideal. ``f in I`` asks the same."""
        return self._run("contains", self.ring(f), **budgets)

    __contains__ = contains

    def radical_contains(self, f, **budgets):
        """Whether a power of ``f`` is in the ideal: ``I : f^∞`` is then the whole ring."""
        return self.saturate(f, **budgets).contains(1, **budgets)

    def is_subideal(self, other, **budgets):
        """Whether this ideal is inside ``other``. One basis of ``other``, then a reduction for
        each generator of this one."""
        basis = Ideal(self.ring, self._own(other).groebner_basis(**budgets) or [0])
        return all(basis.contains(g, **budgets) for g in self.gens)

    def equals(self, other, **budgets):
        """Whether the two ideals are equal. ``I == J`` asks the same, with no budget."""
        other = self._own(other)
        return self.is_subideal(other, **budgets) and other.is_subideal(self, **budgets)

    def __eq__(self, other):
        if not isinstance(other, Ideal) or other.ring != self.ring:
            return NotImplemented
        return self.equals(other)

    __hash__ = None

    def dimension(self, **budgets):
        """The Krull dimension of the quotient ring: 0 for finitely many points over the
        algebraic closure, and ``None`` for the whole ring."""
        return self._run("dimension", **budgets)

    krull_dimension = dimension

    def classify(self, **budgets):
        """``"unit"``, ``"zero_dimensional"`` or ``"positive_dimensional"``."""
        dimension = self.dimension(**budgets)
        if dimension is None:
            return "unit"
        return "zero_dimensional" if dimension == 0 else "positive_dimensional"

    def is_proper(self, **budgets):
        """Whether the ideal is not the whole ring."""
        return self.dimension(**budgets) is not None

    def is_groebner_basis(self, **budgets):
        """Whether the generators as they stand are a Gröbner basis under the ring's order: every
        leading monomial of the reduced basis is a multiple of a generator's."""
        leading = [g.leading_term().terms()[0][1] for g in self.gens if g]
        divides = lambda small, large: all(s <= e for s, e in zip(small, large))  # noqa: E731
        return all(
            any(divides(monomial, b.leading_term().terms()[0][1]) for monomial in leading)
            for b in self.groebner_basis(**budgets)
        )

    def is_radical(
        self,
        max_quotient_dimension=None,
        max_workspace_bytes=None,
        max_work_units=None,
        **budgets,
    ):
        """Whether a zero-dimensional ideal is its own radical. Takes :meth:`radical`'s
        budgets."""
        radical = self.radical(
            max_quotient_dimension, max_workspace_bytes, max_work_units, **budgets
        )
        return radical.is_subideal(self, **budgets)

    def hilbert_series(self, affine=False, **budgets):
        """The Hilbert series of the quotient by the leading terms under grevlex, whatever the
        ring's order, or with ``affine`` of the ideal's homogenization: a
        :class:`HilbertSeries`."""
        return self._run("affine_hilbert_series" if affine else "hilbert_series", **budgets)

    # The decompositions, which the library serves over prime fields.

    def _texts(self):
        if self.ring.field.degree != 1:
            raise UnsupportedError(
                f"the primary decomposition is served over prime fields, not {self.ring.field!r}"
            )
        return self.ring.names, self.ring.field.characteristic, [str(g) for g in self.gens]

    def primary_decomposition(self, **budgets):
        """The primary components of a zero-dimensional ideal, as :class:`IdealComponent`
        tuples. Takes :func:`primary_decomposition`'s budgets."""
        return [
            IdealComponent(self._of(c.primary), self._of(c.prime), c.multiplicity, c.residue_degree)
            for c in _primary_decomposition(*self._texts(), **budgets)
        ]

    def minimal_primes(self, **budgets):
        """The minimal primes of a zero-dimensional ideal. Takes :func:`minimal_primes`'s
        budgets."""
        return [self._of(prime) for prime in _minimal_primes(*self._texts(), **budgets)]


def _natural(value):
    value = int(value)
    if value < 0:
        raise InputError(f"an exponent must not be negative, not {value}")
    return value
