"""Scalar field elements, polynomials and matrices (docs/guide/python.md).

Convenience objects for a notebook: every operation is one call into the Rust library, with its
operands written out in decimal on the way in and read back on the way out. They are not arrays,
and a loop over many elements pays that call each time.
"""

import operator
import random

from . import FIELDS, InputError, UnsupportedError, _answer, _native, _positive, _ring

_NAMES = {modulus: name for name, modulus in FIELDS.items()}

#: The characteristics the library has already accepted.
_CHECKED = set()


def _prime(field):
    """``field``, which the objects of this module need to be a prime field."""
    if field.degree != 1:
        raise UnsupportedError(
            f"field elements, univariate polynomials and matrices are over prime fields; over "
            f"{field!r} use PolynomialRing"
        )
    return field


def _call(operation, field, operands=(), integers=()):
    """One operation of the native module over ``field``, as its value."""
    _prime(field)
    outcome = _native.compute(
        operation,
        str(field.characteristic),
        [[str(value) for value in operand] for operand in operands],
        [str(value) for value in integers],
    )
    if outcome["kind"] == "zero_division":
        raise ZeroDivisionError(outcome["message"])
    return _answer(outcome)["value"]


def _natural(name, value, bound=2**64):
    value = operator.index(value)
    if not 0 <= value < bound:
        raise InputError(f"{name} must be in [0, 2^{bound.bit_length() - 1}), not {value}")
    return value


class GF:
    """A finite field.

    ``GF(p)`` is the prime field of ``p`` elements: a prime up to ``2^31 - 1``, or one of
    :data:`FIELDS` by name or by its characteristic. Calling it makes an element: ``GF(13)(5)``.
    An integer is reduced modulo ``p``.

    ``GF(p, k)`` is the field of ``p^k`` elements, ``GF(p)[a] / (m)``, for ``k`` up to 8. ``m`` is
    the library's default modulus, the Conway polynomial where its table has one, or ``modulus``:
    the coefficients of a monic irreducible polynomial of degree ``k``, the constant term first.
    ``name`` is what the generator is written as. An extension field is the coefficient field of a
    :class:`PolynomialRing`; extension arrays and univariate polynomials use its encoding.
    Scalar field elements and :class:`Matrix` objects remain prime-field only.
    """

    __slots__ = ("characteristic", "degree", "modulus", "name", "_default")

    def __init__(self, field, degree=None, modulus=None, name="a"):
        if isinstance(field, GF):
            if degree is not None or modulus is not None:
                raise InputError("a field is copied as it is, with no degree or modulus")
            self._set(field.characteristic, field.degree, field.modulus, field.name, field._default)
            return
        _, characteristic = _ring(["x"], field)
        if modulus is not None:
            if isinstance(modulus, (str, bytes)):
                raise TypeError("a modulus is a sequence of coefficients, the constant term first")
            modulus = [operator.index(c) % characteristic for c in modulus]
        if degree is None:
            degree = 1 if modulus is None else len(modulus) - 1
        degree = _positive("degree", degree)
        if degree == 1 and modulus is None:
            self._set(characteristic, 1, None, None, True)
            if characteristic not in _CHECKED:
                _call("check", self)
                _CHECKED.add(characteristic)
            return
        default = _native.extension_modulus(str(characteristic), degree, None)
        if modulus is not None:
            modulus = _native.extension_modulus(str(characteristic), degree, modulus)
        self._set(characteristic, degree, tuple(modulus or default), str(name), modulus in (None, default))

    def _set(self, characteristic, degree, modulus, name, default):
        for slot, value in zip(self.__slots__, (characteristic, degree, modulus, name, default)):
            object.__setattr__(self, slot, value)

    def __setattr__(self, name, value):
        raise AttributeError("a field is immutable")

    @property
    def order(self):
        """The number of elements, ``p^k``."""
        return self.characteristic**self.degree

    def _key(self):
        return self.characteristic, self.degree, self.modulus, self.name

    def __call__(self, value):
        return FieldElement(self, value)

    def __eq__(self, other):
        return isinstance(other, GF) and other._key() == self._key()

    def __hash__(self):
        return hash(("GF",) + self._key())

    def __repr__(self):
        if self.degree == 1 and self.modulus is None:
            name = _NAMES.get(self.characteristic)
            return f"GF({name!r})" if name else f"GF({self.characteristic})"
        text = f"GF({self.characteristic}, {self.degree}"
        if not self._default:
            text += f", modulus={list(self.modulus)}"
        if self.name != "a":
            text += f", name={self.name!r}"
        return text + ")"
    def x(self):
        """The polynomial ``x`` over this field, to build others from: ``x**2 + 3*x + 1``."""
        return Poly(self, [0, 1])

    def primitive_element(self):
        """A generator of the multiplicative group. Not necessarily the least one.

        Raises :class:`BudgetExceeded` if the library's default factoring budget does not factor
        ``p - 1``. It factors it for every named field.
        """
        return self._element(_call("primitive_element", self))

    def _element(self, text):
        return FieldElement(self, int(text))

    def _residue(self, value):
        """``value`` as a residue: an element of this field, or an integer."""
        _prime(self)
        if isinstance(value, FieldElement):
            if value.field != self:
                raise InputError(f"an element of {value.field!r} is not one of {self!r}")
            return value._value
        return operator.index(value) % self.characteristic

    def _residues(self, values):
        return [self._residue(value) for value in values]


def _scalar(value):
    return isinstance(value, (int, FieldElement))


def _polynomial_array_input(values, field):
    """Check field-tagged and shaped coefficient or root arrays before converting to a list."""
    from . import _field_array

    if hasattr(values, "ndim") and values.ndim != 1:
        raise InputError("polynomial input arrays must be one-dimensional")
    if _field_array._BASE is not None and isinstance(values, _field_array._BASE):
        if values.field != field:
            raise InputError("coefficient array belongs to a different field")


class FieldElement:
    """An element of a prime field. ``int(a)`` is its residue in ``[0, p)``."""

    __slots__ = ("field", "_value")

    def __init__(self, field, value):
        if not isinstance(field, GF):
            field = GF(field)
        object.__setattr__(self, "field", field)
        object.__setattr__(self, "_value", field._residue(value))

    def __setattr__(self, name, value):
        raise AttributeError("a field element is immutable")

    def __int__(self):
        return self._value

    __index__ = __int__

    def __bool__(self):
        return self._value != 0

    def __eq__(self, other):
        if isinstance(other, FieldElement):
            return other.field == self.field and other._value == self._value
        if isinstance(other, int):
            return other % self.field.characteristic == self._value
        return NotImplemented

    def __hash__(self):
        return hash(self._value)

    def __repr__(self):
        return f"{self.field!r}({self._value})"

    def __str__(self):
        return str(self._value)

    def _binary(self, operation, left, right):
        field = self.field
        return field._element(
            _call(operation, field, [[field._residue(left), field._residue(right)]])
        )

    def __add__(self, other):
        return self._binary("add", self, other) if _scalar(other) else NotImplemented

    def __radd__(self, other):
        return self._binary("add", other, self) if _scalar(other) else NotImplemented

    def __sub__(self, other):
        return self._binary("sub", self, other) if _scalar(other) else NotImplemented

    def __rsub__(self, other):
        return self._binary("sub", other, self) if _scalar(other) else NotImplemented

    def __mul__(self, other):
        return self._binary("mul", self, other) if _scalar(other) else NotImplemented

    def __rmul__(self, other):
        return self._binary("mul", other, self) if _scalar(other) else NotImplemented

    def __truediv__(self, other):
        return self._binary("div", self, other) if _scalar(other) else NotImplemented

    def __rtruediv__(self, other):
        return self._binary("div", other, self) if _scalar(other) else NotImplemented

    def __neg__(self):
        return self.field._element(_call("neg", self.field, [[self._value]]))

    def __pos__(self):
        return self

    def __pow__(self, exponent):
        exponent = operator.index(exponent)
        base = self.inverse() if exponent < 0 else self
        return self.field._element(_call("pow", self.field, [[base._value]], [abs(exponent)]))

    def inverse(self):
        """The multiplicative inverse. Raises ``ZeroDivisionError`` for zero."""
        return self.field._element(_call("inv", self.field, [[self._value]]))

    def is_square(self):
        """Whether the element is a square. Zero is."""
        return _call("is_square", self.field, [[self._value]])

    def sqrt(self):
        """A square root, or ``None`` if the element is not a square. Which of the two roots is
        unspecified."""
        root = _call("sqrt", self.field, [[self._value]])
        return None if root is None else self.field._element(root)

    def multiplicative_order(self):
        """The least ``e >= 1`` with ``a^e = 1``, as an integer.

        Raises :class:`InputError` for zero, and :class:`BudgetExceeded` when the order depends
        on a factor of ``p - 1`` that the library's default factoring budget does not split.
        """
        return int(_call("multiplicative_order", self.field, [[self._value]]))

    def is_primitive(self):
        """Whether the element generates the multiplicative group. Raises as
        :meth:`multiplicative_order` does."""
        return _call("is_primitive", self.field, [[self._value]])

    def log(self, base):
        """The discrete logarithm to ``base``: the least ``x >= 0`` with ``base^x`` this element,
        or ``None`` if there is none.

        The generic-group method, practical while the largest prime factor of the order of
        ``base`` is under about ``2^50``. Raises :class:`BudgetExceeded` past the library's
        default budget.
        """
        base = self.field._residue(base)
        exponent = _call("log", self.field, [[self._value, base]])
        return None if exponent is None else int(exponent)

    def nth_root(self, n):
        """One ``n``-th root, or ``None`` if the element is not an ``n``-th power."""
        root = _call("nth_root", self.field, [[self._value]], [_natural("n", n)])
        return None if root is None else self.field._element(root)

    def nth_roots(self, n, max_roots=65536):
        """Every ``n``-th root, in increasing order. Raises :class:`BudgetExceeded` if there are
        more than ``max_roots``."""
        integers = [_natural("n", n), _natural("max_roots", max_roots)]
        roots = _call("nth_roots", self.field, [[self._value]], integers)
        return [self.field._element(root) for root in sorted(map(int, roots))]


class Poly:
    """A univariate polynomial over a prime field, from its coefficients, lowest degree first:
    ``Poly(GF(13), [1, 0, 2])`` is ``2*x^2 + 1``. ``GF(13).x()`` is ``x``.

    ``f(a)`` evaluates at a point, and ``f([a, b, ...])`` at each point of a list.
    """

    __slots__ = ("field", "_coefficients")

    def __new__(cls, field, coefficients=()):
        if cls is Poly:
            selected = field if isinstance(field, GF) else GF(field)
            if selected.degree > 1:
                from ._extension_polynomial import ExtensionPoly

                return ExtensionPoly(selected, coefficients)
        return super().__new__(cls)

    def __init__(self, field, coefficients=()):
        if not isinstance(field, GF):
            field = GF(field)
        if isinstance(coefficients, str):
            raise TypeError("the coefficients are a sequence, lowest degree first, not a string")
        coefficients = field._residues(coefficients)
        while coefficients and coefficients[-1] == 0:
            coefficients.pop()
        object.__setattr__(self, "field", field)
        object.__setattr__(self, "_coefficients", tuple(coefficients))

    def __setattr__(self, name, value):
        raise AttributeError("a polynomial is immutable")

    @classmethod
    def from_coefficients(cls, coefficients, *, field, order="desc"):
        """Construct from explicit coefficient order; descending matches galois.Poly."""
        field = field if isinstance(field, GF) else GF(field)
        _polynomial_array_input(coefficients, field)
        if order not in ("asc", "desc"):
            raise InputError("coefficient order must be 'asc' or 'desc'")
        values = list(coefficients)
        return cls(field, values[::-1] if order == "desc" else values)

    @classmethod
    def Zero(cls, field):
        return cls(field)

    @classmethod
    def One(cls, field):
        return cls(field, [1])

    @classmethod
    def Identity(cls, field):
        return cls(field, [0, 1])

    @classmethod
    def Degrees(cls, degrees, coefficients=None, *, field):
        """Construct from nonzero powers, paired with coefficients (ones by default)."""
        field = field if isinstance(field, GF) else GF(field)
        if field.degree == 1:
            _prime(field)
        powers = [operator.index(power) for power in degrees]
        if any(power < 0 for power in powers) or len(set(powers)) != len(powers):
            raise InputError("polynomial degrees must be distinct nonnegative integers")
        if coefficients is not None:
            _polynomial_array_input(coefficients, field)
        values = [1] * len(powers) if coefficients is None else list(coefficients)
        if len(values) != len(powers):
            raise InputError("degrees and coefficients have different lengths")
        dense = [0] * (max(powers, default=-1) + 1)
        residues = field._residues(values) if field.degree == 1 else [operator.index(v) for v in values]
        for power, coefficient in zip(powers, residues):
            dense[power] = coefficient
        return cls(field, dense)

    @classmethod
    def Roots(cls, roots, *, field):
        """Construct the monic polynomial whose roots are the given values."""
        field = field if isinstance(field, GF) else GF(field)
        if field.degree > 1:
            from ._field_array import field_array_class

            F = field_array_class(field)
            if hasattr(roots, "field") and roots.field != field:
                raise InputError("roots belong to a different field")
            result = cls.One(field)
            variable = cls(field, [0, 1])
            for root in roots:
                result *= variable - int(F(root))
            return result
        _prime(field)
        _polynomial_array_input(roots, field)
        result = cls.One(field)
        for root in roots:
            result *= cls(field, [-field._residue(root), 1])
        return result

    @classmethod
    def Random(cls, degree, *, field, seed=None):
        """A reproducible polynomial of exactly ``degree``."""
        field = field if isinstance(field, GF) else GF(field)
        if field.degree == 1:
            _prime(field)
        degree = operator.index(degree)
        if degree < 0:
            raise InputError("polynomial degree must be nonnegative")
        generator = random.Random(seed)
        values = [generator.randrange(field.order) for _ in range(degree)]
        values.append(generator.randrange(1, field.order))
        return cls(field, values)

    @classmethod
    def x(cls, field):
        """The polynomial ``x``."""
        return cls(field, [0, 1])

    @classmethod
    def interpolate(cls, field, points):
        """The polynomial of least degree through ``points``, pairs ``(x, y)`` with distinct
        ``x``. Raises :class:`InputError` if two points share an ``x``."""
        field = GF(field)
        points = [tuple(point) for point in points]
        if any(len(point) != 2 for point in points):
            raise InputError("a point is a pair (x, y)")
        if field.degree > 1:
            from ._field_array import field_array_class

            F = field_array_class(field)
            return cls.interpolate_arrays(F([x for x, _ in points]),
                                          F([y for _, y in points]), field=field)
        abscissae = field._residues(x for x, _ in points)
        ordinates = field._residues(y for _, y in points)
        return cls(field, _integers(_call("poly_interpolate", field, [abscissae, ordinates])))

    @classmethod
    def irreducible(cls, field, degree):
        """The lexicographically least monic irreducible polynomial of ``degree``, comparing at
        the highest power of ``x`` where two differ."""
        field = GF(field)
        degree = _natural("degree", degree, 2**32)
        return cls(field, _integers(_call("poly_irreducible", field, integers=[degree])))

    @classmethod
    def cyclotomic(cls, field, n):
        """The ``n``-th cyclotomic polynomial, reduced into the field."""
        field = GF(field)
        n = _natural("n", n, 2**32)
        return cls(field, _integers(_call("poly_cyclotomic", field, integers=[n])))

    def _lift(self, other):
        """``other`` as a polynomial over this field, or ``None`` if it is not one."""
        if isinstance(other, Poly):
            if other.field != self.field:
                raise InputError(f"a polynomial over {other.field!r} is not over {self.field!r}")
            return other
        if _scalar(other):
            return Poly(self.field, [other])
        return None

    def _own(self, other):
        lifted = self._lift(other)
        if lifted is None:
            raise TypeError(f"expected a polynomial over {self.field!r}, not {other!r}")
        return lifted

    def _make(self, coefficients):
        return Poly(self.field, _integers(coefficients))

    def _binary(self, operation, left, right):
        operands = [left._coefficients, right._coefficients]
        return self._make(_call(operation, self.field, operands))

    def degree(self):
        """The degree, and -1 for the zero polynomial."""
        return len(self._coefficients) - 1

    def coefficients(self, order="asc"):
        """Coefficients as field elements. The legacy default is lowest degree first."""
        if order not in ("asc", "desc"):
            raise InputError("coefficient order must be 'asc' or 'desc'")
        values = self._coefficients if order == "asc" else reversed(self._coefficients)
        return [FieldElement(self.field, c) for c in values]

    @property
    def coeffs(self):
        """A field array of coefficients in galois-style descending order."""
        return self.as_array(order="desc")

    def as_array(self, order="desc", dtype=None):
        """A field array of coefficients; zero is represented by one zero entry."""
        from ._field_array import field_array_class

        values = [int(value) for value in self.coefficients(order=order)] or [0]
        return field_array_class(self.field)(values, dtype=dtype)

    def leading_coefficient(self):
        """The coefficient of the highest power, and zero for the zero polynomial."""
        return FieldElement(self.field, self._coefficients[-1] if self._coefficients else 0)

    def __getitem__(self, power):
        power = operator.index(power)
        if power < 0:
            raise IndexError("a coefficient is indexed by its power of x")
        inside = power < len(self._coefficients)
        return FieldElement(self.field, self._coefficients[power] if inside else 0)

    def __bool__(self):
        return bool(self._coefficients)

    def __eq__(self, other):
        if isinstance(other, Poly):
            return other.field == self.field and other._coefficients == self._coefficients
        if isinstance(other, FieldElement) and other.field != self.field:
            return False
        if _scalar(other):
            return self == Poly(self.field, [other])
        return NotImplemented

    def __hash__(self):
        return hash((self.field, self._coefficients))

    def __repr__(self):
        return f"Poly({self.field!r}, {list(self._coefficients)})"

    def __str__(self):
        terms = []
        for power in range(len(self._coefficients) - 1, -1, -1):
            coefficient = self._coefficients[power]
            if coefficient == 0:
                continue
            variable = "" if power == 0 else "x" if power == 1 else f"x^{power}"
            if not variable:
                terms.append(str(coefficient))
            elif coefficient == 1:
                terms.append(variable)
            else:
                terms.append(f"{coefficient}*{variable}")
        return " + ".join(terms) or "0"

    def __add__(self, other):
        other = self._lift(other)
        return NotImplemented if other is None else self._binary("poly_add", self, other)

    __radd__ = __add__

    def __sub__(self, other):
        other = self._lift(other)
        return NotImplemented if other is None else self._binary("poly_sub", self, other)

    def __rsub__(self, other):
        other = self._lift(other)
        return NotImplemented if other is None else self._binary("poly_sub", other, self)

    def __mul__(self, other):
        other = self._lift(other)
        return NotImplemented if other is None else self._binary("poly_mul", self, other)

    __rmul__ = __mul__

    def __neg__(self):
        return self._binary("poly_sub", Poly(self.field), self)

    def __pos__(self):
        return self

    def __pow__(self, exponent):
        exponent = _natural("the exponent", exponent, 2**32)
        return self._make(_call("poly_pow", self.field, [self._coefficients], [exponent]))

    def __divmod__(self, other):
        other = self._lift(other)
        if other is None:
            return NotImplemented
        operands = [self._coefficients, other._coefficients]
        quotient, remainder = _call("poly_divmod", self.field, operands)
        return self._make(quotient), self._make(remainder)

    def __rdivmod__(self, other):
        other = self._lift(other)
        return NotImplemented if other is None else divmod(other, self)

    def __floordiv__(self, other):
        result = self.__divmod__(other)
        return result if result is NotImplemented else result[0]

    def __mod__(self, other):
        result = self.__divmod__(other)
        return result if result is NotImplemented else result[1]

    def __call__(self, point):
        field = self.field
        from . import _field_array

        if _field_array._BASE is not None and isinstance(point, _field_array._BASE):
            if point.field != field:
                raise InputError("evaluation points belong to a different field")
            import numpy as np

            shape = point.shape
            values = _call(
                "poly_evaluate", field,
                [self._coefficients, np.asarray(point).ravel().tolist()],
            )
            return type(point)(np.asarray(list(map(int, values)), dtype=object).reshape(shape),
                               dtype=point.dtype)
        if _scalar(point):
            (value,) = _call("poly_evaluate", field, [self._coefficients, [field._residue(point)]])
            return field._element(value)
        values = _call("poly_evaluate", field, [self._coefficients, field._residues(point)])
        return [field._element(value) for value in values]

    def gcd(self, other):
        """The monic greatest common divisor; zero for two zero polynomials."""
        return self._binary("poly_gcd", self, self._own(other))

    def lcm(self, other):
        """The monic least common multiple."""
        return self._binary("poly_lcm", self, self._own(other))

    def xgcd(self, other):
        """``(g, u, v)`` with ``g`` the monic gcd and ``g = u*self + v*other``."""
        operands = [self._coefficients, self._own(other)._coefficients]
        return tuple(self._make(part) for part in _call("poly_xgcd", self.field, operands))

    def factor(self):
        """The monic irreducible factors with their multiplicities, as ``(factor, multiplicity)``
        pairs by increasing degree. Their product, each to its multiplicity, times
        :meth:`leading_coefficient` is the polynomial. Empty for a constant; raises
        :class:`InputError` for zero."""
        factors = _call("poly_factor", self.field, [self._coefficients])
        factors = [(self._make(factor), multiplicity) for factor, multiplicity in factors]
        return sorted(factors, key=lambda pair: (pair[0].degree(), pair[0]._coefficients[::-1]))

    def factors(self):
        """The galois-style parallel lists of factors and multiplicities."""
        pairs = self.factor()
        return [factor for factor, _ in pairs], [multiplicity for _, multiplicity in pairs]

    def roots(self, multiplicity=False):
        """The distinct roots in the field, in increasing order. Raises :class:`InputError` for
        zero."""
        roots = _call("poly_roots", self.field, [self._coefficients])
        roots = [self.field._element(root) for root in sorted(map(int, roots))]
        if not multiplicity:
            return roots
        counts = {
            (-factor._coefficients[0]) % self.field.characteristic: count
            for factor, count in self.factor() if factor.degree() == 1
        }
        return roots, [counts[int(root)] for root in roots]

    def derivative(self, k=1):
        """The ``k``-th formal derivative, with derivative zero for constants."""
        k = operator.index(k)
        if k < 0:
            raise InputError("derivative order must be nonnegative")
        coefficients = list(self._coefficients)
        for _ in range(min(k, len(coefficients))):
            coefficients = [
                (degree * value) % self.field.characteristic
                for degree, value in enumerate(coefficients[1:], start=1)
            ]
        return Poly(self.field, coefficients)

    @classmethod
    def interpolate_arrays(cls, x, y, *, field):
        """Interpolate paired one-dimensional field arrays, rejecting duplicate abscissae."""
        from . import _field_array

        field = field if isinstance(field, GF) else GF(field)
        if field.degree > 1:
            from ._extension_polynomial import ExtensionPoly

            return ExtensionPoly.interpolate_arrays(x, y, field=field)
        if _field_array._BASE is None or not isinstance(x, _field_array._BASE) or not isinstance(
            y, _field_array._BASE
        ):
            raise TypeError("interpolation inputs must be field arrays")
        if x.field != field or y.field != field:
            raise InputError("interpolation arrays belong to a different field")
        if x.ndim != 1 or y.ndim != 1 or x.shape != y.shape:
            raise InputError("interpolation arrays must have matching one-dimensional shapes")
        import numpy as np

        return cls.interpolate(field, zip(np.asarray(x).tolist(), np.asarray(y).tolist()))

    def is_irreducible(self):
        """Whether the polynomial is irreducible. A constant is not."""
        return _call("poly_is_irreducible", self.field, [self._coefficients])

    def is_squarefree(self):
        """Whether no square of a nonconstant polynomial divides it. Zero is not squarefree."""
        return _call("poly_is_squarefree", self.field, [self._coefficients])

    def resultant(self, other):
        """The resultant with ``other``, an element: zero exactly when the two share a root over
        the algebraic closure."""
        operands = [self._coefficients, self._own(other)._coefficients]
        return self.field._element(_call("poly_resultant", self.field, operands))

    def discriminant(self):
        """The discriminant, an element: zero exactly when the polynomial has a repeated root
        over the algebraic closure."""
        return self.field._element(_call("poly_discriminant", self.field, [self._coefficients]))

    def inverse_mod(self, modulus):
        """The inverse modulo ``modulus``, of degree below it. Raises ``ZeroDivisionError`` when
        the two share a factor."""
        return self._binary("poly_inverse_mod", self, self._own(modulus))

    def pow_mod(self, exponent, modulus):
        """``self^exponent`` modulo ``modulus``, for a nonnegative exponent of any size."""
        exponent = operator.index(exponent)
        if exponent < 0:
            raise InputError(f"the exponent must not be negative, not {exponent}")
        operands = [self._coefficients, self._own(modulus)._coefficients]
        return self._make(_call("poly_pow_mod", self.field, operands, [exponent]))


def _integers(texts):
    return [int(text) for text in texts]


class Matrix:
    """A matrix over a prime field, from its rows: ``Matrix(GF(13), [[1, 2], [3, 4]])``.

    ``M[i, j]`` is an entry. ``*`` multiplies by a matrix, by a scalar, or by a list as a column
    vector, giving a list.
    """

    __slots__ = ("field", "shape", "_entries")

    def __init__(self, field, rows):
        if not isinstance(field, GF):
            field = GF(field)
        rows = [field._residues(row) for row in rows]
        columns = len(rows[0]) if rows else 0
        if any(len(row) != columns for row in rows):
            raise InputError("the rows of a matrix have one length")
        entries = tuple(entry for row in rows for entry in row)
        self._set(field, (len(rows), columns), entries)

    def _set(self, field, shape, entries):
        object.__setattr__(self, "field", field)
        object.__setattr__(self, "shape", shape)
        object.__setattr__(self, "_entries", entries)

    def __setattr__(self, name, value):
        raise AttributeError("a matrix is immutable")

    @classmethod
    def _of(cls, field, shape, entries):
        matrix = object.__new__(cls)
        matrix._set(field, tuple(shape), tuple(entries))
        return matrix

    @classmethod
    def identity(cls, field, n):
        """The ``n`` by ``n`` identity."""
        field = GF(field)
        n = _natural("n", n, 2**32)
        return cls._of(field, (n, n), (int(i == j) for i in range(n) for j in range(n)))

    def _read(self, answer):
        rows, columns, entries = answer
        return Matrix._of(self.field, (rows, columns), _integers(entries))

    def _own(self, other):
        if not isinstance(other, Matrix):
            raise TypeError(f"expected a matrix over {self.field!r}, not {other!r}")
        if other.field != self.field:
            raise InputError(f"a matrix over {other.field!r} is not over {self.field!r}")
        return other

    def _unary(self, operation, integers=()):
        return _call(operation, self.field, [self._entries], [*self.shape, *integers])

    def _binary(self, operation, other):
        integers = [*self.shape, *other.shape]
        return self._read(_call(operation, self.field, [self._entries, other._entries], integers))

    def _column(self, vector):
        """A list as a column vector."""
        entries = self.field._residues(vector)
        return Matrix._of(self.field, (len(entries), 1), entries)

    def rows(self):
        """The rows, as lists of field elements."""
        _, columns = self.shape
        elements = [FieldElement(self.field, entry) for entry in self._entries]
        return [elements[i * columns : (i + 1) * columns] for i in range(self.shape[0])]

    def __getitem__(self, index):
        i, j = (operator.index(part) for part in index)
        rows, columns = self.shape
        if not (0 <= i < rows and 0 <= j < columns):
            raise IndexError(f"({i}, {j}) is outside a {rows} x {columns} matrix")
        return FieldElement(self.field, self._entries[i * columns + j])

    def __eq__(self, other):
        if not isinstance(other, Matrix):
            return NotImplemented
        theirs = (other.field, other.shape, other._entries)
        return (self.field, self.shape, self._entries) == theirs

    def __hash__(self):
        return hash((self.field, self.shape, self._entries))

    def __repr__(self):
        rows = [[int(entry) for entry in row] for row in self.rows()]
        return f"Matrix({self.field!r}, {rows})"

    def __str__(self):
        width = max((len(str(entry)) for entry in self._entries), default=0)
        lines = (" ".join(str(entry).rjust(width) for entry in row) for row in self.rows())
        return "\n".join(f"[{line}]" for line in lines)

    def transpose(self):
        """The transpose."""
        rows, columns = self.shape
        entries = (self._entries[i * columns + j] for j in range(columns) for i in range(rows))
        return Matrix._of(self.field, (columns, rows), entries)

    def __add__(self, other):
        if not isinstance(other, Matrix):
            return NotImplemented
        return self._binary("matrix_add", self._own(other))

    def __sub__(self, other):
        if not isinstance(other, Matrix):
            return NotImplemented
        return self._binary("matrix_sub", self._own(other))

    def __neg__(self):
        return self * -1

    def __mul__(self, other):
        if isinstance(other, Matrix):
            return self._binary("matrix_mul", self._own(other))
        if _scalar(other):
            operands = [self._entries, [self.field._residue(other)]]
            return self._read(_call("matrix_scale", self.field, operands, self.shape))
        if isinstance(other, (list, tuple)):
            return self._binary("matrix_mul", self._column(other)).entries()
        return NotImplemented

    __matmul__ = __mul__

    def __rmul__(self, other):
        return self * other if _scalar(other) else NotImplemented

    def __pow__(self, exponent):
        """A nonnegative power of a square matrix."""
        exponent = _natural("the exponent", exponent)
        return self._read(self._unary("matrix_pow", [exponent]))

    def entries(self):
        """Every entry as a field element, row after row."""
        return [FieldElement(self.field, entry) for entry in self._entries]

    def rank(self):
        """The rank."""
        return int(self._unary("matrix_rank"))

    def det(self):
        """The determinant, an element. Raises :class:`InputError` unless the matrix is square."""
        return self.field._element(self._unary("matrix_det"))

    def inverse(self):
        """The inverse. Raises ``ZeroDivisionError`` for a singular matrix, and
        :class:`InputError` unless the matrix is square."""
        return self._read(self._unary("matrix_inverse"))

    def kernel(self):
        """A basis of the right kernel, every ``v`` with ``M * v = 0``, as the rows of a matrix in
        reduced row echelon form. A trivial kernel is a matrix of no rows."""
        return self._read(self._unary("matrix_kernel"))

    def left_kernel(self):
        """A basis of the left kernel, every ``w`` with ``w * M = 0``, as the rows of a matrix in
        reduced row echelon form."""
        return self._read(self._unary("matrix_left_kernel"))

    def row_space(self):
        """The basis of the row space in reduced row echelon form, as rows."""
        return self._read(self._unary("matrix_row_space"))

    def column_space(self):
        """The basis of the column space, the image of ``v -> M * v``, in reduced row echelon
        form, as rows."""
        return self._read(self._unary("matrix_column_space"))

    def solve(self, b):
        """One solution ``x`` of ``M * x = b``, or ``None`` if there is none.

        ``b`` is a list, and so is the answer; or a matrix of right-hand sides, one a column,
        and the answer is the matrix ``X`` with ``M * X = b``. When there are several solutions
        this is the one that is zero at the non-pivot columns, and every other is it plus a
        combination of the rows of :meth:`kernel`.
        """
        vector = not isinstance(b, Matrix)
        b = self._column(b) if vector else self._own(b)
        answer = _call(
            "matrix_solve", self.field, [self._entries, b._entries], [*self.shape, *b.shape]
        )
        if answer is None:
            return None
        solution = self._read(answer)
        return solution.entries() if vector else solution

    def charpoly(self):
        """The characteristic polynomial ``det(x*I - M)``, a :class:`Poly`."""
        return Poly(self.field, _integers(self._unary("matrix_charpoly")))

    def minpoly(self):
        """The minimal polynomial: the monic polynomial of least degree that vanishes at the
        matrix."""
        return Poly(self.field, _integers(self._unary("matrix_minpoly")))

    def eigenvalues(self):
        """The distinct eigenvalues in the field, in increasing order."""
        values = sorted(map(int, self._unary("matrix_eigenvalues")))
        return [self.field._element(value) for value in values]
