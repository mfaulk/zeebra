"""Univariate extension-field polynomials on the Rust-backed ring coefficient encoding."""

import itertools
import operator

from . import InputError, UnsupportedError
from ._extension_array import _element, _integer, _power, _ring


class ExtensionPoly:
    """Ascending coefficients, with galois-style explicit order conversion."""

    def __init__(self, field, coefficients=()):
        from ._algebra import GF, _polynomial_array_input

        self.field = field if isinstance(field, GF) else GF(field)
        if self.field.degree == 1:
            raise InputError("ExtensionPoly needs an extension field")
        _polynomial_array_input(coefficients, self.field)
        self.ring = _ring(self.field)
        self._values = [_element(self.ring, self.field, int(value)) for value in coefficients]
        self._trim()

    @classmethod
    def _from(cls, original, values):
        result = object.__new__(cls)
        result.field, result.ring = original.field, original.ring
        result._values = list(values)
        result._trim()
        return result

    def _trim(self):
        while self._values and not self._values[-1]:
            self._values.pop()

    def _own(self, other):
        if isinstance(other, ExtensionPoly):
            if other.field != self.field:
                raise InputError("polynomials belong to different fields")
            return self._from(self, [_element(self.ring, self.field, value)
                                     for value in other._encoded()])
        if isinstance(other, (int,)) or (hasattr(other, "ndim") and other.ndim == 0):
            if hasattr(other, "field") and other.field != self.field:
                raise InputError("scalar belongs to a different field")
            return self._from(self, [_element(self.ring, self.field, int(other))])
        return NotImplemented

    def _encoded(self):
        return [_integer(value, self.field) for value in self._values]

    def degree(self):
        return len(self._values) - 1

    def coefficients(self, order="asc"):
        if order not in ("asc", "desc"):
            raise InputError("coefficient order must be 'asc' or 'desc'")
        from ._field_array import field_array_class

        values = self._encoded()
        return [field_array_class(self.field)(value) for value in (
            values if order == "asc" else reversed(values))]

    def as_array(self, order="desc", dtype=None):
        from ._field_array import field_array_class

        values = [int(value) for value in self.coefficients(order)] or [0]
        return field_array_class(self.field)(values, dtype=dtype)

    @property
    def coeffs(self):
        return self.as_array()

    def leading_coefficient(self):
        from ._field_array import field_array_class

        return field_array_class(self.field)(self._encoded()[-1] if self._values else 0)

    def __getitem__(self, power):
        from ._field_array import field_array_class

        power = operator.index(power)
        if power < 0:
            raise IndexError("polynomial powers must be nonnegative")
        return field_array_class(self.field)(self._encoded()[power]
                                             if power < len(self._values) else 0)

    def __bool__(self):
        return bool(self._values)

    def __eq__(self, other):
        return isinstance(other, ExtensionPoly) and self.field == other.field and (
            self._encoded() == other._encoded())

    def __repr__(self):
        return f"ExtensionPoly({self.field!r}, {self._encoded()!r})"

    def __add__(self, other):
        other = self._own(other)
        if other is NotImplemented:
            return NotImplemented
        size = max(len(self._values), len(other._values))
        zero = self.ring.zero
        return self._from(self, [(self._values[i] if i < len(self._values) else zero) +
                                 (other._values[i] if i < len(other._values) else zero)
                                 for i in range(size)])

    __radd__ = __add__

    def __neg__(self):
        return self._from(self, [-value for value in self._values])

    def __sub__(self, other):
        other = self._own(other)
        return NotImplemented if other is NotImplemented else self + -other

    def __rsub__(self, other):
        other = self._own(other)
        return NotImplemented if other is NotImplemented else other - self

    def __mul__(self, other):
        other = self._own(other)
        if other is NotImplemented:
            return NotImplemented
        if not self or not other:
            return self._from(self, [])
        values = [self.ring.zero for _ in range(self.degree() + other.degree() + 1)]
        for i, a in enumerate(self._values):
            for j, b in enumerate(other._values):
                values[i + j] = values[i + j] + a * b
        return self._from(self, values)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        exponent = operator.index(exponent)
        if exponent < 0:
            raise InputError("polynomial exponent must be nonnegative")
        result = self._from(self, [self.ring.one])
        factor = self
        while exponent:
            if exponent & 1:
                result = result * factor
            exponent >>= 1
            if exponent:
                factor = factor * factor
        return result

    def __divmod__(self, other):
        other = self._own(other)
        if other is NotImplemented:
            return NotImplemented
        if not other:
            raise ZeroDivisionError("polynomial division by zero")
        remainder = list(self._values)
        quotient = [self.ring.zero for _ in range(max(0, len(remainder) - len(other._values) + 1))]
        inverse = _power(other._values[-1], -1, self.field, self.ring)
        while len(remainder) >= len(other._values) and remainder:
            offset = len(remainder) - len(other._values)
            factor = remainder[-1] * inverse
            quotient[offset] = factor
            for index, value in enumerate(other._values):
                remainder[offset + index] = remainder[offset + index] - factor * value
            while remainder and not remainder[-1]:
                remainder.pop()
        return self._from(self, quotient), self._from(self, remainder)

    def __floordiv__(self, other):
        return divmod(self, other)[0]

    def __mod__(self, other):
        return divmod(self, other)[1]

    def __call__(self, points):
        from ._field_array import field_array_class
        import numpy as np

        cls = field_array_class(self.field)
        if isinstance(points, np.ndarray):
            if type(points) is not cls:
                raise InputError("evaluation points belong to a different field")
            raw = np.asarray(points)
            values = [self._evaluate(int(point)) for point in raw.flat]
            return cls(np.asarray(values, dtype=object).reshape(raw.shape))
        return cls(self._evaluate(operator.index(points)))

    def _evaluate(self, encoded):
        point = _element(self.ring, self.field, encoded)
        value = self.ring.zero
        for coefficient in reversed(self._values):
            value = value * point + coefficient
        return _integer(value, self.field)

    @classmethod
    def interpolate_arrays(cls, x, y, *, field):
        from ._field_array import field_array_class
        import numpy as np

        F = field_array_class(field)
        if type(x) is not F or type(y) is not F:
            raise InputError("interpolation arrays belong to a different field")
        if x.ndim != 1 or y.ndim != 1 or x.shape != y.shape:
            raise InputError("interpolation arrays must have matching one-dimensional shapes")
        xs, ys = np.asarray(x).tolist(), np.asarray(y).tolist()
        if len(set(xs)) != len(xs):
            raise InputError("interpolation abscissae must be distinct")
        answer = cls(field)
        for index, coordinate in enumerate(xs):
            term = cls(field, [ys[index]])
            denominator = answer.ring.one
            xi = _element(answer.ring, answer.field, coordinate)
            for other_index, other in enumerate(xs):
                if index == other_index:
                    continue
                xj = _element(answer.ring, answer.field, other)
                term = term * answer._from(answer, [-xj, answer.ring.one])
                denominator = denominator * (xi - xj)
            term = term * _integer(_power(denominator, -1, answer.field, answer.ring), answer.field)
            answer = answer + term
        return answer

    def roots(self, multiplicity=False):
        from ._field_array import field_array_class

        if not self:
            raise InputError("zero polynomial has every field element as a root")
        if self.field.order > 65536:
            raise UnsupportedError("extension polynomial root search supports orders up to 65536")
        F = field_array_class(self.field)
        roots = [F(value) for value in range(self.field.order) if self._evaluate(value) == 0]
        if not multiplicity:
            return roots
        counts = []
        for root in roots:
            factor = self._from(self, [-_element(self.ring, self.field, int(root)), self.ring.one])
            quotient, count = self, 0
            while quotient:
                next_quotient, remainder = divmod(quotient, factor)
                if remainder:
                    break
                quotient, count = next_quotient, count + 1
            counts.append(count)
        return roots, counts

    def factor(self):
        if not self:
            raise InputError("zero polynomial cannot be factored")
        if self.degree() <= 0:
            return []
        if self.field.order ** (self.degree() // 2) > 100000:
            raise UnsupportedError("extension polynomial factor search exceeds 100000 candidates")
        inverse = _power(self._values[-1], -1, self.field, self.ring)
        remainder = self._from(self, [value * inverse for value in self._values])
        factors = []
        for degree in range(1, self.degree() // 2 + 1):
            for coefficients in itertools.product(range(self.field.order), repeat=degree):
                candidate = self._from(self, [_element(self.ring, self.field, value)
                                               for value in coefficients] + [self.ring.one])
                count = 0
                while remainder.degree() >= degree:
                    quotient, leftover = divmod(remainder, candidate)
                    if leftover:
                        break
                    remainder, count = quotient, count + 1
                if count:
                    factors.append((candidate, count))
                if remainder.degree() <= 0:
                    break
            if remainder.degree() <= 0:
                break
        if remainder.degree() > 0:
            factors.append((remainder, 1))
        return sorted(factors, key=lambda pair: (pair[0].degree(), pair[0]._encoded()[::-1]))

    def factors(self):
        pairs = self.factor()
        return [factor for factor, _ in pairs], [multiplicity for _, multiplicity in pairs]

    def is_irreducible(self):
        return self.degree() > 0 and self.factor() == [(self, 1)]

    def gcd(self, other):
        other = self._own(other)
        if other is NotImplemented:
            return NotImplemented
        left, right = self, other
        while right:
            left, right = right, left % right
        if not left:
            return left
        inverse = _power(left._values[-1], -1, self.field, self.ring)
        return self._from(self, [value * inverse for value in left._values])

    def lcm(self, other):
        other = self._own(other)
        if other is NotImplemented:
            return NotImplemented
        if not self or not other:
            return self._from(self, [])
        product = (self // self.gcd(other)) * other
        inverse = _power(product._values[-1], -1, self.field, self.ring)
        return self._from(self, [value * inverse for value in product._values])

    def derivative(self, k=1):
        k = operator.index(k)
        if k < 0:
            raise InputError("derivative order must be nonnegative")
        values = list(self._values)
        for _ in range(min(k, len(values))):
            values = [value * self.ring(i % self.field.characteristic)
                      for i, value in enumerate(values[1:], start=1)]
        return self._from(self, values)

    def is_squarefree(self):
        return bool(self) and self.gcd(self.derivative()).degree() == 0
