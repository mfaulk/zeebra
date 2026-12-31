"""Array entry conversion for the existing Rust-backed extension polynomial ring."""

from . import InputError
from ._algebra import GF, Poly
from ._rings import PolynomialRing


def _ring(field):
    return PolynomialRing(field, ["x"])


def _element(ring, field, encoded):
    encoded = int(encoded)
    if not 0 <= encoded < field.order:
        raise ValueError(f"field array entry {encoded} is outside [0, {field.order})")
    digits = []
    for _ in range(field.degree):
        encoded, digit = divmod(encoded, field.characteristic)
        digits.append(digit)
    return ring([(digits, (0,))])


def _integer(element, field):
    terms = element.terms()
    if not terms:
        return 0
    coefficient, exponents = terms[0]
    if any(exponents):
        raise AssertionError("field operation returned a nonconstant polynomial")
    return sum(int(digit) * field.characteristic**i
               for i, digit in enumerate(coefficient))


def _power(value, exponent, field, ring):
    if exponent < 0:
        if not value:
            raise ZeroDivisionError("division by zero in a field array")
        value = _power(value, field.order - 2, field, ring)
        exponent = -exponent
    result = ring.one
    while exponent:
        if exponent & 1:
            result = result * value
        exponent >>= 1
        if exponent:
            value = value * value
    return result


def operate(operation, field, left, right=None, exponents=None):
    """Apply one array operation through the ring's Rust scalar arithmetic."""
    ring = _ring(field)
    result = []
    for index, encoded in enumerate(left):
        a = _element(ring, field, encoded)
        b = None if right is None else _element(ring, field, right[index])
        if operation == "add":
            value = a + b
        elif operation == "sub":
            value = a - b
        elif operation == "mul":
            value = a * b
        elif operation == "neg":
            value = -a
        elif operation == "reciprocal":
            value = _power(a, -1, field, ring)
        elif operation == "div":
            value = a * _power(b, -1, field, ring)
        elif operation == "pow_each":
            value = _power(a, exponents[index], field, ring)
        else:
            raise AssertionError(f"unknown extension operation {operation}")
        result.append(_integer(value, field))
    return result


def fold(operation, field, values, length, segments, *, cumulative=False, initial=None):
    ring = _ring(field)
    identity = ring.one if operation == "mul" else ring.zero
    result = []
    for segment in range(segments):
        value = identity if initial is None else _element(ring, field, initial)
        for encoded in values[segment * length:(segment + 1) * length]:
            entry = _element(ring, field, encoded)
            value = value * entry if operation == "mul" else value + entry
            if cumulative:
                result.append(_integer(value, field))
        if not cumulative:
            result.append(_integer(value, field))
    return result


def trace_norm(field, encoded, *, norm):
    ring = _ring(field)
    value = _element(ring, field, encoded)
    answer = ring.one if norm else ring.zero
    for _ in range(field.degree):
        answer = answer * value if norm else answer + value
        value = _power(value, field.characteristic, field, ring)
    result = _integer(answer, field)
    if result >= field.characteristic:
        raise AssertionError("trace or norm did not land in the base field")
    return result


def minimal_polynomial(field, encoded):
    ring = _ring(field)
    value = _element(ring, field, encoded)
    orbit = []
    while value not in orbit:
        orbit.append(value)
        value = _power(value, field.characteristic, field, ring)
    coefficients = [ring.one]
    for root in orbit:
        next_coefficients = [ring.zero] * (len(coefficients) + 1)
        for index, coefficient in enumerate(coefficients):
            next_coefficients[index] = next_coefficients[index] - root * coefficient
            next_coefficients[index + 1] = next_coefficients[index + 1] + coefficient
        coefficients = next_coefficients
    encoded_coefficients = [_integer(coefficient, field) for coefficient in coefficients]
    if any(value >= field.characteristic for value in encoded_coefficients):
        raise AssertionError("minimal polynomial did not land in the base field")
    return Poly(GF(field.characteristic), encoded_coefficients)
