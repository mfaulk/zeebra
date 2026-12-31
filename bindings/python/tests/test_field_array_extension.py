import numpy as np
import pytest

from zeebra import GF, InputError, PolynomialRing, field_array_class


def _ring_value(field, number):
    ring = PolynomialRing(field, "x")
    digits = []
    for _ in range(field.degree):
        number, digit = divmod(int(number), field.characteristic)
        digits.append(digit)
    return ring([(digits, (0,))])


def _encoded(element, prime):
    terms = element.terms()
    return 0 if not terms else sum(int(digit) * prime**i
                                   for i, digit in enumerate(terms[0][0]))


def test_extension_defaults_and_scalar_array_arithmetic():
    F = field_array_class(256)
    assert F is field_array_class(2, 8)
    assert F.modulus == F.field.modulus
    a = F([[1, 2, 3], [128, 255, 0]])
    b = F([2, 3, 4])
    for operation in (np.add, np.subtract, np.multiply, np.divide):
        if operation is np.divide:
            left = a + F.Ones(a.shape)
        else:
            left = a
        result = operation(left, b)
        assert type(result) is F
        for i in range(2):
            for j in range(3):
                x = _ring_value(F.field, int(left[i, j]))
                y = _ring_value(F.field, int(b[j]))
                if operation is np.add:
                    expected = x + y
                elif operation is np.subtract:
                    expected = x - y
                elif operation is np.multiply:
                    expected = x * y
                else:
                    expected = x * y**(F.order - 2)
                assert int(result[i, j]) == _encoded(expected, F.characteristic)
    assert (a**2).tolist() == (a * a).tolist()


def test_odd_extension_custom_modulus_and_reductions():
    F = field_array_class(GF(3, 2, modulus=[1, 0, 1]))
    G = field_array_class(GF(3, 2))
    a = F([[3, 4], [7, 8]])
    assert np.sum(a, axis=0).tolist() == (a[0] + a[1]).tolist()
    assert np.prod(a, axis=1).tolist() == (a[:, 0] * a[:, 1]).tolist()
    assert np.cumsum(a, axis=0)[1].tolist() == (a[0] + a[1]).tolist()
    assert np.cumprod(a, axis=1)[:, 1].tolist() == (a[:, 0] * a[:, 1]).tolist()
    with pytest.raises(InputError, match="different fields"):
        _ = a + G([1, 2])


def test_trace_norm_minimal_polynomial_and_distinct_fields():
    F = field_array_class(GF(3, 2))
    values = F([0, 1, 3, 4, 7])
    trace = F.Trace(values)
    norm = F.Norm(values)
    assert trace.shape == norm.shape == values.shape
    assert trace.field == norm.field == GF(3)
    for i, encoded in enumerate(values.tolist()):
        element = _ring_value(F.field, encoded)
        conjugate = element**3
        assert int(trace[i]) == _encoded(element + conjugate, 3)
        assert int(norm[i]) == _encoded(element * conjugate, 3)
        polynomial = F.MinimalPolynomial(int(encoded))
        assert 1 <= polynomial.degree() <= F.degree
        assert not sum((int(c) * element**i for i, c in
                        enumerate(polynomial.coefficients())), element.ring.zero)


def test_extension_vector_conversions_and_empty_batches():
    F = field_array_class(3, 2)
    values = F([[0, 1, 3], [4, 8, 7]])[:, ::2]
    vectors = F.Vector(values)
    assert vectors.field == GF(3)
    assert vectors.shape == (2, 2, 2)
    assert vectors.tolist() == [[[0, 0], [0, 1]], [[1, 1], [1, 2]]]
    assert F.FromVector(vectors).tolist() == values.tolist()
    assert F.FromVector(field_array_class(3).Zeros((0, 2))).shape == (0,)
    with pytest.raises(InputError, match="base field"):
        F.FromVector(field_array_class(5)([[1, 2]]))
    with pytest.raises(InputError, match="coordinates"):
        F.FromVector(field_array_class(3)([[1]]))
    with pytest.raises(InputError, match="degree 9"):
        field_array_class(2, 9)
