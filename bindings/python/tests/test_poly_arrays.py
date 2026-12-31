"""Polynomial operations and one-call evaluation on field arrays (#2679)."""

import numpy as np
import pytest

from zeebra import GF, FieldElement, InputError, Poly, field_array_class


def raw(array):
    return np.asarray(array).tolist()


def test_array_evaluation_shape_zero_and_field_identity(monkeypatch):
    field = GF(13)
    polynomial = Poly.from_coefficients([2, 0, 1], field=field)
    points = field_array_class(13)([[0, 1], [2, 3]])
    expected = [[1, 3], [9, 6]]
    assert raw(polynomial(points)) == expected
    assert polynomial(points).shape == points.shape
    assert raw(Poly.Zero(field)(points)) == [[0, 0], [0, 0]]
    assert Poly.Zero(field)(field_array_class(13).Zeros((0, 2))).shape == (0, 2)
    assert raw(polynomial(field_array_class(13)(2))) == 9
    with pytest.raises(InputError, match="different field"):
        polynomial(field_array_class(17)([1, 2]))

    def no_scalar_objects(*args, **kwargs):
        raise AssertionError("array evaluation constructed a FieldElement")

    monkeypatch.setattr(FieldElement, "__init__", no_scalar_objects)
    assert raw(polynomial(points)) == expected


def test_derivative_factor_roots_and_interpolation():
    field = GF(13)
    x = Poly.Identity(field)
    polynomial = (x - 1) ** 2 * (x - 3)
    roots, counts = polynomial.roots(multiplicity=True)
    assert [int(root) for root in roots] == [1, 3]
    assert counts == [2, 1]
    factors, multiplicities = polynomial.factors()
    rebuilt = Poly.One(field)
    for factor, count in zip(factors, multiplicities):
        rebuilt *= factor**count
    assert rebuilt * polynomial.leading_coefficient() == polynomial
    assert polynomial.derivative() == 3 * x**2 - 10 * x + 7
    assert polynomial.derivative(0) == polynomial
    assert polynomial.derivative(4) == Poly.Zero(field)
    assert polynomial.gcd(polynomial.derivative()) == x - 1
    assert polynomial.is_irreducible() is False

    points = field_array_class(13)([0, 1, 2, 3])
    values = polynomial(points)
    assert Poly.interpolate_arrays(points, values, field=field) == polynomial
    with pytest.raises(InputError):
        Poly.interpolate_arrays(field_array_class(13)([1, 1]),
                                field_array_class(13)([2, 3]), field=field)
    with pytest.raises(InputError, match="matching"):
        Poly.interpolate_arrays(points, field_array_class(13)([1]), field=field)


def test_galois_vector_evaluation_and_factor_reconstruction():
    galois = pytest.importorskip("galois")
    field, reference = GF(13), galois.GF(13)
    polynomial = Poly.from_coefficients([1, 0, 2], field=field)
    counterpart = galois.Poly([1, 0, 2], field=reference)
    points = [[0, 1, 2], [3, 4, 5]]
    assert raw(polynomial(field_array_class(13)(points))) == raw(counterpart(reference(points)))
    assert raw(polynomial.coeffs) == counterpart.coeffs.tolist()
