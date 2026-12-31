"""Explicit coefficient order and field-array polynomial conversion (#2678)."""

import numpy as np
import pytest

from zeebra import GF, InputError, Poly, field_array_class


def residues(values):
    return [int(value) for value in values]


def test_legacy_and_descending_construction():
    field = GF(13)
    legacy = Poly(field, [2, 0, 1])
    assert Poly.from_coefficients([1, 0, 2], field=field) == legacy
    assert Poly.from_coefficients([2, 0, 1], field=field, order="asc") == legacy
    assert residues(legacy.coefficients()) == [2, 0, 1]
    assert residues(legacy.coefficients(order="desc")) == [1, 0, 2]
    assert Poly.from_coefficients([0, 0, 1, 0, 2], field=field) == legacy
    assert Poly.from_coefficients([7], field=field).degree() == 0
    assert Poly.from_coefficients([0], field=field) == Poly.Zero(field)
    assert Poly.from_coefficients([], field=field) == Poly.Zero(field)
    assert Poly.Identity(field) == Poly(field, [0, 1])
    assert Poly.One(field) == Poly(field, [1])


def test_sparse_roots_and_random():
    field = GF(13)
    assert Poly.Degrees([3, 0], [2, 5], field=field) == Poly(field, [5, 0, 0, 2])
    assert Poly.Degrees([], field=field) == Poly.Zero(field)
    assert Poly.Roots([1, 2], field=field) == Poly(field, [2, 10, 1])
    assert Poly.Roots([], field=field) == Poly.One(field)
    first = Poly.Random(5, field=field, seed=42)
    assert first == Poly.Random(5, field=field, seed=42)
    assert first.degree() == 5
    with pytest.raises(InputError, match="distinct"):
        Poly.Degrees([2, 2], field=field)
    with pytest.raises(InputError, match="different lengths"):
        Poly.Degrees([1], [1, 2], field=field)
    with pytest.raises(InputError, match="nonnegative"):
        Poly.Random(-1, field=field)


@pytest.mark.parametrize("order", ["asc", "desc"])
def test_array_roundtrip_and_mismatch(order):
    field = GF(13)
    polynomial = Poly(field, [2, 0, 1])
    array = polynomial.as_array(order=order)
    assert isinstance(array, field_array_class(13))
    assert Poly.from_coefficients(array, field=field, order=order) == polynomial
    np.testing.assert_array_equal(np.asarray(array),
                                  [2, 0, 1] if order == "asc" else [1, 0, 2])
    assert Poly.Zero(field).as_array(order=order).tolist() == [0]
    with pytest.raises(InputError, match="different field"):
        Poly.from_coefficients(field_array_class(17)([1, 2]), field=field)
    with pytest.raises(InputError, match="different field"):
        Poly.Degrees([1], field_array_class(17)([2]), field=field)
    with pytest.raises(InputError, match="one-dimensional"):
        Poly.from_coefficients(field_array_class(13)([[1, 2]]), field=field)
    with pytest.raises(InputError, match="one-dimensional"):
        Poly.from_coefficients(np.array([[1, 2]]), field=field)
    with pytest.raises(InputError, match="order"):
        Poly.from_coefficients([1, 2], field=field, order="reverse")


def test_galois_descending_reference():
    galois = pytest.importorskip("galois")
    reference = galois.Poly([1, 0, 2], field=galois.GF(13))
    polynomial = Poly.from_coefficients([1, 0, 2], field=GF(13))
    assert residues(polynomial.coefficients(order="desc")) == reference.coeffs.tolist()
