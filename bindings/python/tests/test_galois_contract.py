"""Existing calls whose semantics the galois migration must preserve."""

import pytest

from zeebra import GF, InputError, Matrix, Poly, PolynomialRing


def test_existing_gf_scalar_matrix_polynomial_and_ring_calls():
    field = GF(13)
    assert int(field(14)) == 1
    assert int(field(5) + field(9)) == 1
    assert Poly(field, [1, 0, 2]).coefficients() == [1, 0, 2]
    matrix = Matrix(field, [[1, 2], [3, 4]])
    assert int(matrix[0, 1]) == 2
    assert [int(entry) for entry in matrix.rows()[0]] == [1, 2]
    extension = GF(2, 2)
    assert extension.order == 4
    assert PolynomialRing(extension, ["x", "y"]).field == extension


def test_existing_gf_order_and_degree_meanings():
    assert GF(2, 8).order == 256
    with pytest.raises(InputError, match="not prime"):
        GF(256)
