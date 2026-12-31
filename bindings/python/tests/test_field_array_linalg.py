"""Exact matrix products and NumPy linear algebra for field arrays (#2676)."""

import numpy as np
import pytest

from zeebra import InputError, field_array_class


def raw(array):
    return np.asarray(array).tolist()


def test_products_vectors_rectangles_and_views():
    field = field_array_class(13)
    left = field([[1, 2, 3], [4, 5, 6]])
    right = field([[1, 0], [0, 1], [1, 1]])
    assert raw(left @ right) == [[4, 5], [10, 11]]
    assert raw(np.dot(left, right)) == [[4, 5], [10, 11]]
    assert raw(field([1, 2]) @ field([2, 3])) == 8
    assert raw(left @ field([1, 2, 3])) == [1, 6]
    assert raw(field([1, 2]) @ left) == [9, 12, 2]
    assert raw(right.T @ left.T) == raw((left @ right).T)
    assert (field.Zeros((0, 2)) @ field.Zeros((2, 3))).shape == (0, 3)
    assert raw(field.Zeros((2, 0)) @ field.Zeros((0, 3))) == [[0, 0, 0], [0, 0, 0]]


def test_rank_det_inverse_solve_and_power():
    field = field_array_class(13)
    matrix = field([[1, 2], [3, 4]])
    assert np.linalg.matrix_rank(matrix) == 2
    assert np.linalg.matrix_rank(field([0, 1])) == 1
    assert np.linalg.matrix_rank(field([[1, 2, 3], [0, 1, 4]])) == 2
    assert raw(np.linalg.det(matrix)) == 11
    assert raw(np.linalg.inv(matrix)) == [[11, 1], [8, 6]]
    assert raw(np.linalg.solve(matrix, field([1, 2]))) == [0, 7]
    assert raw(np.linalg.solve(matrix, field([[1, 0], [0, 1]]))) == [[11, 1], [8, 6]]
    assert raw(np.linalg.matrix_power(matrix, 2)) == [[7, 10], [2, 9]]
    assert raw(np.linalg.matrix_power(matrix, -1)) == [[11, 1], [8, 6]]
    assert raw(matrix @ np.linalg.inv(matrix)) == [[1, 0], [0, 1]]
    empty = field.Zeros((0, 0))
    assert np.linalg.matrix_rank(empty) == 0
    assert raw(np.linalg.det(empty)) == 1
    assert np.linalg.inv(empty).shape == (0, 0)
    assert np.linalg.solve(empty, field.Zeros((0,))).shape == (0,)


def test_singular_shapes_and_output_overlap():
    field = field_array_class(13)
    matrix = field([[1, 2], [3, 4]])
    np.matmul(matrix, matrix, out=matrix)
    assert raw(matrix) == [[7, 10], [2, 9]]
    singular = field([[1, 2], [2, 4]])
    with pytest.raises(np.linalg.LinAlgError, match="singular"):
        np.linalg.inv(singular)
    with pytest.raises(np.linalg.LinAlgError, match="singular"):
        np.linalg.solve(singular, field([1, 2]))
    with pytest.raises(np.linalg.LinAlgError, match="square"):
        np.linalg.det(field([[1, 2, 3]]))
    with pytest.raises(ValueError, match="core dimensions"):
        field([[1, 2]]) @ field([[1, 2]])
    with pytest.raises(InputError, match="different fields"):
        field([1, 2]) @ field_array_class(17)([1, 2])
    with pytest.raises(TypeError, match="one- and two-dimensional"):
        np.matmul(field.Zeros((2, 2, 2)), field.Zeros((2, 2, 2)))


def test_galois_reference():
    galois = pytest.importorskip("galois")
    field, reference = field_array_class(13), galois.GF(13)
    values = [[1, 2], [3, 4]]
    local, other = field(values), reference(values)
    assert raw(local @ local) == raw(other @ other)
    assert np.linalg.matrix_rank(local) == np.linalg.matrix_rank(other)
    for operation in (np.linalg.det, np.linalg.inv):
        assert raw(operation(local)) == raw(operation(other))
    assert raw(np.linalg.solve(local, field([1, 2]))) == raw(
        np.linalg.solve(other, reference([1, 2]))
    )
