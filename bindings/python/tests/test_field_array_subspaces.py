"""RREF and right/left subspace orientation (#2677)."""

import numpy as np
import pytest

from zeebra import field_array_class


def raw(array):
    return np.asarray(array).tolist()


def test_rectangular_rank_deficient_and_rank_nullity():
    field = field_array_class(13)
    matrix = field([[1, 2, 3], [2, 4, 6], [0, 1, 1]])
    assert raw(matrix.row_reduce()) == [[1, 0, 1], [0, 1, 1], [0, 0, 0]]
    assert matrix.row_space().shape == (2, 3)
    assert matrix.column_space().shape == (2, 3)
    right = matrix.null_space()
    left = matrix.left_null_space()
    assert right.shape == (1, 3) and left.shape == (1, 3)
    assert raw(matrix @ right.T) == [[0], [0], [0]]
    assert raw(left @ matrix) == [[0, 0, 0]]
    assert matrix.row_space().shape[0] + right.shape[0] == matrix.shape[1]
    assert matrix.column_space().shape[0] + left.shape[0] == matrix.shape[0]


def test_full_zero_and_empty_bases():
    field = field_array_class(13)
    full = field([[1, 2], [3, 4]])
    assert full.null_space().shape == (0, 2)
    assert full.left_null_space().shape == (0, 2)
    zero = field.Zeros((2, 3))
    assert zero.row_space().shape == (0, 3)
    assert zero.column_space().shape == (0, 2)
    assert raw(zero.null_space()) == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    assert raw(zero.left_null_space()) == [[1, 0], [0, 1]]
    assert zero.row_reduce().shape == zero.shape


def test_qldpc_style_parity_check_fixture():
    field = field_array_class(2)
    parity = field.Zeros((2, 4))
    parity[0] = field([1, 1, 0, 0])
    parity[1] = field([0, 1, 1, 1])
    generator = parity.null_space()
    assert generator.shape == (2, 4)
    assert raw(parity @ generator.T) == [[0, 0], [0, 0]]
    assert np.linalg.matrix_rank(generator) == 2
    assert parity.row_reduce().shape == parity.shape


def test_galois_basis_reference():
    galois = pytest.importorskip("galois")
    values = [[1, 2, 3], [2, 4, 6], [0, 1, 1]]
    local = field_array_class(13)(values)
    reference = galois.GF(13)(values)
    for name in ("row_reduce", "row_space", "column_space", "null_space", "left_null_space"):
        assert raw(getattr(local, name)()) == raw(getattr(reference, name)())
