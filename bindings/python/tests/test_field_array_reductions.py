"""Exact reductions and safe NumPy function dispatch (#2675)."""

import numpy as np
import pytest

from zeebra import GF, InputError, field_array_class


def raw(array):
    return np.asarray(array).tolist()


def test_sum_product_axes_and_initial():
    field = field_array_class(13)
    values = field([[1, 2], [3, 4]])
    assert raw(np.sum(values, axis=-1)) == [3, 7]
    assert raw(np.prod(values, axis=0)) == [3, 8]
    assert raw(np.sum(values, axis=(0, 1), keepdims=True)) == [[10]]
    assert raw(np.prod(values, axis=(0, 1))) == 11
    assert raw(np.sum(values, axis=())) == [[1, 2], [3, 4]]
    assert isinstance(np.sum(values), field) and np.sum(values).shape == ()
    assert raw(np.sum(field([12, 12]), initial=2)) == 0
    assert raw(np.prod(field([2, 3]), initial=GF(13)(2))) == 12
    assert raw(np.sum(values, axis=1, where=[[True, False], [False, True]])) == [1, 4]
    assert raw(np.add.reduce(values, axis=1)) == [3, 7]
    assert raw(np.multiply.reduce(values, axis=0)) == [3, 8]


def test_cumulative_and_empty_shapes():
    field = field_array_class(13)
    values = field([[12, 2], [3, 4]])
    assert raw(np.cumsum(values, axis=1)) == [[12, 1], [3, 7]]
    assert raw(np.cumprod(values, axis=0)) == [[12, 2], [10, 8]]
    assert raw(np.add.accumulate(values, axis=0)) == [[12, 2], [2, 6]]
    assert raw(np.multiply.accumulate(values, axis=-1)) == [[12, 11], [3, 12]]
    assert raw(np.cumsum(values)) == [12, 1, 4, 8]
    empty = field.Zeros((0, 2))
    assert raw(np.sum(empty, axis=0)) == [0, 0]
    assert raw(np.prod(empty, axis=0)) == [1, 1]
    assert np.cumsum(empty, axis=0).shape == (0, 2)
    assert raw(np.sum(empty)) == 0
    assert raw(np.prod(empty)) == 1
    assert raw(np.prod(field([12] * 10000))) == 1


def test_out_validation_and_guarded_functions():
    field = field_array_class(13)
    values = field([[1, 2], [3, 4]])
    output = values[:, 0]
    assert np.sum(values, axis=1, out=output) is output
    assert raw(values) == [[3, 2], [7, 4]]
    with pytest.raises(InputError, match="same field"):
        np.sum(values, axis=1, out=field_array_class(17)([0, 0]))
    with pytest.raises(ValueError, match="result shape"):
        np.sum(values, axis=1, out=field([0]))
    with pytest.raises(TypeError, match="initial"):
        np.sum(values, initial=1.5)
    with pytest.raises(ValueError, match="cannot hold"):
        np.sum(field_array_class(257)([256]), dtype=np.uint8)
    with pytest.raises(TypeError):
        np.mean(values)
    assert np.shape(values) == (2, 2)
    assert np.ndim(values) == 2
    assert np.count_nonzero(values) == 4
    assert np.any(values)
    assert np.all(values)


def test_galois_reduction_reference():
    galois = pytest.importorskip("galois")
    field = field_array_class(13)
    reference = galois.GF(13)
    values = [[12, 2], [3, 4]]
    for operation in (np.sum, np.prod, np.cumsum, np.cumprod):
        for axis in (0, -1):
            assert raw(operation(field(values), axis=axis)) == raw(operation(reference(values), axis=axis))
