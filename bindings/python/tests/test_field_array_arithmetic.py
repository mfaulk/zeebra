"""Prime-field NumPy arithmetic uses bulk native slice calls (#2674)."""

import numpy as np
import pytest

from zeebra import GF, FieldElement, InputError, field_array_class


def raw(array):
    return np.asarray(array).tolist()


def test_broadcast_arithmetic_and_powers():
    field = field_array_class(13)
    left = field([[1], [12]])
    right = field([[2, 3, 4]])
    assert raw(left + right) == [[3, 4, 5], [1, 2, 3]]
    assert raw(left - right) == [[12, 11, 10], [10, 9, 8]]
    assert raw(left * right) == [[2, 3, 4], [11, 10, 9]]
    assert raw(left / right) == [[7, 9, 10], [6, 4, 3]]
    assert raw(-left) == [[12], [1]]
    assert raw(left ** -1) == [[1], [12]]
    assert raw(left ** np.array([[1, 2, 3]])) == [[1, 1, 1], [12, 1, 12]]
    assert raw(left + GF(13)(2)) == [[3], [1]]


def test_strides_in_place_out_where_and_overlap():
    field = field_array_class(13)
    values = field([1, 2, 3, 4, 5, 6])
    values[::2] += field([1, 2, 3])
    assert raw(values) == [2, 2, 5, 4, 8, 6]
    right = values[::-1]
    np.add(values, right, out=values)
    assert raw(values) == [8, 10, 9, 9, 10, 8]
    np.multiply(values, field(2), out=values, where=[True, False] * 3)
    assert raw(values) == [3, 10, 5, 9, 7, 8]
    assert raw(np.add(values, field(1), where=[True, False] * 3)) == [4, 0, 6, 0, 8, 0]


def test_zero_division_and_errors_leave_out_unchanged():
    field = field_array_class(13)
    left, right = field([2, 3]), field([1, 0])
    output = field([7, 8])
    with pytest.raises(ZeroDivisionError):
        np.divide(left, right, out=output)
    assert raw(output) == [7, 8]
    assert raw(np.divide(left, right, where=[True, False])) == [2, 0]
    with pytest.raises(ZeroDivisionError):
        field([0]) ** -1
    with pytest.raises(InputError, match="different fields"):
        left + field_array_class(17)([1, 2])
    with pytest.raises(InputError, match="different field"):
        left + GF(17)(1)
    with pytest.raises(TypeError, match="field arithmetic"):
        left + 2
    with pytest.raises(TypeError, match="ordinary integers"):
        left ** field([2, 3])
    with pytest.raises(TypeError):
        np.sin(left)
    with pytest.raises(InputError, match="same field"):
        np.add(left, right, out=field_array_class(17)([1, 2]))


def test_comparisons_and_bulk_not_scalar_objects(monkeypatch):
    field = field_array_class(13)
    left, right = field([1, 2]), field([1, 3])
    assert np.equal(left, right).tolist() == [True, False]
    assert (left < right).tolist() == [False, True]
    assert np.not_equal(left, 13).tolist() == [True, True]

    def no_scalar_objects(*args, **kwargs):
        raise AssertionError("bulk array arithmetic constructed a FieldElement")

    monkeypatch.setattr(FieldElement, "__init__", no_scalar_objects)
    assert raw(left * right) == [1, 6]


def test_galois_reference_on_multidimensional_inputs():
    galois = pytest.importorskip("galois")
    reference = galois.GF(13)
    left, right = [[1], [12]], [[2, 3, 4]]
    field = field_array_class(13)
    for operation in (np.add, np.subtract, np.multiply, np.divide):
        assert raw(operation(field(left), field(right))) == raw(operation(reference(left), reference(right)))
    strided_left = field([1, 2, 3, 4, 5, 6])[::-2]
    strided_right = field([2, 3, 4])
    ref_left = reference([1, 2, 3, 4, 5, 6])[::-2]
    ref_right = reference([2, 3, 4])
    assert raw(strided_left * strided_right) == raw(ref_left * ref_right)
    assert raw(field([2, 3]) ** np.array([-1, 2])) == raw(reference([2, 3]) ** np.array([-1, 2]))
    assert raw(field([1, 2]) + GF(13)(2)) == raw(reference([1, 2]) + reference(2))
    with pytest.raises(ZeroDivisionError):
        field([1]) / field([0])
    with pytest.raises(ZeroDivisionError):
        reference([1]) / reference([0])
    with pytest.raises(InputError):
        field([1]) + field_array_class(17)([1])
    with pytest.raises(TypeError):
        reference([1]) + galois.GF(17)([1])
