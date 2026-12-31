"""Field identity and memory sharing through array manipulation (#2673)."""

import numpy as np
import pytest

from zeebra import GF, InputError, field_array_class


def test_indexing_views_and_advanced_copies():
    field = field_array_class(13)
    values = field([[1, 2, 3], [4, 5, 6]])
    scalar = values[1, 2]
    assert isinstance(scalar, field) and scalar.shape == () and scalar.item() == 6
    reversed_rows = values[::-1, ::-1]
    assert isinstance(reversed_rows, field)
    assert np.shares_memory(values, reversed_rows)
    reversed_rows[0, 0] = 7
    assert values[1, 2].item() == 7
    selected = values[[0, 1], [1, 2]]
    assert isinstance(selected, field) and not np.shares_memory(values, selected)
    selected[0] = 8
    assert values[0, 1].item() == 2
    masked = values[np.asarray(values) > 3]
    assert isinstance(masked, field) and masked.ndim == 1
    assert field.Zeros((0, 2))[:, 1].shape == (0,)


def test_assignment_validates_before_writing():
    field = field_array_class(13)
    values = field([1, 2, 3])
    with pytest.raises(ValueError, match="outside"):
        values[1:] = [4, 256]
    assert values.tolist() == [1, 2, 3]
    with pytest.raises(InputError, match="different field"):
        values[:] = field_array_class(17)([1, 2, 3])
    with pytest.raises(InputError, match="different field"):
        values[0] = GF(17)(1)
    with pytest.raises(TypeError, match="integer"):
        values[0] = 1.5
    values[1:] = field([4, 5])
    assert values.tolist() == [1, 4, 5]


def test_reshape_transpose_copy_stack_and_concatenate():
    field = field_array_class(13)
    values = field([[1, 2], [3, 4]])
    for derived in (values.reshape(4), values.T, np.reshape(values, (4,)),
                    np.transpose(values)):
        assert isinstance(derived, field)
        assert np.shares_memory(values, derived)
    for derived in (values.copy(), np.copy(values)):
        assert isinstance(derived, field)
        assert not np.shares_memory(values, derived)
    joined = np.concatenate((values, values), axis=0)
    stacked = np.stack((values, values), axis=0)
    assert isinstance(joined, field) and joined.shape == (4, 2)
    assert isinstance(stacked, field) and stacked.shape == (2, 2, 2)
    assert not np.shares_memory(values, joined)
    with pytest.raises(InputError, match="same field"):
        np.concatenate((values, field_array_class(17)([[1, 2]])))
    wide = field_array_class(257)([256])
    with pytest.raises(ValueError, match="cannot hold"):
        np.concatenate((wide, wide), dtype=np.uint8)
    with pytest.raises(TypeError, match="out is not supported"):
        np.concatenate((values, values), out=np.empty((4, 2), dtype=np.uint8))


def test_raw_export_and_reimport():
    field = field_array_class(13)
    values = field([1, 2, 3])
    raw = np.asarray(values)
    assert type(raw) is np.ndarray and np.shares_memory(raw, values)
    raw[0] = 5
    assert values[0].item() == 5
    assert isinstance(values.view(type(values)), field)
    assert isinstance(field(raw), field)
    with pytest.raises(ValueError, match="outside"):
        field(np.array([13], dtype=np.int64))
