"""Ownership, dtype and layout checks for the native NumPy buffer bridge."""

import gc
import weakref

import numpy as np
import pytest

from zeebra import _native


@pytest.mark.parametrize("dtype", ["u1", "u2", "u4", "u8", "i1", "i2", "i4", "i8"])
def test_native_integer_roundtrip(dtype):
    source = np.arange(12, dtype=dtype).reshape(3, 4)
    result = _native.buffer_roundtrip(source)
    np.testing.assert_array_equal(result, source)
    assert result.dtype == source.dtype
    assert result.shape == source.shape
    assert not np.shares_memory(result, source)
    source[0, 0] = 99
    assert result[0, 0] == 0


def test_empty_scalar_sliced_unaligned_and_readonly():
    empty = np.empty((0, 3), dtype=np.uint32)
    assert _native.buffer_roundtrip(empty).shape == (0, 3)
    scalar = np.array(7, dtype=np.int64)
    assert _native.buffer_roundtrip(scalar).shape == ()
    source = np.arange(12, dtype=np.uint32).reshape(3, 4)
    sliced = source[:, ::2]
    np.testing.assert_array_equal(_native.buffer_roundtrip(sliced), sliced)
    np.testing.assert_array_equal(_native.buffer_roundtrip(source[::-1]), source[::-1])
    unaligned = np.ndarray((2,), dtype=np.uint32, buffer=bytearray(9), offset=1)
    unaligned[:] = [17, 23]
    assert not unaligned.flags.aligned
    np.testing.assert_array_equal(_native.buffer_roundtrip(unaligned), [17, 23])
    source.flags.writeable = False
    np.testing.assert_array_equal(_native.buffer_roundtrip(source), source)


def test_output_overlap_and_source_lifetime():
    source = np.arange(6, dtype=np.uint32)
    result = _native.buffer_roundtrip(source[:-1], out=source[1:])
    assert np.shares_memory(result, source)
    np.testing.assert_array_equal(source, [0, 0, 1, 2, 3, 4])
    origin = np.arange(4, dtype=np.uint64)
    owner = weakref.ref(origin)
    independent = _native.buffer_roundtrip(origin)
    del origin
    gc.collect()
    assert owner() is None
    np.testing.assert_array_equal(independent, [0, 1, 2, 3])


def test_invalid_input_and_output():
    with pytest.raises((TypeError, ValueError), match="byte-swapped"):
        _native.buffer_roundtrip(np.arange(3, dtype=">u4"))
    for dtype in [np.float64, np.bool_, object]:
        with pytest.raises(TypeError, match="unsupported integer dtype"):
            _native.buffer_roundtrip(np.array([0, 1], dtype=dtype))
    source = np.arange(3, dtype=np.uint32)
    with pytest.raises(TypeError, match="same native integer dtype"):
        _native.buffer_roundtrip(source, out=np.empty(3, dtype=np.int32))
    with pytest.raises(ValueError, match="same shape"):
        _native.buffer_roundtrip(source, out=np.empty((1, 3), dtype=np.uint32))
    readonly = np.empty(3, dtype=np.uint32)
    readonly.flags.writeable = False
    with pytest.raises(ValueError):
        _native.buffer_roundtrip(source, out=readonly)
