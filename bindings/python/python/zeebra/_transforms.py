"""Exact finite-field transforms and convolution for selected prime arrays."""

import operator

from . import InputError, _native
from . import _field_array

_PRIMES = {17: 3, 257: 3, 998244353: 3}


def _check(values):
    if _field_array._BASE is None or not isinstance(values, _field_array._BASE):
        raise TypeError("a field array is required")
    if values.degree != 1 or values.characteristic not in _PRIMES:
        raise InputError("field is unsupported by the Python transform binding")
    return type(values)


def _transform(values, *, axis=-1, root=None, inverse=False):
    import numpy as np

    cls = _check(values)
    raw = np.asarray(values)
    if raw.ndim == 0:
        raise InputError("a transform needs an array axis")
    axis = operator.index(axis)
    if not -raw.ndim <= axis < raw.ndim:
        raise InputError("axis is out of range for the transform length")
    n = raw.shape[axis]
    p = cls.characteristic
    if n == 0 or (n & (n - 1)) != 0 or (p - 1) % n:
        raise InputError("transform length must be a positive power of two that divides p - 1")
    root = pow(_PRIMES[p], (p - 1) // n, p) if root is None else operator.index(root)
    moved = np.moveaxis(raw, axis, -1)
    output = np.empty(moved.shape, dtype=object)
    for index in np.ndindex(moved.shape[:-1]):
        try:
            output[index] = _native.prime_ntt(p, moved[index].tolist(), root, inverse)
        except ValueError as error:
            raise InputError(str(error)) from None
    return cls(np.moveaxis(output, -1, axis))


def ntt(values, *, axis=-1, root=None):
    """Evaluate coefficients at powers of a primitive root, without normalization."""
    return _transform(values, axis=axis, root=root)


def intt(values, *, axis=-1, root=None):
    """Invert :func:`ntt`, including the factor ``1 / length``."""
    return _transform(values, axis=axis, root=root, inverse=True)


def finite_convolve(left, right):
    """Return the full coefficient convolution over a supported prime field."""
    import numpy as np

    cls = _check(left)
    if type(right) is not cls:
        raise InputError("convolution inputs must belong to the same field")
    if left.ndim != 1 or right.ndim != 1:
        raise InputError("convolution inputs must be one-dimensional")
    try:
        result = _native.prime_convolution(cls.characteristic, np.asarray(left).tolist(),
                                           np.asarray(right).tolist())
    except ValueError as error:
        raise InputError(str(error)) from None
    return cls(result)
