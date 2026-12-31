"""Exact prime-field reductions and explicit safe NumPy function dispatch."""

import math
import operator

from . import InputError, _native
from ._algebra import FieldElement

_MISSING = object()


def _initial(value, field, cls):
    if isinstance(value, FieldElement):
        if value.field != field:
            raise InputError("initial value belongs to a different field")
        return int(value)
    if isinstance(value, cls):
        if value.shape != ():
            raise TypeError("initial must be a scalar")
        return operator.index(value.item())
    try:
        return operator.index(value) % field.order
    except TypeError:
        raise TypeError("initial must be an integer or field element") from None


def _finish(cls, result, dtype, out):
    import numpy as np

    from ._field_array import _storage_dtype

    storage = _storage_dtype(np, cls.order, dtype)
    value = cls(np.mod(result, cls.order), dtype=storage)
    if out is None:
        return value
    if isinstance(out, tuple):
        if len(out) != 1:
            raise TypeError("out must have one array")
        out = out[0]
    if type(out) is not cls:
        raise InputError("out must belong to the same field")
    if out.shape != value.shape or not out.flags.writeable:
        raise ValueError("out must be writable and have the result shape")
    np.copyto(np.asarray(out), np.asarray(value))
    return out


def _fold(cls, operation, values, length, segments, *, cumulative=False, initial=None):
    if cls.degree > 1:
        from ._extension_array import fold
        return fold(operation, cls.field, values, length, segments,
                    cumulative=cumulative, initial=initial)
    return _native.prime_fold(operation, cls.characteristic, values, length, segments,
                              cumulative=cumulative, initial=initial)


def _calculate(cls, array, *, product, cumulative, axis, dtype=None, out=None,
               keepdims=False, initial=_MISSING, where=True):
    import numpy as np

    raw = np.asarray(array)
    operation = "mul" if product else "add"
    identity = 1 if product else 0
    if cumulative:
        if initial is not _MISSING or keepdims or where is not True:
            raise TypeError("cumulative operations do not accept initial, keepdims or where")
        if axis is None:
            flat = raw.ravel()
            result = _fold(cls, operation, flat.tolist(), flat.size, 1, cumulative=True)
            result = np.asarray(result, dtype=object if cls.degree > 1 else np.uint32)
        else:
            if raw.ndim == 0:
                raise TypeError("cannot accumulate a scalar")
            selected = _axes(axis, raw.ndim)[0]
            outer = tuple(index for index in range(raw.ndim) if index != selected)
            permutation = outer + (selected,)
            transposed = np.transpose(raw, permutation)
            segments = math.prod(raw.shape[index] for index in outer)
            length = raw.shape[selected]
            values = transposed.ravel().tolist()
            folded = _fold(cls, operation, values, length, segments, cumulative=True)
            result = np.asarray(folded, dtype=object if cls.degree > 1 else np.uint32).reshape(transposed.shape)
            result = np.transpose(result, np.argsort(permutation))
    else:
        mask = np.asarray(where)
        if mask.dtype.kind != "b":
            raise TypeError("where must be a boolean mask")
        axes = _axes(axis, raw.ndim)
        outer = tuple(index for index in range(raw.ndim) if index not in axes)
        permutation = outer + axes
        masked = np.where(np.broadcast_to(mask, raw.shape), raw, identity)
        transposed = np.transpose(masked, permutation)
        segments = math.prod(raw.shape[index] for index in outer)
        length = math.prod(raw.shape[index] for index in axes)
        start = None if initial is _MISSING else _initial(initial, cls.field, cls)
        folded = _fold(cls, operation, transposed.ravel().tolist(), length, segments,
                       initial=start)
        result = np.asarray(folded, dtype=object if cls.degree > 1 else np.uint32)
        shape = tuple(1 if index in axes else raw.shape[index] for index in range(raw.ndim))
        result = result.reshape(shape if keepdims else tuple(raw.shape[index] for index in outer))
    return _finish(cls, result, array.dtype if dtype is None else dtype, out)


def _axes(axis, ndim):
    if axis is None:
        return tuple(range(ndim))
    if ndim == 0 and axis in (0, -1, ()):
        return ()
    requested = axis if isinstance(axis, tuple) else (axis,)
    axes = []
    for value in requested:
        index = operator.index(value)
        if not -ndim <= index < ndim:
            raise ValueError(f"axis {index} is out of bounds for dimension {ndim}")
        axes.append(index % ndim)
    if len(set(axes)) != len(axes):
        raise ValueError("reduction axes must be distinct")
    return tuple(axes)


def array_ufunc_reduce(self, ufunc, method, *inputs, **kwargs):
    import numpy as np

    if ufunc not in (np.add, np.multiply) or method not in ("reduce", "accumulate"):
        return NotImplemented
    if len(inputs) != 1 or type(inputs[0]) is not type(self):
        raise InputError("reduction input must belong to the same field")
    if set(kwargs) - {"axis", "dtype", "out", "keepdims", "initial", "where"}:
        raise TypeError("unsupported reduction keyword")
    cumulative = method == "accumulate"
    axis = kwargs.get("axis", 0)
    return _calculate(type(self), self, product=ufunc is np.multiply, cumulative=cumulative,
                      axis=axis, dtype=kwargs.get("dtype"), out=kwargs.get("out"),
                      keepdims=kwargs.get("keepdims", False),
                      initial=kwargs.get("initial", _MISSING), where=kwargs.get("where", True))


def array_function(self, function, args, kwargs):
    import numpy as np

    if function in (np.shape, np.ndim, np.size):
        return function(np.asarray(args[0]), *args[1:], **kwargs)
    if function in (np.any, np.all, np.count_nonzero):
        if kwargs.get("out") is not None or (function in (np.any, np.all) and
                                             len(args) > 2 and args[2] is not None):
            raise TypeError("boolean reductions do not accept field-array out")
        return function(np.asarray(args[0]), *args[1:], **kwargs)
    if function not in (np.sum, np.prod, np.cumsum, np.cumprod):
        return NotImplemented
    if type(args[0]) is not type(self):
        raise InputError("reduction input must belong to the same field")
    names = ("axis", "dtype", "out") if function in (np.cumsum, np.cumprod) else (
        "axis", "dtype", "out", "keepdims", "initial", "where"
    )
    kwargs = dict(kwargs)
    for name, value in zip(names, args[1:]):
        if name in kwargs:
            raise TypeError(f"{name} passed twice")
        kwargs[name] = value
    if set(kwargs) - {"axis", "dtype", "out", "keepdims", "initial", "where"}:
        raise TypeError("unsupported reduction keyword")
    cumulative = function in (np.cumsum, np.cumprod)
    axis = kwargs.get("axis", None)
    return _calculate(type(self), self, product=function in (np.prod, np.cumprod),
                      cumulative=cumulative, axis=axis, dtype=kwargs.get("dtype"),
                      out=kwargs.get("out"), keepdims=kwargs.get("keepdims", False),
                      initial=kwargs.get("initial", _MISSING), where=kwargs.get("where", True))
