"""Exact NumPy matrix operations backed by Zeebra's existing Rust matrix API."""

import operator

from . import InputError
from ._algebra import Matrix


def _same_field(cls, value):
    from . import _field_array

    if not isinstance(value, _field_array._BASE):
        raise TypeError("matrix operands must be field arrays")
    if type(value) is not cls:
        raise InputError("matrix operands belong to different fields")


def _matrix(array, shape=None):
    import numpy as np

    if array.degree > 1:
        from ._extension_matrix import ExtensionMatrix

        return ExtensionMatrix(array.field, shape or array.shape, np.asarray(array).ravel().tolist())
    return Matrix._of(array.field, shape or array.shape, np.asarray(array).ravel().tolist())


def _array(cls, entries, shape, dtype):
    import numpy as np

    storage = np.uint32 if cls.order <= 2**32 else object
    return cls(np.asarray(entries, dtype=storage).reshape(shape), dtype=dtype)


def _out(value, output, cls):
    import numpy as np

    if output is None:
        return value
    if isinstance(output, tuple):
        if len(output) != 1:
            raise TypeError("out must have one array")
        output = output[0]
    if type(output) is not cls:
        raise InputError("out must belong to the same field")
    if output.shape != value.shape or not output.flags.writeable:
        raise ValueError("out must be writable and have the result shape")
    np.copyto(np.asarray(output), np.asarray(value))
    return output


def _matmul(cls, left, right, out=None):
    import numpy as np

    _same_field(cls, left)
    _same_field(cls, right)
    if left.ndim not in (1, 2) or right.ndim not in (1, 2):
        raise TypeError("matrix products support one- and two-dimensional arrays")
    columns = left.shape[-1]
    rows = right.shape[0] if right.ndim == 1 else right.shape[-2]
    if columns != rows:
        raise ValueError(f"matrix product core dimensions differ: {columns} and {rows}")
    left_shape = (1, columns) if left.ndim == 1 else left.shape
    right_shape = (rows, 1) if right.ndim == 1 else right.shape
    product = _matrix(left, left_shape) * _matrix(right, right_shape)
    shape = product.shape
    if left.ndim == 1 and right.ndim == 1:
        shape = ()
    elif left.ndim == 1:
        shape = (shape[1],)
    elif right.ndim == 1:
        shape = (shape[0],)
    value = _array(cls, product._entries, shape, left.dtype)
    return _out(value, out, cls)


def matmul_ufunc(self, ufunc, method, *inputs, **kwargs):
    if method != "__call__" or len(inputs) != 2:
        return NotImplemented
    if set(kwargs) - {"out"}:
        raise TypeError("unsupported matrix product keyword")
    return _matmul(type(self), inputs[0], inputs[1], kwargs.get("out"))


def array_function(self, function, args, kwargs):
    import numpy as np

    if function is np.dot:
        if len(args) < 2 or set(kwargs) - {"out"}:
            raise TypeError("dot needs two field arrays and optional out")
        out = args[2] if len(args) > 2 else kwargs.get("out")
        return _matmul(type(self), args[0], args[1], out)
    if function not in (np.linalg.matrix_rank, np.linalg.det, np.linalg.inv,
                        np.linalg.solve, np.linalg.matrix_power):
        return NotImplemented
    if kwargs:
        raise TypeError("unsupported exact linear algebra keyword")
    cls = type(self)
    array = args[0]
    _same_field(cls, array)
    if function is np.linalg.matrix_rank:
        if array.ndim == 1:
            return int(np.any(np.asarray(array) != 0))
        if array.ndim != 2:
            raise TypeError("matrix_rank supports one- and two-dimensional arrays")
        return _matrix(array).rank()
    if array.ndim != 2:
        raise TypeError("exact linear algebra needs a two-dimensional matrix")
    rows, columns = array.shape
    if rows != columns:
        raise np.linalg.LinAlgError("matrix must be square")
    matrix = _matrix(array)
    if function is np.linalg.det:
        return cls(int(matrix.det()), dtype=array.dtype)
    if function is np.linalg.inv:
        try:
            inverse = matrix.inverse()
        except ZeroDivisionError:
            raise np.linalg.LinAlgError("singular matrix") from None
        return _array(cls, inverse._entries, inverse.shape, array.dtype)
    if function is np.linalg.matrix_power:
        exponent = operator.index(args[1])
        if exponent < 0:
            try:
                matrix = matrix.inverse()
            except ZeroDivisionError:
                raise np.linalg.LinAlgError("singular matrix") from None
            exponent = -exponent
        result = matrix**exponent
        return _array(cls, result._entries, result.shape, array.dtype)
    right = args[1]
    _same_field(cls, right)
    if right.ndim not in (1, 2) or right.shape[0] != rows:
        raise ValueError("solve right-hand side has incompatible shape")
    if matrix.rank() != rows:
        raise np.linalg.LinAlgError("singular matrix")
    right_shape = (rows, 1) if right.ndim == 1 else right.shape
    solution = matrix.solve(_matrix(right, right_shape))
    shape = (rows,) if right.ndim == 1 else solution.shape
    return _array(cls, solution._entries, shape, array.dtype)
