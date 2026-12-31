"""Explicit NumPy ufunc dispatch for prime-field arrays."""

import operator

from . import InputError, _native
from ._algebra import FieldElement


def _wide_prime_op(operation, modulus, left, right=None, exponents=None):
    """Exact Python-integer lane for the named primes wider than Rust's slice lane."""
    if operation == "pow_each":
        return [pow(int(value), exponent, modulus)
                for value, exponent in zip(left, exponents)]
    if operation == "neg":
        return [(-int(value)) % modulus for value in left]
    if operation == "reciprocal":
        if any(int(value) == 0 for value in left):
            raise ZeroDivisionError("division by zero in a field array")
        return [pow(int(value), -1, modulus) for value in left]
    if operation == "div" and any(int(value) == 0 for value in right):
        raise ZeroDivisionError("division by zero in a field array")
    arithmetic = {
        "add": lambda a, b: (a + b) % modulus,
        "sub": lambda a, b: (a - b) % modulus,
        "mul": lambda a, b: (a * b) % modulus,
        "div": lambda a, b: a * pow(b, -1, modulus) % modulus,
    }
    return [arithmetic[operation](int(a), int(b)) for a, b in zip(left, right)]


def array_ufunc(self, ufunc, method, *inputs, **kwargs):
    import numpy as np

    from . import _field_array
    from ._array_reductions import array_ufunc_reduce

    if ufunc is np.matmul:
        from ._array_linalg import matmul_ufunc

        return matmul_ufunc(self, ufunc, method, *inputs, **kwargs)

    if method != "__call__":
        return array_ufunc_reduce(self, ufunc, method, *inputs, **kwargs)
    if ufunc is np.square:
        return np.power(inputs[0], 2, **kwargs)
    binary = {
        np.add: "add", np.subtract: "sub", np.multiply: "mul",
        np.true_divide: "div", np.divide: "div", np.floor_divide: "div",
    }
    unary = {np.negative: "neg", np.reciprocal: "reciprocal"}
    comparisons = {
        np.equal, np.not_equal, np.less, np.less_equal, np.greater, np.greater_equal,
    }
    if ufunc not in binary and ufunc not in unary and ufunc not in comparisons and ufunc not in (
        np.power, np.positive
    ):
        return NotImplemented
    if set(kwargs) - {"out", "where"}:
        raise TypeError("unsupported NumPy ufunc keyword for field arrays")

    cls = type(self)
    field_arrays = _field_array._BASE

    def field_value(value):
        if isinstance(value, field_arrays):
            if type(value) is not cls:
                raise InputError("array inputs belong to different fields")
            return np.asarray(value)
        if isinstance(value, FieldElement):
            if value.field != cls.field:
                raise InputError("element belongs to a different field")
            return np.asarray(int(value))
        raise TypeError("field arithmetic requires field arrays or FieldElement operands")

    if ufunc in comparisons:
        values = []
        for value in inputs:
            if isinstance(value, (field_arrays, FieldElement)):
                values.append(field_value(value))
            else:
                raw = np.asarray(value)
                if raw.dtype.kind not in "iuO":
                    raise TypeError("comparison operands must be integers")
                values.append(raw)
        shape = np.broadcast_shapes(*(value.shape for value in values))
    elif ufunc is np.power:
        if len(inputs) != 2:
            raise TypeError("power needs a base and exponent")
        base = field_value(inputs[0])
        exponent = inputs[1]
        if isinstance(exponent, (field_arrays, FieldElement)):
            raise TypeError("power exponents must be ordinary integers")
        exponents = np.asarray(exponent)
        if exponents.dtype.kind not in "iuO":
            raise TypeError("power exponents must be ordinary integers")
        shape = np.broadcast_shapes(base.shape, exponents.shape)
        values = [np.broadcast_to(base, shape)]
    else:
        values = [field_value(value) for value in inputs]
        shape = np.broadcast_shapes(*(value.shape for value in values))

    where = np.asarray(kwargs.get("where", True))
    if where.dtype.kind != "b":
        raise TypeError("where must be a boolean mask")
    mask = np.broadcast_to(where, shape)
    out_tuple = kwargs.get("out")
    if out_tuple is not None:
        if not isinstance(out_tuple, tuple) or len(out_tuple) != 1:
            raise TypeError("out must be a one-element tuple")
        output = out_tuple[0]
        if output is not None:
            if ufunc in comparisons:
                if type(output) is not np.ndarray or output.dtype != np.dtype(bool):
                    raise TypeError("comparison out must be a boolean ndarray")
            elif type(output) is not cls:
                raise InputError("out must belong to the same field")
            if output.shape != shape or not output.flags.writeable:
                raise ValueError("out must be writable and have the result shape")
    else:
        output = None

    if ufunc in comparisons:
        left, right = np.broadcast_arrays(*values)
        result = ufunc(left, right)
    elif ufunc is np.positive:
        result = np.array(np.broadcast_to(values[0], shape), copy=True)
    elif ufunc is np.power:
        base = np.broadcast_to(values[0], shape)
        powers = np.broadcast_to(exponents, shape)
        entries = []
        for item in powers.ravel().tolist():
            power = operator.index(item)
            if not -(2**63) <= power < 2**63:
                raise OverflowError("power exponent does not fit i64")
            entries.append(power)
        safe_base = np.where(mask, base, 1)
        if cls.degree > 1:
            from ._extension_array import operate
            residues = operate("pow_each", cls.field, safe_base.ravel(), exponents=entries)
        elif cls.characteristic > 2**31 - 1:
            residues = _wide_prime_op("pow_each", cls.characteristic,
                                      safe_base.ravel(), exponents=entries)
        else:
            residues = _native.prime_slice_op(
                "pow_each", cls.characteristic,
                np.asarray(safe_base, dtype=np.uint32).ravel().tolist(),
                exponents=entries,
            )
        result = np.asarray(residues, dtype=self.dtype).reshape(shape)
    else:
        broadcast = np.broadcast_arrays(*values)
        left = np.where(mask, broadcast[0], 1)
        right = np.where(mask, broadcast[1], 1) if len(broadcast) == 2 else None
        operation = binary.get(ufunc, unary.get(ufunc))
        if cls.degree > 1:
            from ._extension_array import operate
            residues = operate(operation, cls.field, left.ravel(),
                               None if right is None else right.ravel())
        elif cls.characteristic > 2**31 - 1:
            residues = _wide_prime_op(operation, cls.characteristic, left.ravel(),
                                      None if right is None else right.ravel())
        else:
            residues = _native.prime_slice_op(
                operation, cls.characteristic,
                np.asarray(left, dtype=np.uint32).ravel().tolist(),
                None if right is None else np.asarray(right, dtype=np.uint32).ravel().tolist(),
            )
        result = np.asarray(residues, dtype=self.dtype).reshape(shape)

    if output is not None:
        np.copyto(np.asarray(output), result, where=mask)
        return output
    if ufunc in comparisons:
        return np.where(mask, result, False)
    return cls(np.where(mask, result, 0), dtype=self.dtype)
