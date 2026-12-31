"""Field-specific NumPy array construction. Arithmetic is added in later stages."""

import operator

from . import InputError
from ._algebra import GF, FieldElement
from ._array_arithmetic import array_ufunc

_CLASSES = {}
_BASE = None


def _field_from_order(order):
    order = operator.index(order)
    if order < 2:
        raise InputError("a field order must be at least 2")
    # Test exact powers first, without trial-dividing enormous field orders.
    for degree in range(8, 1, -1):
        low, high = 2, 1 << ((order.bit_length() + degree - 1) // degree)
        while low <= high:
            root = (low + high) // 2
            power = root**degree
            if power == order:
                return GF(root, degree)
            if power < order:
                low = root + 1
            else:
                high = root - 1
    if order > 2**31 - 1:
        raise InputError("integer field orders above 2^31 - 1 need an explicit GF object")
    return GF(order)


def _base_class(np):
    global _BASE
    if _BASE is None:

        class FieldArray(np.ndarray):
            """Base class for arrays whose class identifies their finite field."""

            __array_priority__ = 1000
            __array_ufunc__ = array_ufunc

            def __new__(cls, values, dtype=None, copy=True):
                if isinstance(values, FieldArray) and type(values) is not cls:
                    raise InputError("a field array belongs to a different field")
                storage = _storage_dtype(np, cls.order, dtype)
                source = np.asarray(values)
                if source.size and source.dtype.kind not in "iuO":
                    raise TypeError("field array entries must be integers")
                entries = np.empty(source.shape, dtype=object)
                for index, value in np.ndenumerate(source):
                    if isinstance(value, FieldElement) and value.field != cls.field:
                        raise InputError("an element belongs to a different field")
                    try:
                        entry = operator.index(value)
                    except TypeError:
                        raise TypeError("field array entries must be integers") from None
                    if not 0 <= entry < cls.order:
                        raise ValueError(f"field array entry {entry} is outside [0, {cls.order})")
                    entries[index] = entry
                if not copy and source.dtype == storage and source.dtype.kind in "iu":
                    return source.view(cls)
                return np.asarray(entries, dtype=storage).view(cls)

            def __array_finalize__(self, obj):
                pass

            def row_reduce(self):
                from ._array_subspaces import subspace

                return subspace(self, "row_reduce")

            def row_space(self):
                from ._array_subspaces import subspace

                return subspace(self, "row_space")

            def column_space(self):
                from ._array_subspaces import subspace

                return subspace(self, "column_space")

            def null_space(self):
                from ._array_subspaces import subspace

                return subspace(self, "null_space")

            def left_null_space(self):
                from ._array_subspaces import subspace

                return subspace(self, "left_null_space")

            def __getitem__(self, key):
                result = np.ndarray.__getitem__(self, key)
                if isinstance(result, np.ndarray):
                    return result.view(type(self)) if type(result) is not type(self) else result
                return type(self)(result, dtype=self.dtype)

            def __setitem__(self, key, value):
                converted = type(self)(value, dtype=self.dtype)
                np.ndarray.__setitem__(self, key, np.asarray(converted))

            def __array_function__(self, function, types, args, kwargs):
                from ._array_linalg import array_function as linalg_function
                from ._array_reductions import array_function as reduction_function

                cls = type(self)
                if function in (np.shares_memory, np.may_share_memory):
                    return function(*(np.asarray(arg) for arg in args), **kwargs)
                if function in (np.concatenate, np.stack):
                    arrays = tuple(args[0])
                    if not arrays or any(type(array) is not cls for array in arrays):
                        raise InputError("array inputs must belong to the same field")
                    if kwargs.get("out") is not None or (len(args) > 2 and args[2] is not None):
                        raise TypeError("out is not supported for field array joining")
                    if kwargs.get("dtype") is not None:
                        _storage_dtype(np, cls.order, kwargs["dtype"])
                    result = function([np.asarray(array) for array in arrays], *args[1:], **kwargs)
                    return cls(result)
                if function in (np.reshape, np.transpose, np.copy):
                    result = function(np.asarray(args[0]), *args[1:], **kwargs)
                    return result.view(cls)
                result = reduction_function(self, function, args, kwargs)
                if result is not NotImplemented:
                    return result
                return linalg_function(self, function, args, kwargs)

            def __reduce__(self):
                return (
                    _restore_array,
                    (self.field.characteristic, self.field.degree, self.field.modulus,
                     self.field.name, self.tolist(), self.dtype.str),
                )

            @classmethod
            def Zeros(cls, shape, dtype=None):
                return cls(np.zeros(shape, dtype=_storage_dtype(np, cls.order, dtype)))

            @classmethod
            def Ones(cls, shape, dtype=None):
                return cls(np.ones(shape, dtype=_storage_dtype(np, cls.order, dtype)))

            @classmethod
            def Identity(cls, size, dtype=None):
                return cls(np.eye(operator.index(size), dtype=_storage_dtype(np, cls.order, dtype)))

            @classmethod
            def Range(cls, start, stop=None, step=1, dtype=None):
                if stop is None:
                    start, stop = 0, start
                return cls(list(range(operator.index(start), operator.index(stop),
                                      operator.index(step))), dtype=dtype)

            @classmethod
            def Random(cls, shape=(), seed=None, dtype=None):
                rng = np.random.default_rng(seed)
                # Python big integers are needed once the order exceeds int64.
                if cls.order > 2**63 - 1:
                    raise InputError("Random supports field orders up to 2^63 - 1")
                return cls(rng.integers(0, cls.order, size=shape), dtype=dtype)

            @classmethod
            def Trace(cls, values):
                """Return the field trace to the prime subfield for extension entries."""
                if cls.degree == 1:
                    raise TypeError("Trace is for extension-field arrays")
                from ._extension_array import trace_norm

                values = cls(values)
                residues = [trace_norm(cls.field, value, norm=False)
                            for value in np.asarray(values).ravel()]
                return field_array_class(cls.characteristic)(
                    np.asarray(residues, dtype=object).reshape(values.shape)
                )

            @classmethod
            def Norm(cls, values):
                """Return the field norm to the prime subfield for extension entries."""
                if cls.degree == 1:
                    raise TypeError("Norm is for extension-field arrays")
                from ._extension_array import trace_norm

                values = cls(values)
                residues = [trace_norm(cls.field, value, norm=True)
                            for value in np.asarray(values).ravel()]
                return field_array_class(cls.characteristic)(
                    np.asarray(residues, dtype=object).reshape(values.shape)
                )

            @classmethod
            def MinimalPolynomial(cls, value):
                """Return the minimal polynomial of one encoded extension element."""
                if cls.degree == 1:
                    raise TypeError("MinimalPolynomial is for extension-field arrays")
                from ._extension_array import minimal_polynomial

                return minimal_polynomial(cls.field, operator.index(value))

            @classmethod
            def Vector(cls, values):
                """Expand encoded elements to base-field coordinates, constant first."""
                if cls.degree == 1:
                    raise TypeError("Vector is for extension-field arrays")
                values = cls(values)
                digits = np.empty(values.shape + (cls.degree,), dtype=object)
                for index in np.ndindex(values.shape):
                    encoded = int(np.asarray(values)[index])
                    for power in range(cls.degree):
                        encoded, digit = divmod(encoded, cls.characteristic)
                        digits[index + (power,)] = digit
                return field_array_class(cls.characteristic)(digits)

            @classmethod
            def FromVector(cls, coordinates):
                """Pack base-field coordinates into extension elements."""
                if cls.degree == 1:
                    raise TypeError("FromVector is for extension-field arrays")
                base = field_array_class(cls.characteristic)
                if type(coordinates) is not base:
                    raise InputError("coordinates must belong to the base field")
                raw = np.asarray(coordinates)
                if raw.ndim == 0 or raw.shape[-1] != cls.degree:
                    raise InputError(f"vectors need {cls.degree} coordinates on the last axis")
                values = np.empty(raw.shape[:-1], dtype=object)
                for index in np.ndindex(values.shape):
                    values[index] = sum(int(digit) * cls.characteristic**power
                                        for power, digit in enumerate(raw[index]))
                return cls(values)

            @classmethod
            def ring(cls, names, order="grevlex"):
                """Construct a multivariate polynomial ring over this array's field."""
                from ._rings import PolynomialRing

                return PolynomialRing(cls.field, names, order)

            @classmethod
            def evaluate(cls, polynomial, points):
                """Evaluate a ring element at points with shape ``(..., nvars)``."""
                from ._rings import RingElement

                if not isinstance(polynomial, RingElement):
                    raise TypeError("polynomial must be a RingElement")
                ring = polynomial.ring
                if ring.field != cls.field or type(points) is not cls:
                    raise InputError("polynomial and points must belong to the same field")
                raw = np.asarray(points)
                if raw.ndim == 0 or raw.shape[-1] != len(ring.names):
                    raise InputError(f"points need {len(ring.names)} coordinates on the last axis")
                result = np.empty(raw.shape[:-1], dtype=object)
                zero_exponents = (0,) * len(ring.names)
                for index in np.ndindex(result.shape):
                    coordinates = []
                    for value in raw[index]:
                        encoded = int(value)
                        if cls.degree == 1:
                            coordinates.append(encoded)
                        else:
                            digits = []
                            for _ in range(cls.degree):
                                encoded, digit = divmod(encoded, cls.characteristic)
                                digits.append(digit)
                            coordinates.append(ring([(tuple(digits), zero_exponents)]))
                    terms = polynomial(*coordinates).terms()
                    if not terms:
                        result[index] = 0
                    elif cls.degree == 1:
                        result[index] = int(terms[0][0])
                    else:
                        result[index] = sum(int(digit) * cls.characteristic**power
                                            for power, digit in enumerate(terms[0][0]))
                return cls(result)

        _BASE = FieldArray
    return _BASE


def _storage_dtype(np, order, dtype):
    if dtype is None:
        for candidate in (np.uint8, np.uint16, np.uint32, np.uint64):
            if order - 1 <= np.iinfo(candidate).max:
                return np.dtype(candidate)
        return np.dtype(object)
    result = np.dtype(dtype)
    if result.kind == "O":
        return result
    if result.kind not in "iu":
        raise TypeError("field array storage dtype must be an integer or object dtype")
    if not result.isnative:
        raise TypeError("field array storage dtype must use native byte order")
    if np.iinfo(result).max < order - 1:
        raise ValueError(f"dtype {result} cannot hold residues of order {order}")
    return result


def _restore_array(characteristic, degree, modulus, name, values, dtype):
    field = GF(characteristic, degree, modulus=modulus, name=name or "a")
    return field_array_class(field)(values, dtype=dtype)


def field_array_class(field, degree=None, *, modulus=None, name="a"):
    """Return a cached NumPy array class for a finite field.

    ``field_array_class(256)`` and ``field_array_class(2, 8)`` share a class.
    Importing NumPy is deferred until this factory is called.
    """
    import numpy as np

    if isinstance(field, GF):
        if degree is not None or modulus is not None or name != "a":
            raise InputError("a GF object already specifies the field")
        selected = field
    elif degree is None and modulus is None:
        selected = _field_from_order(field)
    elif degree is None:
        raise InputError("degree is required with an explicit modulus")
    else:
        selected = GF(field, degree, modulus=modulus, name=name)
    key = selected._key()
    if key not in _CLASSES:
        base = _base_class(np)
        label = f"FieldArray_{selected.characteristic}_{selected.degree}_{len(_CLASSES)}"
        _CLASSES[key] = type(label, (base,), {
            "field": selected,
            "characteristic": selected.characteristic,
            "degree": selected.degree,
            "modulus": selected.modulus,
            "order": selected.order,
            "is_prime_field": selected.degree == 1,
            "is_extension_field": selected.degree > 1,
            "dtypes": tuple(np.dtype(dtype) for dtype in (np.int8, np.int16, np.int32,
                       np.int64, np.uint8, np.uint16, np.uint32, np.uint64, object)
                       if dtype is object or
                       selected.order - 1 <= np.iinfo(dtype).max),
            "__module__": __name__,
        })
    return _CLASSES[key]
