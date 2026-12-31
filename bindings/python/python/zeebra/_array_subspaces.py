"""RREF and subspace bases for exact field matrices."""

from ._array_linalg import _array, _matrix


def subspace(array, operation):
    if array.degree != 1:
        raise TypeError("extension-field subspace operations are not available yet")
    if array.ndim != 2:
        raise TypeError("subspace operations need a two-dimensional field array")
    matrix = _matrix(array)
    if operation == "row_reduce":
        basis = matrix.row_space()
        rows, columns = matrix.shape
        entries = list(basis._entries) + [0] * ((rows - basis.shape[0]) * columns)
        return _array(type(array), entries, matrix.shape, array.dtype)
    method = {
        "row_space": matrix.row_space,
        "column_space": matrix.column_space,
        "null_space": matrix.kernel,
        "left_null_space": matrix.left_kernel,
    }[operation]
    basis = method()
    return _array(type(array), basis._entries, basis.shape, array.dtype)
