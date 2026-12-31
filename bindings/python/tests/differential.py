"""Assertions shared by finite-field comparisons with independent Python oracles.

Keep this module in tests: importing zeebra must not require NumPy or galois.
"""

import numpy as np
import pytest


def _values(value):
    """Convert Zeebra's current scalar/matrix API or a NumPy field array to residues."""
    if hasattr(value, "rows") and hasattr(value, "shape"):
        rows = [[int(entry) for entry in row] for row in value.rows()]
        return np.asarray(rows).reshape(value.shape)
    if hasattr(value, "field") and not hasattr(value, "shape"):
        return np.asarray(int(value))
    return np.asarray(value)


def assert_equivalent(actual, expected, *, actual_field, reference_field, check_dtype=True):
    """Compare residues, shape, field identity, and (when applicable) dtype.

    ``actual_field`` is a Zeebra GF object; ``reference_field`` is a galois GF
    array class. Legacy Zeebra matrices have no dtype, so callers comparing them
    set ``check_dtype=False``. Array callers should retain the default.
    """
    assert getattr(actual, "field", type(actual)) == actual_field, "Zeebra field identity"
    assert type(expected) is reference_field, "reference field identity"
    assert actual_field.order == reference_field.order, "different finite fields"
    actual_values, expected_values = _values(actual), _values(expected)
    assert actual_values.shape == expected_values.shape, "shape differs"
    np.testing.assert_array_equal(actual_values, expected_values, err_msg="residues differ")
    if check_dtype:
        assert actual_values.dtype == expected_values.dtype, "dtype differs"


def assert_expected_failure(actual_call, reference_call, *, actual_error, reference_error):
    """Require both implementations to reject an input with specified error types."""
    with pytest.raises(actual_error):
        actual_call()
    with pytest.raises(reference_error):
        reference_call()
