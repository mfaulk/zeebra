"""Small, deterministic prime-field checks against galois and integer arithmetic."""

import pytest

np = pytest.importorskip("numpy")
galois = pytest.importorskip("galois")

from differential import assert_equivalent, assert_expected_failure
from zeebra import GF, Matrix


@pytest.mark.parametrize("prime", [2, 7, 101])
def test_matrix_product(prime):
    rng = np.random.default_rng(2668 + prime)
    left = rng.integers(0, prime, size=(2, 3)).tolist()
    right = rng.integers(0, prime, size=(3, 2)).tolist()
    actual_field, reference_field = GF(prime), galois.GF(prime)
    actual = Matrix(actual_field, left) @ Matrix(actual_field, right)
    expected = reference_field(left) @ reference_field(right)
    assert_equivalent(actual, expected, actual_field=actual_field,
                      reference_field=reference_field, check_dtype=False)
    independent = [[sum(left[i][k] * right[k][j] for k in range(3)) % prime
                    for j in range(2)] for i in range(2)]
    assert [[int(entry) for entry in row] for row in actual.rows()] == independent


@pytest.mark.parametrize("prime", [2, 7, 101])
def test_scalar_arithmetic(prime):
    field, reference_field = GF(prime), galois.GF(prime)
    a, b = prime - 1, 1
    result = field(a) + field(b)
    expected = reference_field(a) + reference_field(b)
    assert_equivalent(result, expected, actual_field=field,
                      reference_field=reference_field, check_dtype=False)
    assert int(result) == (a + b) % prime


def test_expected_failures():
    field, reference_field = GF(7), galois.GF(7)
    assert_expected_failure(lambda: Matrix(field, [[0]]).inverse(),
                            lambda: np.linalg.inv(reference_field([[0]])),
                            actual_error=ZeroDivisionError,
                            reference_error=np.linalg.LinAlgError)


def test_helper_rejects_wrong_results():
    field, reference_field = GF(7), galois.GF(7)
    expected = reference_field([[1, 2]])
    correct = Matrix(field, [[1, 2]])
    with pytest.raises(AssertionError, match="residues differ"):
        assert_equivalent(Matrix(field, [[1, 3]]), expected,
                          actual_field=field, reference_field=reference_field,
                          check_dtype=False)
    with pytest.raises(AssertionError, match="shape differs"):
        assert_equivalent(Matrix(field, [[1], [2]]), expected,
                          actual_field=field, reference_field=reference_field,
                          check_dtype=False)
    with pytest.raises(AssertionError, match="field identity"):
        assert_equivalent(Matrix(GF(101), [[1, 2]]), expected,
                          actual_field=field, reference_field=reference_field,
                          check_dtype=False)
    with pytest.raises(AssertionError, match="dtype differs"):
        assert_equivalent(reference_field([[1, 2]], dtype=np.int64), expected,
                          actual_field=reference_field, reference_field=reference_field)
    assert_equivalent(correct, expected, actual_field=field,
                      reference_field=reference_field, check_dtype=False)


@pytest.mark.skip(reason="FieldArray broadcasting is planned in #2674")
def test_array_broadcasting():
    pass


@pytest.mark.skip(reason="FieldArray dtype choices are planned in #2672")
def test_array_dtype_selection():
    pass
