"""Exact matrix and univariate operations over binary and odd extensions (#2684)."""

import numpy as np
import pytest

from zeebra import GF, InputError, Poly, field_array_class


@pytest.mark.parametrize("field", [GF(2, 2), GF(3, 2), GF(3, 2, modulus=[2, 1, 1])])
def test_extension_matrix_products_rank_kernel_and_solve(field):
    F = field_array_class(field)
    alpha = field.characteristic
    matrix = F([[1, alpha], [0, 1]])
    vector = F([alpha, 1])
    expected = F([int(F(1) * F(alpha) + F(alpha)), 1])
    assert (matrix @ vector).tolist() == expected.tolist()
    assert np.linalg.matrix_rank(matrix) == 2
    assert int(np.linalg.det(matrix)) == 1
    assert (matrix @ np.linalg.inv(matrix)).tolist() == F.Identity(2).tolist()
    assert (matrix @ np.linalg.solve(matrix, vector)).tolist() == vector.tolist()
    assert (np.linalg.matrix_power(matrix, 3) @ vector).shape == (2,)
    assert matrix.row_reduce().tolist() == F.Identity(2).tolist()
    singular = F([[1, alpha], [alpha, int(F(alpha) * F(alpha))]])
    assert np.linalg.matrix_rank(singular) == 1
    assert singular.null_space().shape == (1, 2)
    assert (singular @ singular.null_space().T).tolist() == [[0], [0]]
    assert singular.left_null_space().shape == (1, 2)
    assert (singular.left_null_space() @ singular).tolist() == [[0, 0]]
    assert singular.row_space().shape == (1, 2)
    assert singular.column_space().shape == (1, 2)


@pytest.mark.parametrize("field", [GF(2, 2), GF(3, 2), GF(3, 2, modulus=[2, 1, 1])])
def test_extension_polynomial_interpolation_roots_and_factorization(field):
    F = field_array_class(field)
    x = Poly(field, [0, 1])
    alpha = field.characteristic
    polynomial = (x - alpha) * (x - 1) * (x - alpha)
    points = F([0, 1, alpha, field.order - 1])
    values = polynomial(points)
    assert Poly.interpolate_arrays(points, values, field=field) == polynomial
    assert sorted(int(root) for root in polynomial.roots()) == [1, alpha]
    roots, counts = polynomial.roots(multiplicity=True)
    assert {int(root): count for root, count in zip(roots, counts)} == {1: 1, alpha: 2}
    factors = polynomial.factor()
    reconstructed = Poly.One(field)
    for factor, count in factors:
        reconstructed *= factor**count
    assert reconstructed * int(polynomial.leading_coefficient()) == polynomial
    assert Poly.from_coefficients(polynomial.as_array(), field=field) == polynomial
    assert Poly.Zero(field).as_array().tolist() == [0]
    assert Poly.Roots(F([1, alpha]), field=field) == (x - 1) * (x - alpha)
    assert Poly.Degrees([2, 0], [1, alpha], field=field) == x**2 + alpha
    assert Poly.interpolate(field, zip(points.tolist(), values.tolist())) == polynomial
    assert polynomial.gcd(x - alpha) == x - alpha
    assert polynomial.lcm(x - 1).degree() == polynomial.degree()
    assert polynomial.derivative().degree() >= 0
    assert not polynomial.is_squarefree()


def test_custom_modulus_is_distinct_for_matrix_and_polynomial_operations():
    default = GF(3, 2)
    custom = GF(3, 2, modulus=[2, 1, 1])
    F, C = field_array_class(default), field_array_class(custom)
    with pytest.raises(InputError, match="different fields"):
        F([1, 3]) @ C([1, 3])
    with pytest.raises(InputError, match="different field"):
        Poly.from_coefficients(C([1, 3]), field=default)
    with pytest.raises(InputError, match="different field"):
        Poly(default, [1, 3])(C([1, 3]))
