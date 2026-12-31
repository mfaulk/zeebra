import numpy as np
import pytest

from zeebra import GF, InputError, field_array_class


def test_two_variable_grid_matches_scalar_evaluation():
    F = field_array_class(7)
    R = F.ring("x,y")
    x, y = R.gens
    polynomial = x * x + 3 * x * y + y + 1
    grid = F(np.stack(np.meshgrid(np.arange(7), np.arange(7), indexing="ij"), axis=-1))
    values = F.evaluate(polynomial, grid)
    assert type(values) is F
    assert values.shape == (7, 7)
    for i in range(7):
        for j in range(7):
            assert int(values[i, j]) == int(polynomial(i, j))


def test_empty_and_noncontiguous_batches():
    F = field_array_class(5)
    R = F.ring("x,y")
    x, y = R.gens
    assert F.evaluate(x + y, F.Zeros((0, 2))).shape == (0,)
    points = F(np.arange(24).reshape(3, 4, 2) % 5)[:, ::2, :]
    assert not points.flags.c_contiguous
    assert np.array_equal(np.asarray(F.evaluate(x + y, points)),
                          (np.asarray(points)[..., 0] + np.asarray(points)[..., 1]) % 5)


def test_field_and_coordinate_validation():
    F = field_array_class(5)
    G = field_array_class(7)
    x, y = F.ring("x,y").gens
    with pytest.raises(InputError, match="same field"):
        F.evaluate(G.ring("x").gens[0], F([[1]]))
    with pytest.raises(InputError, match="same field"):
        F.evaluate(x + y, G([[1, 2]]))
    with pytest.raises(InputError, match="coordinates"):
        F.evaluate(x + y, F([[1]]))


def test_extension_coordinates_use_encoded_array_values():
    F = field_array_class(GF(3, 2))
    R = F.ring("x,y")
    x, y = R.gens
    points = F([[0, 1], [3, 4], [8, 7]])
    actual = F.evaluate(x + y, points)
    assert actual.shape == (3,)
    for index, (a, b) in enumerate(np.asarray(points)):
        coords = [R([((int(c) % 3, int(c) // 3), (0, 0))]) for c in (a, b)]
        value = (x + y)(*coords).terms()
        expected = 0 if not value else sum(d * 3**k for k, d in enumerate(value[0][0]))
        assert int(actual[index]) == expected
