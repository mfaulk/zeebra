import numpy as np
import pytest

from zeebra import InputError, field_array_class, finite_convolve, intt, ntt


def test_ntt_matches_direct_finite_sum_and_inverse():
    F = field_array_class(17)
    values = F([1, 2, 3, 4])
    root = pow(3, 4, 17)
    expected = [sum(int(values[j]) * pow(root, j * k, 17) for j in range(4)) % 17
                for k in range(4)]
    transformed = ntt(values, root=root)
    assert type(transformed) is F
    assert transformed.tolist() == expected
    assert intt(transformed, root=root).tolist() == values.tolist()
    assert ntt(F([7])).tolist() == [7]
    assert intt(F([7])).tolist() == [7]
    with pytest.raises(TypeError):
        np.fft.fft(values)


def test_axis_strides_and_unsupported_lengths():
    F = field_array_class(257)
    values = F(np.arange(24).reshape(3, 8))[:, ::2]
    assert not values.flags.c_contiguous
    transformed = ntt(values, axis=1)
    assert intt(transformed, axis=1).tolist() == values.tolist()
    assert ntt(F.Zeros((0, 4)), axis=1).shape == (0, 4)
    with pytest.raises(InputError, match="divides"):
        ntt(F.Range(3))
    with pytest.raises(InputError, match="primitive"):
        ntt(F.Range(4), root=1)
    with pytest.raises(InputError, match="length"):
        ntt(field_array_class(17).Range(8), axis=2)


def test_exact_convolution_matches_polynomial_product():
    F = field_array_class(17)
    left, right = F([1, 2, 3]), F([4, 5, 6])
    expected = [sum(int(left[i]) * int(right[k - i])
                    for i in range(len(left)) if 0 <= k - i < len(right)) % 17
                for k in range(len(left) + len(right) - 1)]
    assert finite_convolve(left, right).tolist() == expected
    assert finite_convolve(F([]), right).shape == (0,)
    with pytest.raises(InputError, match="same field"):
        finite_convolve(left, field_array_class(257)([1]))


def test_galois_ntt_after_matching_prime_and_root():
    galois = pytest.importorskip("galois")
    F = field_array_class(17)
    values = F([1, 2, 3, 4])
    other = galois.GF(17)(values.tolist())
    assert int(galois.GF(17).primitive_element) == 3
    assert ntt(values, root=pow(3, 4, 17)).tolist() == galois.ntt(other).tolist()
    assert intt(ntt(values)).tolist() == galois.intt(galois.ntt(other)).tolist()
