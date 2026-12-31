import pickle

import numpy as np
import pytest

from zeebra import GF, InputError, field_array_class


def test_wide_field_roundtrip_and_serialization():
    field = GF("BN254")
    F = field_array_class(field)
    p = field.characteristic
    source = [[0, 2**80 + 7], [p - 1, 2**64 + 1]]
    array = F(source)
    assert array.dtype == np.dtype(object)
    assert np.asarray(array).tolist() == source
    assert pickle.loads(pickle.dumps(array)).tolist() == source
    with pytest.raises(ValueError, match="cannot hold"):
        F(source, dtype=np.uint64)
    with pytest.raises(ValueError, match="outside"):
        F([p])


def test_wide_arithmetic_broadcast_out_and_integer_oracle():
    field = GF("BN254")
    F = field_array_class(field)
    p = field.characteristic
    a = F([[p - 1, 2**100 + 9], [2**64 + 3, 0]])
    b = F([2, 2**80 + 5])
    expected_sum = [[(int(a[i, j]) + int(b[j])) % p for j in range(2)]
                    for i in range(2)]
    expected_product = [[(int(a[i, j]) * int(b[j])) % p for j in range(2)]
                        for i in range(2)]
    assert (a + b).tolist() == expected_sum
    assert (a * b).tolist() == expected_product
    assert (a / b).tolist() == [[(int(a[i, j]) * pow(int(b[j]), -1, p)) % p
                                 for j in range(2)] for i in range(2)]
    bases = F([[2, 3], [4, 5]])
    assert (bases ** np.array([2, -1])).tolist() == [
        [pow(int(bases[i, j]), (2, -1)[j], p) for j in range(2)]
        for i in range(2)
    ]
    out = F.Zeros((2, 2))
    np.add(a, b, out=out)
    assert out.tolist() == expected_sum
    assert (a == a).all()


def test_named_wide_fields_coexist_and_arbitrary_prime_is_explicit():
    goldilocks = field_array_class(GF("Goldilocks"))
    bn = field_array_class(GF("BN254"))
    assert (goldilocks([2**63]) + goldilocks([2**63])).tolist() == [2**64 % goldilocks.order]
    with pytest.raises(InputError, match="different fields"):
        _ = bn([1]) + goldilocks([1])
    with pytest.raises(InputError):
        field_array_class(2**89 - 1)
