"""Array factory and construction contract (#2672)."""

import pickle
import subprocess
import sys

import numpy as np
import pytest

from zeebra import GF, InputError, Matrix, Poly, PolynomialRing, field_array_class


def test_factory_identity_and_existing_apis():
    binary = field_array_class(256)
    assert binary is field_array_class(2, 8)
    assert binary is field_array_class(GF(2, 8))
    assert isinstance(binary([1, 2]), binary)
    assert binary.characteristic == 2
    assert binary.degree == 8
    assert binary.order == 256
    assert binary.is_extension_field and not binary.is_prime_field
    assert np.dtype("uint8") in binary.dtypes

    prime = field_array_class(13)
    assert prime is field_array_class(13, 1)
    assert prime.is_prime_field
    assert int(GF(13)(14)) == 1
    assert Poly(GF(13), [1, 0, 2]).coefficients() == [1, 0, 2]
    assert int(Matrix(GF(13), [[1]])[0, 0]) == 1
    assert PolynomialRing(GF(2, 2), ["x"]).field == GF(2, 2)


def test_constructors_and_raw_view():
    field = field_array_class(13)
    scalar = field(3)
    assert scalar.shape == () and isinstance(scalar, field)
    assert field([]).shape == (0,)
    assert field.Zeros((0, 2)).shape == (0, 2)
    np.testing.assert_array_equal(np.asarray(field.Ones((2, 2))), [[1, 1], [1, 1]])
    np.testing.assert_array_equal(np.asarray(field.Identity(2)), [[1, 0], [0, 1]])
    np.testing.assert_array_equal(np.asarray(field.Range(2, 5)), [2, 3, 4])
    assert field.Random((3, 2), seed=42).tolist() == field.Random((3, 2), seed=42).tolist()
    assert np.asarray(field([1, 2])).dtype == np.dtype("uint8")


def test_validation_before_narrowing_and_field_identity():
    field = field_array_class(13)
    with pytest.raises(ValueError, match="outside"):
        field([256], dtype=np.uint8)
    with pytest.raises(ValueError, match="cannot hold"):
        field_array_class(257)([1], dtype=np.uint8)
    with pytest.raises(TypeError, match="integer"):
        field([1.0])
    with pytest.raises(TypeError, match="integer"):
        field(["1"])
    with pytest.raises(TypeError, match="native byte order"):
        field([1], dtype=">u2" if sys.byteorder == "little" else "<u2")
    with pytest.raises(InputError, match="different field"):
        field(field_array_class(17)([1]))
    with pytest.raises(InputError, match="different field"):
        field([GF(17)(1)])
    with pytest.raises(InputError):
        field_array_class(12)
    assert field_array_class(257)([256]).tolist() == [256]


def test_explicit_modulus_and_serialization():
    default = field_array_class(2, 8)
    custom = field_array_class(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])
    assert default is not custom
    assert custom is field_array_class(2, 8, modulus=[1, 1, 0, 1, 1, 0, 0, 0, 1])
    value = custom([1, 255])
    assert isinstance(pickle.loads(pickle.dumps(value)), custom)
    payload = pickle.dumps(value)
    code = "import pickle,sys; from zeebra import field_array_class; a=pickle.loads(sys.stdin.buffer.read()); assert isinstance(a, field_array_class(2,8,modulus=[1,1,0,1,1,0,0,0,1])); assert a.tolist()==[1,255]"
    subprocess.run([sys.executable, "-c", code], input=payload, check=True)
