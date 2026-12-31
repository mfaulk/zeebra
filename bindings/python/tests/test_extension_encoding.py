"""Committed extension encodings checked against Zeebra and, when installed, galois."""

import json
from pathlib import Path

import pytest

from zeebra import GF, InputError, PolynomialRing


CASES = json.loads(Path(__file__).with_name("extension_encoding_cases.json").read_text())


def digits(value, prime, degree):
    return [(value // prime**i) % prime for i in range(degree)]


def encoded(element, prime):
    terms = element.terms()
    assert not terms or (len(terms) == 1 and terms[0][1] == (0,))
    return sum(value * prime**i for coefficients, _ in terms
               for i, value in enumerate(coefficients))


@pytest.mark.parametrize("case", CASES["fields"], ids=lambda case: case["id"])
def test_zeebra_extension_encoding(case):
    prime, degree = case["characteristic"], case["degree"]
    field = GF(prime, degree) if case["default"] else GF(prime, degree, modulus=case["modulus"])
    assert list(field.modulus) == case["modulus"]
    ring = PolynomialRing(field, ["x"])
    left = ring([(digits(case["left"], prime, degree), (0,))])
    right = ring([(digits(case["right"], prime, degree), (0,))])
    assert encoded(left, prime) == case["left"]
    assert encoded(right, prime) == case["right"]
    assert encoded(left + right, prime) == case["sum"]
    assert encoded(left * right, prime) == case["product"]


def test_same_order_is_not_a_field_identity():
    conway = GF(2, 8)
    aes = GF(2, 8, modulus=CASES["fields"][2]["modulus"])
    assert conway.order == aes.order == 256
    assert conway != aes
    assert GF(2, 8, name="b") != conway
    default_ring = PolynomialRing(conway, ["x"])
    aes_ring = PolynomialRing(aes, ["x"])
    with pytest.raises(InputError, match="no embedding"):
        default_ring(aes_ring.generator)


def test_unavailable_compatible_default_needs_explicit_modulus():
    case = CASES["unavailable_compatible_default"]
    prime, degree = case["characteristic"], case["degree"]
    assert list(GF(prime, degree).modulus) == case["zeebra_modulus"]
    assert case["zeebra_modulus"] != case["galois_modulus"]
    assert list(GF(prime, degree, modulus=case["galois_modulus"]).modulus) == case["galois_modulus"]


def test_galois_reference_when_installed():
    galois = pytest.importorskip("galois")
    assert galois.__version__ == CASES["reference"].split("==")[1]
    for case in CASES["fields"]:
        prime, degree = case["characteristic"], case["degree"]
        options = {}
        if not case["default"]:
            options["irreducible_poly"] = galois.Poly(case["modulus"][::-1], field=galois.GF(prime))
        field = galois.GF(prime**degree, **options)
        assert list(map(int, field.irreducible_poly.coeffs[::-1])) == case["modulus"]
        assert int(field.primitive_element) == case["primitive_element"]
        left, right = field(case["left"]), field(case["right"])
        assert int(left + right) == case["sum"]
        assert int(left * right) == case["product"]
    incompatible = CASES["unavailable_compatible_default"]
    field = galois.GF(incompatible["characteristic"] ** incompatible["degree"])
    assert list(map(int, field.irreducible_poly.coeffs[::-1])) == incompatible["galois_modulus"]
    conway = galois.GF(256)
    aes_poly = galois.Poly(CASES["fields"][2]["modulus"][::-1], field=galois.GF(2))
    aes = galois.GF(256, irreducible_poly=aes_poly)
    with pytest.raises(TypeError):
        _ = conway(87) + aes(131)
    first = galois.GF(4, primitive_element=2)
    second = galois.GF(4, primitive_element=3)
    assert first is not second
    with pytest.raises(TypeError):
        _ = first(1) + second(1)
