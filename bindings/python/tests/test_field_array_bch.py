"""BCH symbol and root representations and bounded correction (#2688)."""

import pytest

from zeebra import BCHCode, CodeError, GF, InputError, field_array_class


def test_binary_15_7_generator_word_and_two_error_correction():
    symbols, roots = field_array_class(2), field_array_class(16)
    code = BCHCode(symbols, 15, 5, root_field=roots, root=2)
    assert (code.length, code.dimension, code.max_errors, code.offset) == (15, 7, 2, 1)
    generator = [1, 0, 0, 0, 1, 0, 1, 1, 1]
    assert [int(c) for c in code.generator_polynomial.coefficients()] == generator
    message = symbols([1, 0, 1, 1, 0, 0, 1])
    word = code.encode(message)
    oracle = [sum(int(message[i]) * generator[j] for i in range(7)
                  for j in range(9) if i + j == position) % 2 for position in range(15)]
    assert word.tolist() == oracle
    assert type(code.syndromes(word)) is roots
    assert code.syndromes(word).tolist() == [0] * 4
    received = word.copy()
    for index in (3, 11):
        received[index] = symbols(1 - int(received[index]))
    correction = code.decode(received)
    assert correction.codeword.tolist() == word.tolist()
    assert correction.message.tolist() == message.tolist()
    assert correction.error_positions == (3, 11)
    received[8] = symbols(1 - int(received[8]))
    with pytest.raises(CodeError):
        code.decode(received)


def test_other_supported_fields_and_rejected_parameters():
    F2, F7 = field_array_class(2), field_array_class(7)
    code = BCHCode(F7, 6, 5, root_field=F7, root=3)
    message = F7([1] * code.dimension)
    assert code.decode(code.encode(message)).message.tolist() == message.tolist()
    assert code.syndromes(code.encode(message)).tolist() == [0] * 4
    assert BCHCode(F2, 15, 5).dimension == 7
    binary_256 = BCHCode(F2, 15, 5, root_field=field_array_class(256))
    assert binary_256.dimension > 0
    with pytest.raises(InputError, match="designed distance"):
        BCHCode(F2, 15, 16)
    with pytest.raises(InputError, match="length"):
        BCHCode(F2, 0, 1)
    with pytest.raises(InputError, match="primitive"):
        BCHCode(F2, 15, 5, root=1)
    with pytest.raises(InputError, match="characteristic"):
        BCHCode(F2, 15, 5, root_field=field_array_class(9))
    with pytest.raises(InputError, match="unsupported"):
        BCHCode(F2, 15, 5, root_field=field_array_class(GF(2, 4,
                                                       modulus=[1, 0, 0, 1, 1])))
    with pytest.raises(InputError, match="same field"):
        code.encode(F2([1] * code.dimension))
    with pytest.raises(InputError, match="length"):
        code.decode(F7([1]))


def test_galois_comparison_after_matching_order_and_systematic_mode():
    galois = pytest.importorskip("galois")
    F = field_array_class(2)
    code = BCHCode(F, 15, 5, root_field=field_array_class(16), root=2)
    reference = galois.BCH(15, 7, field=galois.GF(2), systematic=False)
    assert reference.generator_poly.coeffs.tolist()[::-1] == [
        int(c) for c in code.generator_polynomial.coefficients()]
    message = F([1, 0, 1, 1, 0, 0, 1])
    assert code.encode(message).tolist() == reference.encode(
        galois.GF(2)(message.tolist()[::-1])).tolist()[::-1]
    changed = code.encode(message).copy()
    changed[3] = F(1 - int(changed[3]))
    assert code.decode(changed).message.tolist() == reference.decode(
        galois.GF(2)(changed.tolist()[::-1])).tolist()[::-1]
