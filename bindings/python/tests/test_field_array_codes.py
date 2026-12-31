import numpy as np
import pytest

from zeebra import CodeError, InputError, LinearCode, ReedSolomon, field_array_class


def test_binary_linear_code_generator_orientation_and_correction():
    F = field_array_class(2)
    parity = F([[1, 0, 1, 0, 1, 0, 1],
                [0, 1, 1, 0, 0, 1, 1],
                [0, 0, 0, 1, 1, 1, 1]])
    code = LinearCode(parity_check=parity)
    assert (code.length, code.dimension) == (7, 4)
    assert code.generator.shape == (4, 7)
    assert code.parity_check.shape == (3, 7)
    assert np.asarray(code.generator @ code.parity_check.T).tolist() == [[0] * 3] * 4
    message = F([1, 0, 1, 1])
    word = code.encode(message)
    assert type(word) is F and word.shape == (7,)
    assert code.syndrome(word).tolist() == [0, 0, 0]
    systematic = code.encode(message, systematic=True)
    assert systematic[list(code.information_set)].tolist() == message.tolist()
    corrupted = word.copy()
    corrupted[5] = F(1 - int(corrupted[5]))
    correction = code.decode(corrupted)
    assert correction.codeword.tolist() == word.tolist()
    assert correction.error_positions == (5,)
    with pytest.raises(InputError, match="length"):
        code.encode(F([1]))


def test_reed_solomon_errors_erasures_and_scalar_oracle():
    F = field_array_class(17)
    code = ReedSolomon(F, 8, 4)
    message = F([1, 2, 3, 4])
    word = code.encode(message)
    root = pow(3, 2, 17)
    assert word.tolist() == [sum(int(message[j]) * pow(root, i * j, 17)
                                  for j in range(4)) % 17 for i in range(8)]
    assert code.syndromes(word).tolist() == [0] * 4
    assert code.encode(message, systematic=True)[:4].tolist() == message.tolist()
    changed = word.copy()
    changed[2], changed[6] = F((int(word[2]) + 1) % 17), F((int(word[6]) + 2) % 17)
    correction = code.decode(changed)
    assert correction.codeword.tolist() == word.tolist()
    assert correction.message.tolist() == message.tolist()
    assert correction.error_positions == (2, 6)
    erased = word.copy()
    for index in (1, 3, 5, 7):
        erased[index] = F(0)
    recovered = code.recover_erasures(erased, [1, 3, 5, 7])
    assert recovered.codeword.tolist() == word.tolist()
    assert recovered.error_positions == (1, 3, 5, 7)
    with pytest.raises(InputError, match="erasures"):
        code.recover_erasures(erased, [0, 1, 2, 3, 4])
    with pytest.raises(InputError, match="length"):
        code.decode(F([1]))


def test_code_input_validation_and_error_type():
    F = field_array_class(17)
    with pytest.raises(InputError, match="message length"):
        ReedSolomon(F, 8, 9)
    with pytest.raises(InputError, match="primitive"):
        ReedSolomon(F, 8, 4, root=1)
    with pytest.raises(InputError, match="same field"):
        LinearCode(generator=F([[1, 0]])).encode(field_array_class(2)([1]))
    assert issubclass(CodeError, Exception)


def test_reed_solomon_matches_galois_polynomial_conventions():
    galois = pytest.importorskip("galois")
    F = field_array_class(17)
    code = ReedSolomon(F, 8, 4)
    message = F([1, 2, 3, 4])
    reference_field = galois.GF(17)
    points = reference_field([pow(code.root, i, 17) for i in range(8)])
    reference_polynomial = galois.Poly(reference_field(message[::-1].tolist()))
    reference_word = reference_polynomial(points)
    assert code.encode(message).tolist() == reference_word.tolist()
    changed = code.encode(message).copy()
    changed[2] = F((int(changed[2]) + 1) % 17)
    changed[6] = F((int(changed[6]) + 2) % 17)
    correction = code.decode(changed)
    # Interpolating any k corrected evaluations in galois recovers the same
    # ascending polynomial coefficients as Zeebra's decoder.
    interpolated = galois.lagrange_poly(points[:4], reference_field(correction.codeword[:4].tolist()))
    assert interpolated == reference_polynomial
