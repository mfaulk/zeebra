"""Finite-field linear and Reed-Solomon codes backed by Zeebra's Rust codes."""

from __future__ import annotations

from typing import NamedTuple

from . import InputError, ZeebraError, _native
from ._field_array import field_array_class


class CodeError(ZeebraError):
    """A received word cannot be corrected by the requested code."""


class Correction(NamedTuple):
    codeword: np.ndarray
    message: np.ndarray
    error_positions: tuple[int, ...]


def _vector(value, field, length, name):
    import numpy as np

    if type(value) is not field:
        raise InputError(f"{name} must belong to the same field")
    if value.shape != (length,):
        raise InputError(f"{name} must have length {length}")
    return [int(x) for x in np.asarray(value)]


def _answer(raw, field):
    word, message, positions = raw
    return Correction(field(word), field(message), tuple(positions))


def _apply(call):
    try:
        return call()
    except ValueError as error:
        raise CodeError(str(error)) from error


class LinearCode:
    """A row generator or parity-check matrix over GF(2) or GF(17)."""

    def __init__(self, *, generator=None, parity_check=None):
        import numpy as np

        if (generator is None) == (parity_check is None):
            raise InputError("supply exactly one of generator and parity_check")
        matrix = generator if generator is not None else parity_check
        if not isinstance(matrix, np.ndarray) or not hasattr(type(matrix), "field"):
            raise InputError("code matrix must be a field array")
        if matrix.ndim != 2 or matrix.shape[1] == 0:
            raise InputError("code matrix must have two dimensions and nonzero length")
        self.field = type(matrix)
        self._parity = parity_check is not None
        self._rows, self.length = matrix.shape
        self._entries = [int(x) for x in np.asarray(matrix).flat]
        if not self.field.is_prime_field or self.field.order not in (2, 17):
            raise InputError("linear codes currently support GF(2) and GF(17)")
        try:
            length, self.dimension, gen, gen_rows, check, check_rows, info = (
                _native.linear_code_info(self.field.order, self._rows, self.length,
                                         self._entries, self._parity))
        except ValueError as error:
            raise InputError(str(error)) from error
        self.generator = self.field(np.asarray(gen).reshape(gen_rows, length))
        self.parity_check = self.field(np.asarray(check).reshape(check_rows, length))
        self.information_set = tuple(info)

    def _run(self, operation, word, length, budget=100_000):
        entries = _vector(word, self.field, length, "word")
        return _apply(lambda: _native.linear_code_apply(
            operation, self.field.order, self._rows, self.length, self._entries,
            self._parity, entries, budget))

    def encode(self, message, *, systematic=False):
        result = self._run("encode_systematic" if systematic else "encode",
                           message, self.dimension)
        return self.field(result[0])

    def syndrome(self, word):
        return self.field(self._run("syndrome", word, self.length)[0])

    def decode(self, received, *, budget=100_000):
        return _answer(self._run("decode", received, self.length, budget), self.field)


class ReedSolomon:
    """Evaluation code on a power-of-two root domain over GF(17) or GF(257)."""

    def __init__(self, field, length, message_length, *, root=None):
        if not isinstance(field, type) or not hasattr(field, "field"):
            raise InputError("field must be a field array class")
        if not field.is_prime_field or field.order not in (17, 257):
            raise InputError("Reed-Solomon currently supports GF(17) and GF(257)")
        if not isinstance(length, int) or length <= 0 or length & (length - 1) or (field.order - 1) % length:
            raise InputError("block length must be a power of two dividing p - 1")
        if not isinstance(message_length, int) or not 0 <= message_length <= length:
            raise InputError("message length must lie between zero and block length")
        self.field = field
        self.length = length
        self.dimension = message_length
        if root is None:
            preferred = pow(3, (field.order - 1) // length, field.order)
            candidates = (preferred, *range(1, field.order))
            root = next(candidate for candidate in candidates
                        if pow(candidate, length, field.order) == 1 and
                        (length == 1 or pow(candidate, length // 2, field.order) != 1))
        self.root = int(root)
        try:
            _native.rs_code_apply("check", field.order, length, message_length,
                                  self.root, [], [])
        except ValueError as error:
            raise InputError(str(error)) from error

    def _run(self, operation, word, length, erasures=()):
        entries = _vector(word, self.field, length, "word")
        return _apply(lambda: _native.rs_code_apply(
            operation, self.field.order, self.length, self.dimension,
            self.root, entries, list(erasures)))

    def encode(self, message, *, systematic=False):
        result = self._run("encode_systematic" if systematic else "encode",
                           message, self.dimension)
        return self.field(result[0])

    def syndromes(self, word):
        return self.field(self._run("syndromes", word, self.length)[0])

    def decode(self, received):
        return _answer(self._run("decode", received, self.length), self.field)

    def recover_erasures(self, received, erasures):
        positions = tuple(int(x) for x in erasures)
        if len(set(positions)) > self.length - self.dimension:
            raise InputError("too many erasures")
        if any(x < 0 or x >= self.length for x in positions):
            raise InputError("erasures contain an out-of-range position")
        return _answer(self._run("recover_erasures", received, self.length, positions), self.field)
