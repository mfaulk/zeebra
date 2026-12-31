"""Finite-field linear and Reed-Solomon codes backed by Zeebra's Rust codes."""

from __future__ import annotations

import operator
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


class BCHCode:
    """BCH code with prime-field symbols and explicitly encoded extension roots.

    The symbols use GF(2) with roots in GF(16), GF(32) or a supported GF(256)
    representation, or GF(7) with roots in GF(7). Coefficients and word positions
    are ordered from the constant term upward.
    """

    def __init__(self, symbol_field, length, designed_distance, *, root_field=None,
                 root=None, offset=1):
        if not isinstance(symbol_field, type) or not hasattr(symbol_field, "field"):
            raise InputError("symbol_field must be a field array class")
        if not symbol_field.is_prime_field or symbol_field.order not in (2, 7):
            raise InputError("BCH symbols currently require GF(2) or GF(7)")
        if not isinstance(length, int) or not 1 <= length <= 1024:
            raise InputError("BCH length must lie between 1 and 1024")
        if not isinstance(designed_distance, int) or not 1 <= designed_distance <= length:
            raise InputError("designed distance must lie between 1 and length")
        if root_field is None:
            if symbol_field.order == 7:
                root_field = symbol_field
            else:
                root_field = next((field_array_class(2, degree) for degree in (4, 5, 8)
                                   if (2**degree - 1) % length == 0), None)
                if root_field is None:
                    raise InputError("no supported binary root field contains this length")
        if not isinstance(root_field, type) or not hasattr(root_field, "field"):
            raise InputError("root_field must be a field array class")
        if root_field.characteristic != symbol_field.characteristic:
            raise InputError("symbol and root fields must have the same characteristic")
        modulus = 0 if root_field.degree == 1 else sum(
            int(coefficient) << power for power, coefficient in enumerate(root_field.field.modulus))
        representation = (symbol_field.order, root_field.order, modulus)
        if representation not in ((2, 16, 0x13), (2, 32, 0x25),
                                  (2, 256, 0x11d), (2, 256, 0x11b), (7, 7, 0)):
            raise InputError("unsupported symbol or root-field representation")
        if (root_field.order - 1) % length:
            raise InputError("BCH length must divide the root field's multiplicative order")
        if root is None:
            root = next((candidate for candidate in range(1, root_field.order)
                         if _has_order(root_field, candidate, length)), None)
            if root is None:
                raise InputError("no primitive root for the requested BCH length")
        elif type(root) is root_field:
            root = int(root)
        else:
            root = operator.index(root)
        if not 0 <= root < root_field.order or not _has_order(root_field, root, length):
            raise InputError("root is not primitive for the requested BCH length")
        self.field = symbol_field
        self.root_field = root_field
        self.length = length
        self.designed_distance = designed_distance
        self.offset = operator.index(offset) % length
        self.root = root_field(root)
        self._modulus = modulus
        try:
            _, self.dimension, self.max_errors, coefficients = _native.bch_code_info(
                symbol_field.order, root_field.order, modulus, length,
                designed_distance, self.offset, root)
        except ValueError as error:
            raise InputError(str(error)) from error
        from ._algebra import GF, Poly

        self.generator_polynomial = Poly(GF(symbol_field.order), coefficients)

    def _run(self, operation, word, length):
        entries = _vector(word, self.field, length, "word")
        return _apply(lambda: _native.bch_code_apply(
            operation, self.field.order, self.root_field.order, self._modulus,
            self.length, self.designed_distance, self.offset, int(self.root), entries))

    def encode(self, message):
        return self.field(self._run("encode", message, self.dimension)[0])

    def syndromes(self, word):
        return self.root_field(self._run("syndromes", word, self.length)[0])

    def decode(self, received):
        return _answer(self._run("decode", received, self.length), self.field)


def _has_order(field, encoded, length):
    """Test exact multiplicative order with the field array's ring-backed arithmetic."""
    if int(field(encoded)**length) != 1:
        return False
    divisor = 2
    remaining = length
    while divisor * divisor <= remaining:
        if remaining % divisor == 0:
            if int(field(encoded)**(length // divisor)) == 1:
                return False
            while remaining % divisor == 0:
                remaining //= divisor
        divisor += 1
    return remaining == 1 or int(field(encoded)**(length // remaining)) != 1


BchCode = BCHCode
