#!/usr/bin/env python3
"""Compatibility and buffering checks for the m33-basis-v1 digest."""
import hashlib
from pathlib import Path
import random
import subprocess
import sys
import unittest
from unittest.mock import patch

EXTERNAL = Path(__file__).resolve().parents[1] / 'external'
sys.path.insert(0, str(EXTERNAL))
import basis_digest as digest

MODULUS = 32003
VARIABLES = ['x1', 'x2']


def legacy_bytes(basis):
    """Independent whole-buffer encoder for canonical two-variable inputs."""
    elements = []
    for polynomial in basis:
        data = bytearray()
        for powers, coefficient in polynomial:
            for power in powers:
                while power >= 128:
                    power, low = divmod(power, 128)
                    data.append(128 + low)
                data.append(power)
            data.extend(str(coefficient).encode('ascii'))
            data.append(ord(';'))
        if data:
            elements.append(data)
    return b'm33-basis-v1 32003 2\n' + b''.join(
        len(data).to_bytes(4, 'little') + data for data in sorted(elements))


def synthetic_basis(count):
    rng = random.Random(2025)
    return [(((0, 0), rng.randrange(1, MODULUS)), ((i + 1, 0), 1)) for i in range(count)]


class BasisDigestTest(unittest.TestCase):
    def test_rust_vectors(self):
        # Frozen with examples/support/basis_digest.rs over Zp32003. Rust takes the
        # monic forms in the comments. Python must also combine terms and normalize.
        empty = '63f5314cbb3596c69dd8c64867e2b0348123d620b85cf7472b78a856328d5005'
        vectors = [
            ([], empty),
            (['0', 'x1-x1'], empty),
            # x2^2+32002, x1*x2+2, x1^2+3*x2
            (['6*x2+2*x1^2', '2+x1*x2', 'x2^2-1'],
             '8fb196a0f7de4f7d36d2d8c6b34fb80eebd5f04658fcc799e1f2583781e5fefc'),
            # x1^128+2*x1^127+3*x2, x2^16384+9*x2^16383+1
            (['1+9*x2^16383+x2^16384', 'x1^127+3*x2+x1^128+x1^127'],
             'dedb510779d72cd9d90bff5abc82cc2a1dbc384053cdce23a327a0faa3317d8b'),
            # x1+3*x2+5 twice, plus zero
            (['x1+3*x2+5', '0', '10+6*x2+2*x1'],
             '76bb88d075b5bba7a7c682f03acaac523eb52d5872aa1bc608e4665157d00f1a'),
        ]
        for texts, expected in vectors:
            with self.subTest(texts=texts):
                self.assertEqual(digest.basis_digest(texts, MODULUS, VARIABLES), expected)
                output = subprocess.check_output(
                    [sys.executable, EXTERNAL / 'basis_digest.py', '--modulus', str(MODULUS),
                     '--variables', ','.join(VARIABLES)], input='\n'.join(texts), text=True)
                self.assertEqual(output.strip(), expected)

    def test_corrupt_term_changes_digest(self):
        basis = synthetic_basis(8)
        expected = hashlib.sha256(legacy_bytes(basis)).hexdigest()
        self.assertEqual(digest.digest_canonical(basis, MODULUS, 2), expected)
        (powers, coefficient), leading = basis[0]
        basis[0] = ((powers, MODULUS - coefficient), leading)
        self.assertNotEqual(digest.digest_canonical(basis, MODULUS, 2), expected)

    def test_legacy_encoding(self):
        # Include a length prefix spanning more than one nonzero byte.
        long_element = tuple(((i, 1), 1) for i in range(256))
        for count in (0, 1, 127, 128, 1024):
            with self.subTest(count=count):
                basis = synthetic_basis(count) + [(), long_element]
                expected = hashlib.sha256(legacy_bytes(basis)).hexdigest()
                self.assertEqual(digest.digest_canonical(reversed(basis), MODULUS, 2), expected)

    def test_largest_hash_update(self):
        # Only the header, a length or one encoded element should reach the hasher at once.
        basis = synthetic_basis(4096)
        payload = legacy_bytes(basis)
        expected = hashlib.sha256(payload).hexdigest()
        sha256 = hashlib.sha256
        sizes = []

        class Recorder:
            def __init__(self, data=b''):
                self.inner = sha256()
                self.update(data)

            def update(self, data):
                sizes.append(len(data))
                self.inner.update(data)

            def hexdigest(self):
                return self.inner.hexdigest()

        with patch.object(digest.hashlib, 'sha256', Recorder):
            self.assertEqual(digest.digest_canonical(basis, MODULUS, 2), expected)
        self.assertEqual(sum(sizes), len(payload))
        # Two terms take at most 8 + 5 bytes here, smaller than the header.
        self.assertLessEqual(max(sizes), len(b'm33-basis-v1 32003 2\n'))


if __name__ == '__main__':
    unittest.main()
