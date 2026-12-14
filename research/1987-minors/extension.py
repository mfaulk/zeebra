"""Polynomial-basis binary extension arithmetic for the #1850 traces."""
import numpy as np

# BinaryFieldElement and Gf256Mq in the #1850 generator.
MODULUS = {'gf16': 0b1_0011, 'gf256': 0b1_0001_1101}


def products(field):
    modulus = MODULUS[field]
    q = 1 << (modulus.bit_length() - 1)
    table = np.zeros((q, q), dtype=np.uint8)
    for a in range(q):
        for b in range(1, q):
            # a*b = x*(a*(b >> 1)) + a*(b & 1) over GF(2).
            value = int(table[a, b >> 1]) << 1
            if value >= q:
                value ^= modulus
            table[a, b] = value ^ (a if b & 1 else 0)
    return table


def packed_pivots(columns, height, table):
    """Yield rank-increasing column indices using one byte per field element."""
    if not 0 < height <= 1024:
        raise ValueError('extension rank helper limited to 1024 rows')
    basis = {}
    for j, column in enumerate(columns):
        if column.shape != (height,) or column.dtype != np.uint8 or column.max() >= len(table):
            raise ValueError('expected one byte per binary field element')
        value = int.from_bytes(column.tobytes(), 'little')
        while value:
            i = (value.bit_length() - 1) // 8
            c = value >> (8 * i)
            if i in basis:
                value ^= basis[i][c]
                continue
            # Cache all multiples of this normalized pivot. Adding the
            # multiple with leading byte c clears that coordinate by XOR.
            raw = np.frombuffer(value.to_bytes(i + 1, 'little'), dtype=np.uint8)
            inverse = np.flatnonzero(table[c] == 1).item()
            multiples = table[:, table[inverse, raw]]
            basis[i] = [int.from_bytes(row.tobytes(), 'little') for row in multiples]
            yield j
            break
        if len(basis) == height:
            return
