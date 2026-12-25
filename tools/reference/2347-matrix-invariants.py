#!/usr/bin/env python3
"""Reference vectors for `Matrix`'s characteristic and minimal polynomial, eigenvalues in the
base field and diagonalizability over it (#2347).

Run with the Python of a SageMath installation (the `python` of a conda-forge `sage`
environment, or `sage -python` where the launcher has it), from the repository root:

    python tools/reference/2347-matrix-invariants.py > tests/fixtures/linalg/2347-matrix-invariants.txt

The output is deterministic for a given Sage version: the seed is fixed below. CI has no Sage, so
the output is committed and `tests/matrix_invariants_reference.rs` reads it.

Format, one record per line, tokens separated by single spaces:

    field <name>                  every case that follows is over this field
    case <index>
    A <n> <n> <entries, row-major>
    charpoly <c0> <c1> ...        A.charpoly(), coefficients in ascending powers
    minpoly <c0> <c1> ...         A.minpoly(), coefficients in ascending powers
    eigenvalues <e> ...           the distinct roots of A.charpoly() in the field, in Sage's order
    diagonalizable <0|1>          A.is_diagonalizable(), which is over the base field
    end

A prime-field entry is its residue in decimal. A GF(13^4) entry is `[c0,c1,c2,c3]`, the
coefficients of the element over the modulus x^4 + x^3 + 1, low order first. A GF(2^8) entry is
the integer whose bit i is the coefficient of x^i over the modulus x^8 + x^4 + x^3 + x + 1.
"""

from sage.all import (
    GF,
    ZZ,
    PolynomialRing,
    block_diagonal_matrix,
    companion_matrix,
    jordan_block,
    matrix,
    random_matrix,
    set_random_seed,
)
from sage.version import version

SEED = 2347
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2**64 - 2**32 + 1


def prime_token(element):
    return str(int(element))


def gf13pow4_token(element):
    coefficients = [int(c) for c in element.polynomial().list()]
    coefficients += [0] * (4 - len(coefficients))
    return "[" + ",".join(str(c) for c in coefficients) + "]"


def gf256_token(element):
    return str(sum(int(c) << i for i, c in enumerate(element.polynomial().list())))


def fields():
    x13 = PolynomialRing(GF(13), "x").gen()
    x2 = PolynomialRing(GF(2), "x").gen()
    # (name, field, token writer, largest dimension, cases per kind)
    return [
        ("gf2", GF(2), prime_token, 9, 8),
        ("zp7", GF(7), prime_token, 8, 8),
        ("goldilocks", GF(GOLDILOCKS), prime_token, 7, 6),
        ("bn254_fr", GF(BN254_FR), prime_token, 6, 4),
        ("gf13pow4", GF(13**4, "a", modulus=x13**4 + x13**3 + 1), gf13pow4_token, 6, 5),
        ("gf256", GF(2**8, "a", modulus=x2**8 + x2**4 + x2**3 + x2 + 1), gf256_token, 6, 5),
    ]


def random_invertible(field, size):
    while True:
        candidate = random_matrix(field, size, size)
        if candidate.is_invertible():
            return candidate


def conjugate(block):
    """`block` in a random basis, so that its structure is not visible in the entries."""
    change = random_invertible(block.base_ring(), block.nrows())
    return change * block * change.inverse()


def jordan_sum(field, largest):
    """Jordan blocks on two eigenvalues of the field: usually derogatory, rarely diagonalizable."""
    eigenvalues = [field.random_element(), field.random_element()]
    blocks, size = [], 0
    while size < largest and len(blocks) < 4:
        block = int(ZZ.random_element(1, min(3, largest - size) + 1))
        blocks.append(jordan_block(eigenvalues[int(ZZ.random_element(0, 2))], block))
        size += block
    return conjugate(block_diagonal_matrix(blocks))


def diagonal(field, largest):
    """Diagonalizable, with repeated eigenvalues: the minimal polynomial is squarefree."""
    size = int(ZZ.random_element(2, largest + 1))
    pool = [field.random_element() for _ in range(3)]
    return conjugate(matrix.diagonal(field, [pool[int(ZZ.random_element(0, 3))] for _ in range(size)]))


def companion_sum(field, largest):
    """Two companion blocks sharing a factor: the invariant factors differ by a polynomial that
    usually has no root in the field."""
    ring = PolynomialRing(field, "x")
    while True:
        shared = ring.random_element(degree=int(ZZ.random_element(1, 3))).monic()
        other = ring.random_element(degree=int(ZZ.random_element(1, 3))).monic()
        if shared.degree() >= 1 and 2 * shared.degree() + other.degree() <= largest:
            break
    blocks = [companion_matrix(shared), companion_matrix(shared * other)]
    return conjugate(block_diagonal_matrix(blocks))


def emit_case(index, a, token):
    field = a.base_ring()
    charpoly, minpoly = a.charpoly(), a.minpoly()
    roots = [root for root, _ in charpoly.roots()]
    diagonalizable = a.is_diagonalizable()
    # The definition, as a check on the call: split into distinct linear factors over the field.
    assert diagonalizable == (len(minpoly.roots()) == minpoly.degree()), (field, a)
    print(f"case {index}")
    entries = [token(e) for row in a.rows() for e in row]
    print(" ".join(["A", str(a.nrows()), str(a.ncols())] + entries))
    print(" ".join(["charpoly"] + [token(c) for c in charpoly.list()]))
    print(" ".join(["minpoly"] + [token(c) for c in minpoly.list()]))
    print(" ".join(["eigenvalues"] + [token(r) for r in roots]))
    print(f"diagonalizable {int(diagonalizable)}")
    print("end")


def main():
    set_random_seed(SEED)
    print(f"# Generated by tools/reference/2347-matrix-invariants.py, seed {SEED}, with SageMath {version}.")
    print("# Do not edit; the format is described at the top of that script.")
    for name, field, token, largest, count in fields():
        print(f"field {name}")

        def draw():
            return int(ZZ.random_element(1, largest + 1))

        cases = []
        # Arbitrary entries: cyclic almost always over a large field, often not over a small one.
        for _ in range(count):
            size = draw()
            cases.append(random_matrix(field, size, size))
        # Rank at most r by construction, so zero is a repeated eigenvalue over a large field too.
        for k in range(count):
            size = draw()
            r = max(0, size - 1 - (k % 3))
            cases.append(random_matrix(field, size, r) * random_matrix(field, r, size))
        for _ in range(count):
            cases.append(jordan_sum(field, largest))
        for _ in range(count):
            cases.append(diagonal(field, largest))
        for _ in range(count):
            cases.append(companion_sum(field, largest))
        # The zero matrix, the identity, a scalar matrix, a nilpotent block, and no matrix at all.
        cases.append(matrix(field, 3, 3))
        cases.append(matrix.identity(field, 4))
        cases.append(field.random_element() * matrix.identity(field, 3))
        cases.append(jordan_block(field(0), 4))
        cases.append(matrix(field, 0, 0))

        for index, a in enumerate(cases):
            emit_case(index, a, token)


if __name__ == "__main__":
    main()
