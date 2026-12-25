#!/usr/bin/env python3
"""Reference vectors for `codes::LinearCode` and `codes::BchCode` (#2359).

Run with the Python of a SageMath installation (the `python` of a conda-forge `sage`
environment, or `sage -python` where the launcher has it), from the repository root:

    python tools/reference/2359-linear-bch.py > tests/fixtures/codes/2359-linear-bch.txt

The output is deterministic for a given Sage version: the seed is fixed below. CI has no Sage, so
the output is committed and `tests/linear_codes_reference.rs` reads it.

Format, one record per line, tokens separated by single spaces. A matrix is
`<rows> <columns> <entries, row-major>`.

    field <name>                  every `code` that follows is over this field
    code <index>
    G <matrix>                    the generator given to LinearCode, of rank 1..n-1
    params <n> <k>                C.length(), C.dimension()
    systematic <matrix>           C.systematic_generator_matrix()
    H <matrix>                    C.parity_check_matrix()
    dual <matrix>                 C.dual_code().systematic_generator_matrix()
    message <k entries>           only where G has independent rows
    codeword <n entries>          message * G, which Sage confirms is in C
    word <n entries>              an arbitrary word
    syndrome <n-k entries>        C.syndrome(word), which is H * word
    member <0|1>                  word in C
    nearest <distance>            the weight of word - D.decode_to_code(word), D the syndrome decoder
    weights <n+1 counts>          C.weight_distribution(), only for a small code
    distance <d>                  its first nonzero weight, checked against C.minimum_distance()
                                  where Sage has one; for k = 1, the weight of the generator
    covering <radius>             C.decoder("Syndrome").maximum_error_weight(), only for a small code
    end

    hamming <field> <r> <n> <k> <weights | ->       codes.HammingCode(GF(q), r)
    simplex <field> <r> <n> <k> <weights | ->       its dual

    bch <symbol field> <root field> <n> <offset> <designed distance>
    root <element of the root field>                the primitive n-th root of unity used
    g <coefficients, low order first>               C.generator_polynomial()
    k <dimension>
    weights <n+1 counts | ->                        C.weight_distribution(), only for a small code
    end

    codes.BCHCode(GF(p), n, designed distance, offset=offset, primitive_root=root)

A prime-field entry is its residue in decimal. A GF(2^m) entry is the integer whose bit i is the
coefficient of x^i over the modulus: x^4 + x + 1, x^5 + x^2 + 1, x^8 + x^4 + x^3 + x + 1. An entry
of GF(5^3) or GF(13^4) is `[c0,c1,...]`, the coefficients of the element over the modulus
x^3 + x^2 + 1 or x^4 + x^3 + 1, low order first.
"""

from sage.all import (
    GF,
    ZZ,
    LinearCode,
    PolynomialRing,
    codes,
    gcd,
    random_matrix,
    random_vector,
    set_random_seed,
)
from sage.version import version

SEED = 2359
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2**64 - 2**32 + 1

# The most codewords a weight distribution is taken over, and the most cosets a syndrome decoder
# is built for.
MAX_CODEWORDS = 2**17
MAX_COSETS = 5000


def prime_token(element):
    return str(int(element))


def bits_token(element):
    return str(sum(int(c) << i for i, c in enumerate(element.polynomial().list())))


def list_token(degree):
    def token(element):
        coefficients = [int(c) for c in element.polynomial().list()]
        coefficients += [0] * (degree - len(coefficients))
        return "[" + ",".join(str(c) for c in coefficients) + "]"

    return token


def binary_field(modulus_exponents):
    x = PolynomialRing(GF(2), "x").gen()
    modulus = sum(x**e for e in modulus_exponents)
    return GF(2 ** modulus.degree(), "a", modulus=modulus)


GF16 = binary_field([4, 1, 0])
GF32 = binary_field([5, 2, 0])
GF256 = binary_field([8, 4, 3, 1, 0])
X5 = PolynomialRing(GF(5), "x").gen()
GF125 = GF(5**3, "a", modulus=X5**3 + X5**2 + 1)
X13 = PolynomialRing(GF(13), "x").gen()
GF13POW4 = GF(13**4, "a", modulus=X13**4 + X13**3 + 1)


def emit_matrix(label, m, token):
    entries = [token(e) for row in m.rows() for e in row]
    print(" ".join([label, str(m.nrows()), str(m.ncols())] + entries))


def emit_vector(label, v, token):
    print(" ".join([label] + [token(e) for e in v]))


def emit_weights(label, distribution):
    print(" ".join([label] + [str(count) for count in distribution]))


def weight_distribution(code):
    """Sage's weight distribution, or a walk over the code where Sage's GAP route cannot convert
    the field (an extension that is not defined by a Conway polynomial)."""
    try:
        return code.weight_distribution()
    except NotImplementedError:
        distribution = [0] * (code.length() + 1)
        for codeword in code:
            distribution[codeword.hamming_weight()] += 1
        return distribution


def emit_code(index, g, token):
    field = g.base_ring()
    q = field.order()
    code = LinearCode(g)
    n, k = code.length(), code.dimension()
    small = q**k <= MAX_CODEWORDS
    decoder = None
    if small and q ** (n - k) <= MAX_COSETS:
        decoder = code.decoder("Syndrome")

    print(f"code {index}")
    emit_matrix("G", g, token)
    print(f"params {n} {k}")
    emit_matrix("systematic", code.systematic_generator_matrix(), token)
    emit_matrix("H", code.parity_check_matrix(), token)
    emit_matrix("dual", code.dual_code().systematic_generator_matrix(), token)
    if g.rank() == g.nrows():
        for _ in range(2):
            message = random_vector(field, k)
            assert message * g in code
            emit_vector("message", message, token)
            emit_vector("codeword", message * g, token)
    words = [random_vector(field, n) for _ in range(3)]
    # A codeword, and a codeword with one symbol changed.
    words.append(random_vector(field, k) * code.generator_matrix())
    damaged = random_vector(field, k) * code.generator_matrix()
    damaged[int(ZZ.random_element(0, n))] += field.one()
    words.append(damaged)
    for word in words:
        emit_vector("word", word, token)
        emit_vector("syndrome", code.syndrome(word), token)
        print(f"member {int(word in code)}")
        if decoder is not None:
            print(f"nearest {(word - decoder.decode_to_code(word)).hamming_weight()}")
    if small:
        distribution = weight_distribution(code)
        emit_weights("weights", distribution)
        distance = min(w for w in range(1, n + 1) if distribution[w])
        try:
            assert code.minimum_distance() == distance
        except NotImplementedError:
            pass
        print(f"distance {distance}")
    elif k == 1:
        print(f"distance {code.generator_matrix().row(0).hamming_weight()}")
    if decoder is not None:
        print(f"covering {decoder.maximum_error_weight()}")
    print("end")


def linear_fields():
    # (name, field, token writer, greatest length, cases)
    return [
        ("gf2", GF(2), prime_token, 10, 14),
        ("zp7", GF(7), prime_token, 6, 10),
        ("goldilocks", GF(GOLDILOCKS), prime_token, 6, 8),
        ("bn254_fr", GF(BN254_FR), prime_token, 5, 6),
        ("gf13pow4", GF13POW4, list_token(4), 5, 6),
        ("gf16", GF16, bits_token, 5, 8),
    ]


def emit_linear_codes():
    for name, field, token, longest, count in linear_fields():
        print(f"field {name}")
        index = 0
        while index < count:
            n = int(ZZ.random_element(2, longest + 1))
            rows = int(ZZ.random_element(1, n))
            g = random_matrix(field, rows, n)
            # Every third case has dependent rows: a combination of the others is appended.
            if index % 3 == 2:
                g = g.stack(random_matrix(field, 1, rows) * g)
            if not 1 <= g.rank() <= n - 1:
                continue
            emit_code(index, g, token)
            index += 1


def emit_families():
    for name, field, r in [
        ("gf2", GF(2), 2),
        ("gf2", GF(2), 3),
        ("gf2", GF(2), 4),
        ("gf2", GF(2), 5),
        ("gf3", GF(3), 2),
        ("gf3", GF(3), 3),
        ("zp7", GF(7), 2),
        ("zp7", GF(7), 3),
        ("gf16", GF16, 2),
    ]:
        hamming = codes.HammingCode(field, r)
        for label, code in [("hamming", hamming), ("simplex", hamming.dual_code())]:
            n, k = code.length(), code.dimension()
            weights = ["-"]
            if field.order() ** k <= MAX_CODEWORDS:
                weights = [str(count) for count in weight_distribution(code)]
            print(" ".join([label, name, str(r), str(n), str(k)] + weights))


def bch_cases():
    # (symbol field name, symbol field, root field name, root field, root token, cases)
    # Each case is (n, offset, designed distance). Sage takes the root only from the smallest
    # extension that holds one, so every n here has that extension as its root field.
    return [
        ("gf2", GF(2), "gf16", GF16, bits_token,
         [(15, 1, 2), (15, 1, 3), (15, 1, 5), (15, 1, 7), (15, 1, 9), (15, 0, 4), (15, 14, 4),
          (15, 3, 3), (15, 5, 6), (5, 1, 2), (5, 0, 3)]),
        ("gf2", GF(2), "gf32", GF32, bits_token,
         [(31, 1, 3), (31, 1, 5), (31, 1, 7), (31, 1, 11), (31, 1, 15), (31, 0, 6), (31, 9, 4)]),
        ("gf2", GF(2), "gf256", GF256, bits_token,
         [(255, 1, 5), (255, 1, 21), (255, 0, 10), (85, 1, 7), (51, 1, 5), (51, 3, 9),
          (17, 1, 3), (17, 1, 5)]),
        ("gf5", GF(5), "gf125", GF125, list_token(3),
         [(124, 1, 3), (124, 1, 5), (124, 0, 7), (62, 1, 6), (31, 1, 4), (31, 1, 9), (31, 1, 11),
          (31, 30, 13)]),
        ("gf13", GF(13), "gf13pow4", GF13POW4, list_token(4),
         [(17, 1, 3), (17, 1, 6), (17, 0, 8), (85, 1, 5), (238, 1, 7)]),
        ("zp7", GF(7), "zp7", GF(7), prime_token,
         [(6, 1, 5), (6, 0, 4), (6, 1, 2), (6, 4, 3), (3, 1, 2), (2, 1, 2)]),
        ("goldilocks", GF(GOLDILOCKS), "goldilocks", GF(GOLDILOCKS), prime_token,
         [(16, 1, 5), (15, 0, 8), (17, 1, 9), (51, 7, 12)]),
        ("bn254_fr", GF(BN254_FR), "bn254_fr", GF(BN254_FR), prime_token,
         [(16, 1, 7), (13, 1, 6), (9, 0, 4), (26, 3, 9)]),
    ]


def emit_bch_codes():
    for symbol_name, symbol_field, root_name, root_field, root_token, cases in bch_cases():
        for n, offset, designed in cases:
            # A primitive n-th root of unity, and not always the one zeta returns.
            while True:
                j = int(ZZ.random_element(1, n + 1))
                if gcd(j, n) == 1:
                    break
            root = root_field.zeta(n) ** j
            assert root.multiplicative_order() == n
            code = codes.BCHCode(symbol_field, n, designed, offset=offset, primitive_root=root)
            k = code.dimension()
            print(f"bch {symbol_name} {root_name} {n} {offset} {designed}")
            print(f"root {root_token(root)}")
            emit_vector("g", code.generator_polynomial().list(), prime_token)
            print(f"k {k}")
            if k == 0:
                emit_weights("weights", [1] + [0] * n)
            elif symbol_field.order() ** k <= MAX_CODEWORDS:
                emit_weights("weights", weight_distribution(LinearCode(code.generator_matrix())))
            else:
                print("weights -")
            print("end")


def main():
    set_random_seed(SEED)
    print(f"# Generated by tools/reference/2359-linear-bch.py, seed {SEED}, with SageMath {version}.")
    print("# Do not edit; the format is described at the top of that script.")
    emit_linear_codes()
    emit_families()
    emit_bch_codes()


if __name__ == "__main__":
    main()
