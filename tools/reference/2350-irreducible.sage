"""Reference values for `src/poly/univariate/irreducible.rs` (#2350), computed by SageMath.

Run with Sage, with Sage's `bin` first on PATH:

    PATH=<sage prefix>/bin:$PATH <sage prefix>/bin/sage tools/reference/2350-irreducible.sage \
        > tests/fixtures/poly/2350-irreducible.txt

The output is deterministic (fixed seed). Its format, one record per line:

    # comment
    count <q> <n> <number of monic irreducible polynomials of degree n over GF(q)>
    pattern <q> <n> <factors> <degree> <multiplicity>
    field <name>
    first <n> | <polynomial>
    primitive <0 or 1> | <polynomial>
    cyclotomic <n> | <polynomial> | <factors> <degree> <multiplicity>

A `<polynomial>` is its coefficients, constant term first, separated by `;`, each in the text
Zeebra's `Display` writes for the element. The records after a `field` line are over that field.

- `count` is PARI's `ffnbirred`, and for the small cases also a count by enumeration.
- `first` is the lexicographically least monic irreducible polynomial of degree `n`: the
  coefficient of `x^(n-1)` is compared first, and elements are ordered by Zeebra's
  `KnownOrder::element_at` index (the integer for a prime field, the bit pattern for a binary
  field, the base-`p` value of the coefficient list for an extension). Over a prime field it is
  Sage's `irreducible_element(n, algorithm='first_lexicographic')` wherever that finishes. Sage's
  search is the plain enumeration, so over a large field with no irreducible binomial of degree
  `n` it would not end; there the enumeration here starts after the binomials, which are all
  reducible by Lidl and Niederreiter, Theorem 3.75 (`x^n - a` is irreducible only if every prime
  factor of `n` divides `q - 1`, and `4 | q - 1` when `4 | n`). Over an extension field it is the
  enumeration in Zeebra's order, tested with Sage's `is_irreducible`.
- `primitive` is Sage's `f.is_irreducible() and f.is_primitive()`, and 0 for a multiple of `x`.
- `cyclotomic` is the integer `cyclotomic_polynomial(n)` reduced into the field, and the shape of
  its `factor()`: the number of distinct irreducible factors, their common degree and their
  common multiplicity.
- `pattern` is the same shape for an index too large to factor the polynomial, from
  `Zmod(m)(q).multiplicative_order()` and `euler_phi`, with `n = m * p^k` and `p` not dividing `m`.

CI has no Sage: the committed `.txt` is what the Rust tests read.
"""

from sage.version import version

set_random_seed(2350)

GOLDILOCKS = 18446744069414584321
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617


class Field:
    """A field, the text Zeebra writes for its elements, and Zeebra's enumeration of them."""

    def __init__(self, name, field, show, element_at):
        self.name = name
        self.field = field
        self.show = show
        self.element_at = element_at
        self.ring = PolynomialRing(field, "x")

    def text(self, f):
        return ";".join(self.show(c) for c in f.list())


def prime_field(name, p):
    k = GF(p)
    return Field(name, k, lambda c: str(ZZ(c)), lambda index: k(index))


def binary_field(name, modulus_bits):
    n = ZZ(modulus_bits).nbits() - 1
    k = GF(2**n, name="a", modulus=PolynomialRing(GF(2), "x")(ZZ(modulus_bits).digits(2)))
    show = lambda c: str(sum(ZZ(bit) << i for i, bit in enumerate(c.polynomial().list())))
    return Field(name, k, show, lambda index: k(ZZ(index).digits(2, padto=n)))


def coefficient_extension(name, p, modulus):
    n = len(modulus) - 1
    k = GF(p**n, name="a", modulus=PolynomialRing(GF(p), "x")(modulus))

    def show(c):
        coefficients = c.polynomial().list()
        coefficients += [0] * (n - len(coefficients))
        return "[" + ", ".join(str(ZZ(v)) for v in coefficients) + "]"

    return Field(name, k, show, lambda index: k(ZZ(index).digits(p, padto=n)))


def has_irreducible_binomial(q, n):
    return all((q - 1) % r == 0 for r in prime_divisors(n)) and (n % 4 != 0 or (q - 1) % 4 == 0)


def first_irreducible(F, n):
    q = F.field.order()
    x = F.ring.gen()
    if F.field.is_prime_field() and (q < 1000 or has_irreducible_binomial(q, n)):
        return F.ring.irreducible_element(n, algorithm="first_lexicographic")
    # The tail's coefficients are the base-q digits of a counter, in Zeebra's element order.
    start = 0 if q < 1000 or has_irreducible_binomial(q, n) or n == 1 else q
    counter = start
    while True:
        digits = ZZ(counter).digits(q, padto=n)
        f = x**n + sum(F.element_at(d) * x**i for i, d in enumerate(digits))
        if f.is_irreducible():
            return f
        counter += 1


def is_primitive(f):
    # Sage's `is_primitive` raises on `c * x`, whose root is zero.
    return f.degree() >= 1 and f[0] != 0 and f.is_irreducible() and f.is_primitive()


def cyclotomic_record(F, n):
    # The integer polynomial, reduced. `F.ring.cyclotomic_polynomial(n)` is wrong in Sage 10.10
    # over a prime above 2^63: over Goldilocks at n = 45 and n = 52 it writes -1 as
    # 9223372034707292160, and the result does not divide x^n - 1.
    f = F.ring(cyclotomic_polynomial(n))
    assert (F.ring.gen() ** n - 1) % f == 0
    factors = list(f.factor())
    degrees = {g.degree() for g, _ in factors}
    multiplicities = {e for _, e in factors}
    assert len(degrees) == 1 and len(multiplicities) == 1
    print(f"cyclotomic {n} | {F.text(f)} | {len(factors)} {degrees.pop()} {multiplicities.pop()}")


def pattern_record(q, n):
    p = ZZ(q).prime_divisors()[0]
    k = ZZ(n).valuation(p)
    m = n // p**k
    degree = 1 if m == 1 else Zmod(m)(q).multiplicative_order()
    print(f"pattern {q} {n} {euler_phi(m) // degree} {degree} {euler_phi(p**k)}")


def monic_polynomials(F, n):
    x = F.ring.gen()
    q = F.field.order()
    for counter in range(q**n):
        digits = ZZ(counter).digits(q, padto=n)
        yield x**n + sum(F.element_at(d) * x**i for i, d in enumerate(digits))


def sample(F, n, how_many):
    """Random polynomials of degree `n`: half of them irreducible, and some not monic."""
    out = []
    for i in range(how_many):
        if i % 2 == 0:
            f = F.ring.irreducible_element(n, algorithm="random")
        else:
            f = F.ring.random_element(degree=n)
        if i % 5 == 4:
            f = f * F.field.random_element()
        if f.degree() == n:
            out.append(f)
    return out


def section(F, first_degrees, exhaustive_degrees, sampled, cyclotomic_indices, extra=()):
    print(f"field {F.name}")
    for n in first_degrees:
        print(f"first {n} | {F.text(first_irreducible(F, n))}")
    polynomials = [f for n in exhaustive_degrees for f in monic_polynomials(F, n)]
    polynomials += [f for n, how_many in sampled for f in sample(F, n, how_many)]
    polynomials += [F.ring(f) for f in extra]
    for f in polynomials:
        print(f"primitive {int(is_primitive(f))} | {F.text(f)}")
    for n in cyclotomic_indices:
        cyclotomic_record(F, n)


def main():
    print(f"# Generated by tools/reference/2350-irreducible.sage with SageMath {version}.")
    print("# Do not edit: regenerate.")

    for q in (2, 3, 4, 5, 7, 8, 9, 13, 16, 256, 13**4, GOLDILOCKS, BN254_FR):
        for n in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 30, 64, 100):
            count = ZZ(pari.ffnbirred(q, n))
            if q**n <= 20000:
                ring = PolynomialRing(GF(q, "a"), "x")
                brute = sum(1 for f in ring.polynomials(of_degree=n) if f.is_monic() and f.is_irreducible())
                assert brute == count, (q, n)
            print(f"count {q} {n} {count}")

    for q in (2, 13, 256, 13**4, GOLDILOCKS, BN254_FR):
        for n in (1, 2, 1000003, 2**20, 3 * 5 * 7 * 11 * 13 * 17, 13**3 * 2**5 * 101, 4294967295, 4294967291):
            pattern_record(q, n)

    indices = [1, 2, 3, 4, 5, 6, 7, 8, 9, 12, 13, 15, 16, 21, 26, 30, 39, 45, 52, 91, 105]

    zp2 = prime_field("zp2", 2)
    section(zp2, range(1, 25), range(1, 8), [(11, 12), (16, 12)], indices + [127, 255])

    zp13 = prime_field("zp13", 13)
    section(zp13, range(1, 13), [1, 2], [(3, 30), (4, 20), (6, 12)], indices + [169])

    goldilocks = prime_field("goldilocks", GOLDILOCKS)
    x = goldilocks.ring.gen()
    section(
        goldilocks,
        range(1, 11),
        [],
        [(1, 16), (2, 16), (4, 8)],
        indices,
        extra=[x - 7, x - 49, x, x + 1, x - 1, 3 * x - 21],
    )

    # Degree one only: the cofactors of r^2 - 1 are out of reach of a laptop ECM budget.
    bn254 = prime_field("bn254fr", BN254_FR)
    x = bn254.ring.gen()
    section(
        bn254,
        range(1, 8),
        [],
        [(1, 12)],
        indices,
        extra=[x - 5, x - 25, x - 7, x, x - 1, x + 1],
    )

    gf256 = binary_field("gf256", 0x11B)
    section(gf256, range(1, 7), [1], [(2, 40), (3, 20), (5, 8)], indices + [51, 85])

    gf13pow4 = coefficient_extension("gf13pow4", 13, [1, 0, 0, 1, 1])
    section(gf13pow4, range(1, 6), [], [(1, 40), (2, 24), (3, 8)], indices + [169])


main()
