#!/usr/bin/env python3
"""Reference vectors for factoring over small fields and `is_absolutely_irreducible` (#2370).

Run with the Python of a SageMath installation (`sage -python` where the `sage` command takes
it), from the repository root:

    python tools/reference/2370-small-fields.py > tests/fixtures/poly/2370-small-fields.txt

The output is deterministic for a given Sage version: the seed is fixed below. CI has no Sage, so
the output is committed and `tests/multivariate_factorize_small_fields.rs` reads it.

Sage factors a multivariate polynomial over a finite field through libSingular, so the
factorizations are Singular's `factorize` as Sage calls it.

Whether a polynomial is absolutely irreducible is decided here, over a field of characteristic
below 2^29, by factoring it over one extension: it is irreducible over `GF(q)` and stays
irreducible over `GF(q^d)`, with `d` its total degree where `q^d` is below 2^64 and otherwise the
greatest common divisor of its total degree and its degree in each variable. The number of
absolutely irreducible factors of a polynomial irreducible over `GF(q)` divides each of those
degrees, so either `d` detects it.

Neither tool factors over a prime field of characteristic above 2^29. Over Goldilocks and BN254
Fr the answer is therefore known by construction:

    norm2, norm3    the norm of a polynomial over `GF(q)[t]/(t^k - c)` with `c` not a `k`-th power,
                    which is a product of `k` conjugates over `GF(q^k)`: not absolutely irreducible
    superelliptic   `v^n - g` with `n` in {2, 3}, `v` the last variable and `g` in the others with
                    a squarefree univariate image of positive degree, so `g` is no `n`-th power
                    and `v^n - g` is irreducible over the algebraic closure

Format, one record per line, tokens separated by single spaces:

    field <name>                  every case that follows is over this field
    case <index> <variables> <kind>
    f <term> ...                  the polynomial
    unit <coefficient>            f.factor().unit(), where Sage factored it
    factor <multiplicity> <term> ...   one line per irreducible factor, where Sage factored it
    absolute <0|1>                whether f is absolutely irreducible, where that was decided
    end

A term is `<coefficient>:<e0>:<e1>...`, one exponent per variable. A prime-field coefficient is
its residue in decimal. A GF(4) or GF(2^8) coefficient is the integer whose bit i is the
coefficient of x^i, over the modulus x^2 + x + 1 or x^8 + x^4 + x^3 + x + 1. A GF(9) or GF(13^4)
coefficient is `[c0,c1,...]`, the coefficients of the element low order first, over the modulus
x^2 + 1 or x^4 + x^3 + 1.

The kinds of the factorization cases are `many` (three to six random factors), `repeated` (two or
three factors with multiplicities up to three), `conjugates` (the norm of a polynomial over an
extension of degree two or three, times one or two random factors) and, over a field of order
`q` at most 5, `blocked`: one or two random factors times `(v + x0)*(v + x0^q)` for every other
variable `v` and `x0 + x1^q`, which leaves no main variable a point of `GF(q)` where the image is
squarefree. The kinds of the absolute
irreducibility cases over a small characteristic are `shared` (a random polynomial whose degrees
have a common factor), `coprime` (one whose degrees have none), `norm` and `product`.
"""

from sage.all import GF, ZZ, PolynomialRing, gcd, prod, set_random_seed
from sage.version import version

SEED = 2370
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2**64 - 2**32 + 1


def prime_token(element):
    return str(int(element))


def bits_token(element):
    return str(sum(int(c) << i for i, c in enumerate(element.polynomial().list())))


def list_token(length):
    def token(element):
        coefficients = [int(c) for c in element.polynomial().list()]
        coefficients += [0] * (length - len(coefficients))
        return "[" + ",".join(str(c) for c in coefficients) + "]"

    return token


def small_fields():
    x2 = PolynomialRing(GF(2), "x").gen()
    x3 = PolynomialRing(GF(3), "x").gen()
    x13 = PolynomialRing(GF(13), "x").gen()
    # (name, field, token writer, factorization cases per kind and arity, absolute cases per kind
    # and arity)
    return [
        ("gf2", GF(2), prime_token, 14, 5),
        ("zp3", GF(3), prime_token, 8, 4),
        ("gf4", GF(4, "a", modulus=x2**2 + x2 + 1), bits_token, 6, 3),
        ("zp5", GF(5), prime_token, 5, 0),
        ("zp7", GF(7), prime_token, 0, 4),
        ("gf9", GF(9, "a", modulus=x3**2 + 1), list_token(2), 4, 3),
        ("zp32003", GF(32003), prime_token, 0, 3),
        ("gf256", GF(2**8, "a", modulus=x2**8 + x2**4 + x2**3 + x2 + 1), bits_token, 0, 3),
        ("gf13pow4", GF(13**4, "a", modulus=x13**4 + x13**3 + 1), list_token(4), 0, 2),
    ]


def large_fields():
    return [("goldilocks", GF(GOLDILOCKS), 4), ("bn254_fr", GF(BN254_FR), 3)]


def emit_terms(label, f, token):
    terms = [":".join([token(c)] + [str(e) for e in m.exponents()[0]]) for c, m in f]
    print(" ".join(label + terms))


def emit_case(index, kind, f, token, factored=True, absolute=None):
    ring = f.parent()
    print(f"case {index} {ring.ngens()} {kind}")
    emit_terms(["f"], f, token)
    if factored:
        factorization = f.factor()
        assert factorization.unit() * prod(g**m for g, m in factorization) == f
        print(f"unit {token(ring.base_ring()(factorization.unit()))}")
        for g, m in factorization:
            emit_terms(["factor", str(m)], g, token)
    if absolute is not None:
        print(f"absolute {int(absolute)}")
    print("end")


def draw_factor(ring, degree, terms=None):
    while True:
        count = int(ZZ.random_element(2, 5)) if terms is None else terms
        g = ring.random_element(degree=int(ZZ.random_element(1, degree + 1)), terms=count)
        if g.degree() > 0:
            return g


def common_degree(f):
    return gcd([f.degree()] + [f.degree(v) for v in f.parent().gens()])


def draw_norm(ring, k, degree):
    """The norm of a random polynomial over the extension of degree `k`, by a resultant."""
    field = ring.base_ring()
    modulus = PolynomialRing(field, "t").irreducible_element(k)
    names = [str(v) for v in ring.gens()] + ["t"]
    wide = PolynomialRing(field, names)
    t = wide.gens()[-1]
    while True:
        h = sum(wide(draw_factor(ring, degree)) * t**i for i in range(k))
        norm = ring(h.resultant(wide(modulus(t)), t))
        if norm.degree() > 0:
            return norm


def is_absolutely_irreducible(f):
    """By factoring over the base field and over one extension; see the module documentation."""
    factorization = f.factor()
    if f.degree() < 1 or len(factorization) != 1 or factorization[0][1] != 1:
        return False
    field = f.parent().base_ring()
    d = f.degree()
    if field.order() ** d >= 2**64:
        d = common_degree(f)
    if d == 1:
        return True
    extension = GF(field.order() ** d, "b")
    if field.degree() == 1:
        lifted = f.change_ring(extension)
    else:
        root = field.modulus().roots(ring=extension, multiplicities=False)[0]
        embedding = field.hom([root], extension)
        lifted = f.map_coefficients(embedding, new_base_ring=extension)
    return sum(m for _, m in lifted.factor()) == 1


def small_field_cases(name, field, token, factor_count, absolute_count):
    print(f"field {name}")
    index = 0
    for variables in (2, 3):
        ring = PolynomialRing(field, variables, "x")
        degree = 3 if variables == 2 else 2
        cases = []
        for _ in range(factor_count):
            factors = [draw_factor(ring, degree) for _ in range(int(ZZ.random_element(3, 7)))]
            cases.append(("many", prod(factors), None))
        for _ in range(factor_count):
            factors = [
                draw_factor(ring, degree) ** int(ZZ.random_element(1, 4))
                for _ in range(int(ZZ.random_element(2, 4)))
            ]
            cases.append(("repeated", prod(factors), None))
        for _ in range(factor_count):
            k = int(ZZ.random_element(2, 4))
            factors = [draw_factor(ring, 2) for _ in range(int(ZZ.random_element(1, 3)))]
            norm = draw_norm(ring, k, 1 if variables == 3 or k == 3 else 2)
            cases.append(("conjugates", norm * prod(factors), None))
        if field.order() <= 5:
            q = int(field.order())
            first = ring.gens()[0]
            blockers = prod((v + first) * (v + first**q) for v in ring.gens()[1:])
            blockers *= first + ring.gens()[1] ** q
            for _ in range(factor_count // 2 + 1):
                factors = [draw_factor(ring, 2) for _ in range(int(ZZ.random_element(1, 3)))]
                cases.append(("blocked", blockers * prod(factors), None))

        for _ in range(absolute_count):
            while True:
                f = draw_factor(ring, 4, terms=int(ZZ.random_element(3, 7)))
                if common_degree(f) > 1:
                    break
            cases.append(("shared", f, True))
        for _ in range(absolute_count):
            while True:
                f = draw_factor(ring, 4, terms=int(ZZ.random_element(3, 7)))
                if common_degree(f) == 1:
                    break
            cases.append(("coprime", f, True))
        for _ in range(absolute_count):
            k = int(ZZ.random_element(2, 4))
            cases.append(("norm", draw_norm(ring, k, 1 if k == 3 else 2), True))
        for _ in range(absolute_count):
            cases.append(("product", draw_factor(ring, 2) * draw_factor(ring, 2), True))

        for kind, f, decide in cases:
            if f == 0:
                continue
            absolute = is_absolutely_irreducible(f) if decide else None
            emit_case(index, kind, f, token, absolute=absolute)
            index += 1


def non_power(field, k):
    """An element that is no `k`-th power, for `k` dividing the order of the unit group."""
    assert (field.order() - 1) % k == 0
    while True:
        c = field.random_element()
        if c != 0 and c ** ((field.order() - 1) // k) != 1:
            return c


def large_field_cases(name, field, count):
    print(f"field {name}")
    index = 0
    for variables in (2, 3):
        ring = PolynomialRing(field, variables, "x")
        degree = 2 if variables == 2 else 1
        cases = []
        for _ in range(count):
            c = non_power(field, 2)
            a, b = draw_factor(ring, degree, terms=3), draw_factor(ring, degree, terms=3)
            cases.append(("norm2", a**2 - c * b**2, False))
        for _ in range(count):
            c = non_power(field, 3)
            a, b, e = (draw_factor(ring, 1, terms=2) for _ in range(3))
            norm = a**3 + c * b**3 + c**2 * e**3 - 3 * c * a * b * e
            cases.append(("norm3", norm, False))
        for _ in range(count):
            n = int(ZZ.random_element(2, 4))
            others = ring.gens()[:-1]
            while True:
                g = sum(field.random_element() * v**n for v in others) + ring.gens()[0]
                g += field.random_element()
                point = {v: field.random_element() for v in others[1:]}
                image = g.subs(point).univariate_polynomial()
                if image.degree() == n and image.is_squarefree():
                    break
            cases.append(("superelliptic", ring.gens()[-1] ** n - g, True))
        for kind, f, absolute in cases:
            if f.degree() < 1:
                continue
            emit_case(index, kind, f, prime_token, factored=False, absolute=absolute)
            index += 1


def main():
    set_random_seed(SEED)
    print(f"# Generated by tools/reference/2370-small-fields.py, seed {SEED}, with SageMath {version}.")
    print("# Do not edit; the format is described at the top of that script.")
    for name, field, token, factor_count, absolute_count in small_fields():
        small_field_cases(name, field, token, factor_count, absolute_count)
    for name, field, count in large_fields():
        large_field_cases(name, field, count)


if __name__ == "__main__":
    main()
