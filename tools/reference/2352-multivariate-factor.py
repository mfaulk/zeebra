#!/usr/bin/env python3
"""Reference vectors for `MultivariatePolynomial::factorize` (#2352).

Run with a SageMath installation, from the repository root:

    sage tools/reference/2352-multivariate-factor.py > tests/fixtures/poly/2352-multivariate-factor.txt

The output is deterministic for a given Sage version: the seed is fixed below. CI has no Sage, so
the output is committed and the unit tests of `src/poly/multivariate/factorize.rs` read it.

Sage factors a multivariate polynomial over a finite field through libSingular, so these vectors
are Singular's `factorize` as Sage calls it. `tools/reference/2352-multivariate-factor.sing` runs
standalone Singular on the fixed cases the unit tests carry as literals.

Neither tool factors over a prime field of characteristic above 2^29: Sage raises
`NotImplementedError` and Singular's `ZZ/p` stops below 2^31. Over Goldilocks and BN254 Fr the
cases are therefore of the kind `certified`: a product of factors that are each monic in `x0` and
have an irreducible univariate image at a point, which Sage checks with its univariate
`is_irreducible`. Such a factor is irreducible, so the product is its own unique factorization
and the `unit` and `factor` records are the construction, not the output of `factor()`.

Format, one record per line, tokens separated by single spaces:

    field <name>                  every case that follows is over this field
    case <index> <variables> <kind>
    f <term> ...                  the polynomial that was factored
    unit <coefficient>            f.factor().unit()
    factor <multiplicity> <term> ...   one line per irreducible factor
    end

A term is `<coefficient>:<e0>:<e1>...`, one exponent per variable. A prime-field coefficient is
its residue in decimal. A GF(13^4) coefficient is `[c0,c1,c2,c3]`, the coefficients of the element
over the modulus x^4 + x^3 + 1, low order first. A GF(2^8) coefficient is the integer whose bit i
is the coefficient of x^i over the modulus x^8 + x^4 + x^3 + x + 1.

The kinds are `product` (two to five random factors), `repeated` (the same with multiplicities up
to three), `pth-power` (a factor raised to the characteristic, times a cofactor) and `inseparable`
(a factor in `x0^p`, times a cofactor); the last two only in small characteristic.
"""

from sage.all import GF, ZZ, PolynomialRing, prod, set_random_seed
from sage.version import version

SEED = 2352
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
    # (name, field, token writer, cases per kind and arity)
    return [
        ("gf2", GF(2), prime_token, 10),
        ("zp3", GF(3), prime_token, 10),
        ("zp7", GF(7), prime_token, 8),
        ("zp32003", GF(32003), prime_token, 6),
        ("goldilocks", GF(GOLDILOCKS), prime_token, 5),
        ("bn254_fr", GF(BN254_FR), prime_token, 4),
        ("gf13pow4", GF(13**4, "a", modulus=x13**4 + x13**3 + 1), gf13pow4_token, 4),
        ("gf256", GF(2**8, "a", modulus=x2**8 + x2**4 + x2**3 + x2 + 1), gf256_token, 5),
    ]


def emit_terms(label, f, token):
    terms = [":".join([token(c)] + [str(e) for e in m.exponents()[0]]) for c, m in f]
    print(" ".join(label + terms))


def emit_case(index, kind, f, token, known=None):
    ring = f.parent()
    if known is None:
        factorization = f.factor()
        unit, factors = factorization.unit(), list(factorization)
    else:
        unit, factors = known
    assert unit * prod(g**m for g, m in factors) == f
    print(f"case {index} {ring.ngens()} {kind}")
    emit_terms(["f"], f, token)
    print(f"unit {token(ring.base_ring()(unit))}")
    for g, m in factors:
        emit_terms(["factor", str(m)], g, token)
    print("end")


def draw_certified(ring, degree):
    """A polynomial monic in x0 with an irreducible univariate image, hence irreducible."""
    field = ring.base_ring()
    x0 = ring.gen(0)
    while True:
        d = int(ZZ.random_element(1, degree + 1))
        tail = ring.random_element(degree=d, terms=int(ZZ.random_element(2, 5)))
        g = x0**d + sum(c * m for c, m in tail if m.degree(x0) < d)
        if all(g.degree(v) == 0 for v in ring.gens()[1:]):
            continue
        for _ in range(20):
            point = {v: field.random_element() for v in ring.gens()[1:]}
            if g.subs(point).univariate_polynomial().is_irreducible():
                return g


def certified_case(ring, degree, largest_multiplicity, most_factors):
    field = ring.base_ring()
    factors = {}
    for _ in range(int(ZZ.random_element(2, most_factors + 1))):
        g = draw_certified(ring, degree)
        factors[g] = factors.get(g, 0) + int(ZZ.random_element(1, largest_multiplicity + 1))
    unit = field.random_element()
    while unit == 0:
        unit = field.random_element()
    factors = sorted(factors.items(), key=lambda item: str(item[0]))
    return unit * prod(g**m for g, m in factors), (unit, factors)


def draw_factor(ring, degree):
    while True:
        terms = int(ZZ.random_element(2, 5))
        g = ring.random_element(degree=int(ZZ.random_element(1, degree + 1)), terms=terms)
        if g.degree() > 0:
            return g


def main():
    set_random_seed(SEED)
    print(f"# Generated by tools/reference/2352-multivariate-factor.py, seed {SEED}, with SageMath {version}.")
    print("# Do not edit; the format is described at the top of that script.")
    for name, field, token, count in fields():
        print(f"field {name}")
        p = int(field.characteristic())
        index = 0
        for variables in (2, 3):
            ring = PolynomialRing(field, variables, "x")
            degree = 3 if variables == 2 else 2
            if p > 2**29:
                # Repeated factors in three variables are kept small: the squarefree
                # decomposition of a large one takes minutes in a debug build.
                shapes = [(1, 5), (3, 5)] if variables == 2 else [(1, 5), (2, 3)]
                for largest, most in shapes:
                    for _ in range(count):
                        f, known = certified_case(ring, degree, largest, most)
                        emit_case(index, "certified", f, token, known)
                        index += 1
                continue
            cases = []
            for _ in range(count):
                factors = [draw_factor(ring, degree) for _ in range(int(ZZ.random_element(2, 6)))]
                cases.append(("product", field.random_element() * prod(factors)))
            for _ in range(count):
                factors = [
                    draw_factor(ring, degree) ** int(ZZ.random_element(1, 4))
                    for _ in range(int(ZZ.random_element(2, 4)))
                ]
                cases.append(("repeated", prod(factors)))
            if p <= 13:
                for _ in range(max(2, count // 2)):
                    root = draw_factor(ring, 1 if p > 3 else 2)
                    cases.append(("pth-power", root**p * draw_factor(ring, degree)))
                for _ in range(max(2, count // 2)):
                    x0 = ring.gen(0)
                    inner = draw_factor(ring, 2)
                    inseparable = inner.subs({x0: x0**p}) + ring.gen(1)
                    cases.append(("inseparable", inseparable * draw_factor(ring, degree)))
            for kind, f in cases:
                if f == 0:
                    continue
                emit_case(index, kind, f, token)
                index += 1


if __name__ == "__main__":
    main()
