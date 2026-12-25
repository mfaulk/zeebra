"""Compute the Conway polynomial table of `src/poly/univariate/irreducible.rs` (#2350) from the
definition, and check every entry against SageMath's database.

Run with Sage, with Sage's `bin` first on PATH:

    PATH=<sage prefix>/bin:$PATH <sage prefix>/bin/sage tools/reference/2350-conway.sage

It prints the rows of `CONWAY_TABLE`: one line per prime `p`, holding for each degree `n` the
integer `C(p)`, the Conway polynomial `C_{p,n}` evaluated at `p` with its coefficients read as
integers in `[0, p)`. The base-`p` digits of that integer are the coefficients, constant term
first.

Provenance. The table is NOT copied from a database. A Conway polynomial is determined by its
definition (R. Parker; see W. Nickel, "Endliche Körper in dem gruppentheoretischen Programmsystem
GAP", 1988, and Heath and Loehr, "New algorithms for generating Conway polynomials over finite
fields", J. Symbolic Comput. 38 (2004)), and this script computes each entry from that definition:

  `C_{p,n}` is the least polynomial, in the order below, among the monic primitive polynomials
  `f` of degree `n` over GF(p) that are compatible with `C_{p,m}` for every proper divisor `m` of
  `n`: with `b` a root of `f`, the element `b^((p^n - 1)/(p^m - 1))` is a root of `C_{p,m}`.

  The order: write `f = x^n - a_{n-1} x^(n-1) + a_{n-2} x^(n-2) - ... + (-1)^n a_0` with every
  `a_i` an integer in `[0, p)`, and compare the words `a_{n-1} a_{n-2} ... a_0` lexicographically.

Sage's own database (the `conway_polynomials` package, Frank Lübeck's table,
https://www.math.rwth-aachen.de/~Frank.Luebeck/data/ConwayPol/index.html) is used only as an
oracle afterwards: the script fails unless every computed entry equals the database's. Nothing
from the database reaches the output.

How each entry is found. For a prime degree the only compatibility condition fixes the constant
term, and the candidates are enumerated in the order above until one is primitive. For a composite
degree the candidates are the powers `g^k` of a generator `g` of GF(p^n)* whose exponents satisfy
the compatibility congruences, and the least minimal polynomial among them is taken. That second
search has `(p^n - 1) / lcm(p^m - 1)` candidates, which is what bounds the table: an entry is
included when that count is at most `CANDIDATE_LIMIT`.
"""

import itertools
import sys

from sage.version import version

CANDIDATE_LIMIT = 150000
PRIMES = list(primes(98))
MAX_DEGREE = 12


def conway_key(f, p):
    """The word `a_{n-1} ... a_0` the definition orders by."""
    n = f.degree()
    return tuple(ZZ((-1) ** (n - i) * f[i]) % p for i in range(n - 1, -1, -1))


def from_word(ring, word):
    """The monic polynomial whose word is `word`."""
    n = len(word)
    x = ring.gen()
    return x**n + sum((-1) ** (n - i) * word[n - 1 - i] * x**i for i in range(n))


def maximal_divisors(n):
    return [n // r for r in prime_divisors(n)]


def candidate_count(p, n):
    modulus = lcm([p**m - 1 for m in maximal_divisors(n)])
    return (p**n - 1) // modulus


def least_primitive_root(p):
    k = GF(p)
    for a in range(1, p):
        if k(a).multiplicative_order() == p - 1:
            return a


def conway_prime_degree(p, n, table):
    """Enumerate in order; compatibility with `C_{p,1} = x - w` fixes `a_0 = w`."""
    ring = GF(p)["x"]
    w = ZZ(-table[(p, 1)][0]) % p
    for head in itertools.product(range(p), repeat=n - 1):
        f = from_word(ring, head + (w,))
        if f.is_irreducible() and f.is_primitive():
            return f


def conway_composite_degree(p, n, table):
    ring = GF(p)["x"]
    # Any modulus will do; this one does not consult the Conway database.
    field = GF(p**n, "b", modulus=ring.irreducible_element(n, algorithm="first_lexicographic"))
    order = p**n - 1
    g = field.multiplicative_generator()

    # For each maximal divisor m: the exponents j with (g^(order/(p^m-1)))^j a root of C_{p,m}.
    conditions = []
    for m in maximal_divisors(n):
        sub_order = p**m - 1
        gamma = g ** (order // sub_order)
        root = table[(p, m)].change_ring(field).roots(multiplicities=False)[0]
        j = root.log(gamma)
        conditions.append((sub_order, sorted({(j * p**i) % sub_order for i in range(m)})))

    moduli = [sub_order for sub_order, _ in conditions]
    step = lcm(moduli)
    best = None
    for residues in itertools.product(*[choices for _, choices in conditions]):
        try:
            start = crt(list(residues), moduli)
        except ValueError:
            continue
        for k in range(start % step, order, step):
            if gcd(k, order) != 1:
                continue
            f = (g**k).minpoly()
            key = conway_key(f, p)
            if best is None or key < best[0]:
                best = (key, f)
    return ring(best[1])


def is_compatible(p, n, f, table):
    """The definition's conditions, checked directly on the result."""
    if not (f.is_monic() and f.degree() == n and f.is_irreducible() and f.is_primitive()):
        return False
    quotient = f.parent().quotient(f)
    b = quotient.gen()
    for m in divisors(n):
        if m < n and table[(p, m)](b ** ((p**n - 1) // (p**m - 1))) != 0:
            return False
    return True


def main():
    database = __import__("conway_polynomials").database()
    table = {}
    rows = []
    for p in PRIMES:
        ring = GF(p)["x"]
        table[(p, 1)] = ring.gen() - least_primitive_root(p)
        degrees = [1]
        for n in range(2, MAX_DEGREE + 1):
            if any((p, m) not in table for m in divisors(n) if m < n):
                break
            if is_prime(n):
                f = conway_prime_degree(p, n, table)
            elif candidate_count(p, n) <= CANDIDATE_LIMIT:
                f = conway_composite_degree(p, n, table)
            else:
                break
            table[(p, n)] = f
            degrees.append(n)
        for n in degrees:
            f = table[(p, n)]
            assert is_compatible(p, n, f, table), (p, n)
            assert tuple(ZZ(c) for c in f.list()) == tuple(database[p][n]), (p, n, f)
        values = ", ".join(str(sum(ZZ(c) * p**i for i, c in enumerate(table[(p, n)].list()))) for n in degrees)
        rows.append(f"    ({p}, &[{values}]),")
        print(f"p = {p}: degrees 1..={degrees[-1]} agree with the database", file=sys.stderr)

    entries = sum(1 for _ in table)
    print(f"    // {entries} entries, computed by tools/reference/2350-conway.sage with SageMath {version}")
    print(f"    // and checked there against every matching entry of Sage's Conway database.")
    for row in rows:
        print(row)


main()
