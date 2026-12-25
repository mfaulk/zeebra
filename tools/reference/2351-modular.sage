"""Reference values for `src/poly/univariate/modular.rs` (#2351), computed by SageMath.

Run with Sage, with Sage's `bin` first on PATH:

    PATH=<sage prefix>/bin:$PATH <sage prefix>/bin/sage tools/reference/2351-modular.sage \
        > tests/fixtures/poly/2351-modular.txt

The output is deterministic (fixed seed). Its format, one record per line:

    # comment
    field <name>
    inverse <a> | <m> | <inverse of a modulo m, or none>
    crt <residue> | <modulus> | ... | <solution, or none>
    discriminant <f> | <discriminant> | <1 if f is squarefree, else 0>
    reconstruct <k> | <g> | <m> | <n> | <d>
    reconstruct <k> | <g> | <m> | none

A polynomial is its coefficients, constant term first, separated by `;`, each in the text
Zeebra's `Display` writes for the element. The records after a `field` line are over that field.

- `inverse` is Sage's `a.inverse_mod(m)`, reduced modulo `m`; `none` where Sage raises.
- `crt` is Sage's `CRT_list`, reduced modulo the least common multiple of the moduli, which need
  not be coprime; `none` where Sage reports that there is no solution. Each congruence is
  asserted here.
- `discriminant` is Sage's `f.discriminant()` and `f.is_squarefree()`. The discriminant is also
  asserted against the determinant of the Sylvester matrix of `f` and `f'` taken at the formal
  degrees `n` and `n - 1`, which is the definition where the characteristic divides `n`.
- `reconstruct` is the pair `(n, d)` with `n = d * g` modulo `m`, `deg n <= k`,
  `deg d <= deg m - 1 - k`, `d` monic and `gcd(n, d) = 1`, from the Euclidean sequence of
  `(m, g)` halted at the first remainder of degree at most `k`; `none` when that row's remainder
  and cofactor share a factor, which is when no such pair exists. Where both degree bounds are
  at least 1 the pair is asserted against Sage's `g.rational_reconstruction(m, k, deg m - 1 - k)`
  (Sage reads a bound of 0 as "use the default", and returns the row without the coprimality
  test). Over GF(2) existence is also asserted by enumerating every candidate pair.

CI has no Sage: the committed `.txt` is what the Rust tests read.
"""

from sage.version import version

set_random_seed(2351)

GOLDILOCKS = 18446744069414584321
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617


class Field:
    """A field and the text Zeebra writes for its elements."""

    def __init__(self, name, field, show):
        self.name = name
        self.field = field
        self.show = show
        self.ring = PolynomialRing(field, "x")

    def text(self, f):
        if f == 0:
            return self.show(self.field.zero())
        return ";".join(self.show(c) for c in f.list())


def prime_field(name, p):
    return Field(name, GF(p), lambda c: str(ZZ(c)))


def binary_field(name, modulus_bits):
    n = ZZ(modulus_bits).nbits() - 1
    k = GF(2**n, name="a", modulus=PolynomialRing(GF(2), "x")(ZZ(modulus_bits).digits(2)))
    return Field(name, k, lambda c: str(sum(ZZ(bit) << i for i, bit in enumerate(c.polynomial().list()))))


def coefficient_extension(name, p, modulus):
    n = len(modulus) - 1
    k = GF(p**n, name="a", modulus=PolynomialRing(GF(p), "x")(modulus))

    def show(c):
        coefficients = c.polynomial().list()
        coefficients += [0] * (n - len(coefficients))
        return "[" + ", ".join(str(ZZ(v)) for v in coefficients) + "]"

    return Field(name, k, show)


def random_of_degree(F, degree):
    while True:
        f = F.ring.random_element(degree=degree)
        if f.degree() == degree:
            return f


def inverse_record(F, a, m):
    try:
        inverse = a.inverse_mod(m) % m
        assert (a * inverse - 1) % m == 0
        assert a.gcd(m) == 1
        print(f"inverse {F.text(a)} | {F.text(m)} | {F.text(inverse)}")
    except (ArithmeticError, ValueError, ZeroDivisionError):
        assert a.gcd(m) != 1
        print(f"inverse {F.text(a)} | {F.text(m)} | none")


def crt_record(F, residues, moduli):
    system = " | ".join(f"{F.text(r)} | {F.text(m)}" for r, m in zip(residues, moduli))
    try:
        solution = CRT_list(residues, moduli) % lcm(moduli)
    except ValueError:
        print(f"crt {system} | none")
        return
    for r, m in zip(residues, moduli):
        assert (solution - r) % m == 0
    print(f"crt {system} | {F.text(solution)}")


def formal_discriminant(f):
    """From the Sylvester determinant of `f` and `f'` at the formal degrees `n` and `n - 1`."""
    n = f.degree()
    if n < 1:
        return f.base_ring().zero()
    if n == 1:
        return f.base_ring().one()
    f_row = f.list()[::-1]
    d_row = [f.derivative()[i] for i in range(n - 1, -1, -1)]
    size = 2 * n - 1
    rows = [[0] * i + f_row + [0] * (size - n - 1 - i) for i in range(n - 1)]
    rows += [[0] * i + d_row + [0] * (size - n - i) for i in range(n)]
    determinant = matrix(f.base_ring(), rows).determinant()
    return (-1) ** (n * (n - 1) // 2) * determinant / f.leading_coefficient()


def discriminant_record(F, f):
    discriminant = f.discriminant()
    assert discriminant == formal_discriminant(f), f
    squarefree = f.is_squarefree()
    assert squarefree == (discriminant != 0) or f.degree() < 1, f
    print(f"discriminant {F.text(f)} | {F.show(discriminant)} | {int(squarefree)}")


def halted_row(g, m, k):
    """The first row `(r, t)` of the extended Euclidean sequence of `(m, g)` with `deg r <= k`."""
    ring = m.parent()
    r0, t0, r1, t1 = m, ring.zero(), g % m, ring.one()
    while r1 != 0 and r1.degree() > k:
        q, r = r0.quo_rem(r1)
        r0, t0, r1, t1 = r1, t1, r, t0 - q * t1
    return r1, t1


def exists_by_enumeration(g, m, k):
    ring = m.parent()
    bound = m.degree() - 1 - k
    for d in ring.polynomials(max_degree=bound):
        if d == 0 or not d.is_monic() or d.gcd(m) != 1:
            continue
        n = (d * g) % m
        if (n == 0 or n.degree() <= k) and n.gcd(d) == 1:
            return True
    return False


def reconstruct_record(F, g, m, k):
    bound = m.degree() - 1 - k
    r, t = halted_row(g, m, k)
    n, d = r / t.leading_coefficient(), t.monic()
    assert (n - d * g) % m == 0 and d.degree() <= bound and (n == 0 or n.degree() <= k)
    if k >= 1 and bound >= 1:
        assert g.rational_reconstruction(m, k, bound) == (n, d)
    exists = n.gcd(d) == 1
    if exists:
        assert d.gcd(m) == 1
    if F.field.order() == 2 and m.degree() <= 9:
        assert exists == exists_by_enumeration(g, m, k), (g, m, k)
    head = f"reconstruct {k} | {F.text(g)} | {F.text(m)}"
    print(f"{head} | {F.text(n)} | {F.text(d)}" if exists else f"{head} | none")


def section(F, rounds):
    print(f"field {F.name}")
    ring, x = F.ring, F.ring.gen()
    p = F.field.characteristic()

    for i in range(4 * rounds):
        m = random_of_degree(F, randint(1, 9))
        a = random_of_degree(F, randint(0, 12))
        if i % 4 == 3:
            shared = random_of_degree(F, randint(1, 2))
            a, m = a * shared, m * shared
        inverse_record(F, a, m)

    for i in range(3 * rounds):
        moduli = [random_of_degree(F, randint(1, 4)) for _ in range(randint(1, 6))]
        if i % 3 == 0:
            # Powers of one polynomial, so the moduli share factors.
            shared = random_of_degree(F, randint(1, 2))
            moduli = [m * shared ** randint(0, 2) for m in moduli]
        if i % 2 == 0:
            # Residues of one polynomial: solvable whether or not the moduli are coprime.
            h = random_of_degree(F, randint(0, 20))
            residues = [h % m for m in moduli]
        else:
            residues = [random_of_degree(F, randint(0, 5)) for _ in moduli]
        crt_record(F, residues, moduli)

    polynomials = [random_of_degree(F, n) for n in range(1, 13) for _ in range(max(1, rounds // 4))]
    polynomials += [random_of_degree(F, a) ** 2 * random_of_degree(F, b) for a in (1, 2) for b in (0, 1, 3)]
    if p < 100:
        # Degrees the characteristic divides, where the derivative loses its leading term, and
        # polynomials in x^p, whose derivative vanishes.
        for n in (p, 2 * p):
            polynomials += [random_of_degree(F, n) for _ in range(4)]
            polynomials += [x**n + random_of_degree(F, 1), F.field.random_element() * x**n + x + 1]
        polynomials += [random_of_degree(F, 2)(x**p), x**p + 1, random_of_degree(F, 3)(x**p) * (x + 1)]
    for f in polynomials:
        if f.degree() >= 1:
            discriminant_record(F, f)

    for i in range(rounds):
        degree = randint(2, 9)
        m = x**degree if i % 3 == 0 else random_of_degree(F, degree)
        if i % 4 == 3:
            # g and m share a factor, so the small numerator degrees have no reconstruction.
            shared = random_of_degree(F, randint(1, degree - 1))
            m = shared * random_of_degree(F, degree - shared.degree())
            g = (shared * ring.random_element(degree=degree)) % m
        elif i % 2 == 0:
            g = ring.random_element(degree=degree - 1)
        else:
            # A rational function n/d with a denominator prime to m.
            split = randint(0, degree - 1)
            d = random_of_degree(F, degree - 1 - split)
            while d.gcd(m) != 1:
                d = random_of_degree(F, degree - 1 - split)
            g = (random_of_degree(F, split) * d.inverse_mod(m)) % m
        for k in range(degree):
            reconstruct_record(F, g, m, k)


def main():
    print(f"# Generated by tools/reference/2351-modular.sage with SageMath {version}.")
    print("# Do not edit: regenerate.")
    section(prime_field("zp2", 2), 24)
    section(prime_field("zp13", 13), 16)
    section(prime_field("goldilocks", GOLDILOCKS), 12)
    section(prime_field("bn254fr", BN254_FR), 12)
    section(binary_field("gf256", 0x11B), 12)
    section(coefficient_extension("gf13pow4", 13, [1, 0, 0, 1, 1]), 12)


main()
