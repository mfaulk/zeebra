# Syzygy modules and cofactors over finite fields, from Singular through Sage (#2357).
#
# Run:
#   sage tools/reference/2357-syzygy.sage > tests/fixtures/grobner/2357-syzygy.txt
#
# Each case is a list of generators, the generators of their syzygy module as Singular's `syz`
# returns them (`I.syzygy_module()`), a member of the ideal with the cofactors Singular's `lift`
# gives it (`f.lift(I)`), and a polynomial outside the ideal where there is one. The test in
# `tests/syzygy.rs` replays the file: the two syzygy modules must reduce each other to zero, and
# Zeebra's cofactors must differ from Singular's by a syzygy.
#
# Singular does not treat a prime above 2^31 as a field, so over the 64-bit prime and BN254's
# scalar field Sage hands it the ring of integers modulo the prime. Every vector is checked here
# against the definition, whichever arithmetic produced it.
#
# Elements of an extension field are written as integers: the bit pattern over GF(2^8), and the
# base-13 digits of the coefficient list over GF(13^4), which is how Zeebra's parsers read them.
# The moduli are Zeebra's: x^8 + x^4 + x^3 + x + 1 for `Gf256` and x^4 + x^3 + 1 for `Gf13Pow4`.
#
# Five shapes of input:
#   - "random": three random quadrics;
#   - "redundant": two random polynomials, a combination of them, and the first again;
#   - "common-factor": three multiples of one polynomial, whose syzygies are not all Koszul;
#   - "monomial": monomials, where the syzygy module is the classical one of the lcm relations;
#   - "principal": one generator, which has no syzygy.

BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2^64 - 2^32 + 1
FIRST_SEED = 2357


def field(name):
    t = polygen(GF(2 if name == "2^8" else 13), "t")
    if name == "2^8":
        return GF(2^8, "a", modulus=t^8 + t^4 + t^3 + t + 1)
    if name == "13^4":
        return GF(13^4, "a", modulus=t^4 + t^3 + 1)
    return GF(Integer(name))


def number(c):
    return c.to_integer() if c.parent().degree() > 1 else Integer(c)


def text(polynomial):
    if polynomial == 0:
        return "0"
    names = polynomial.parent().variable_names()
    terms = []
    for exponents, c in sorted(polynomial.dict().items(), reverse=True):
        factors = [str(number(c))]
        factors += [
            name if e == 1 else "%s^%d" % (name, e)
            for name, e in zip(names, exponents)
            if e > 0
        ]
        terms.append("*".join(factors))
    return "+".join(terms)


def listed(polynomials):
    return ", ".join(text(p) for p in polynomials)


def nonzero(R, degree, terms):
    while True:
        p = R.random_element(degree=degree, terms=terms)
        if p != 0:
            return p


def random(R, seed):
    return [nonzero(R, 2, 4) for _ in range(3)]


def redundant(R, seed):
    f, g = nonzero(R, 2, 3), nonzero(R, 2, 3)
    return [f, g, nonzero(R, 1, 2) * f + nonzero(R, 1, 2) * g, f]


def common_factor(R, seed):
    h = nonzero(R, 2, 3)
    return [h * nonzero(R, 1, 2) for _ in range(3)]


def monomial(R, seed):
    xs = R.gens()
    x, y = xs[0], xs[1]
    last = xs[-1]
    return [x^2 * y, x * y^2, y^3 * last, x^3]


def principal(R, seed):
    return [nonzero(R, 3, 5)]


def case(name, n, shape, seed):
    set_random_seed(seed)
    R = PolynomialRing(field(name), ["x", "y", "z"][:n], order="degrevlex")
    generators = shape(R, seed)
    I = R.ideal(generators)
    assert list(I.gens()) == generators, (name, n, seed)
    module = I.syzygy_module()
    assert module.ncols() == len(generators)
    rows = [list(row) for row in module.rows() if any(c != 0 for c in row)]
    for row in rows:
        assert sum(s * g for s, g in zip(row, generators)) == 0, (name, n, seed)
    member = sum(nonzero(R, 2, 3) * g for g in generators)
    cofactors = list(member.lift(I))
    assert len(cofactors) == len(generators)
    assert sum(c * g for c, g in zip(cofactors, generators)) == member, (name, n, seed)
    lines = [
        ("field", name),
        ("shape", shape.__name__),
        ("variables", ", ".join(R.variable_names())),
        ("generators", listed(generators)),
        ("syzygies", " ; ".join(listed(row) for row in rows) if rows else "none"),
        ("member", text(member)),
        ("cofactors", listed(cofactors)),
    ]
    outside = member + nonzero(R, 1, 2)
    if outside not in I:
        lines.append(("nonmember", text(outside)))
    return "".join("%s = %s\n" % line for line in lines)


SHAPES = [random, redundant, common_factor, monomial, principal]
CASES = [
    # (field, variable counts)
    ("2", [2, 3]),
    ("7", [2, 3]),
    ("32003", [2, 3]),
    (str(GOLDILOCKS), [2]),
    (str(BN254), [2]),
    ("2^8", [2]),
    ("13^4", [2]),
]

print("# %s. Written by" % version())
print("# sage tools/reference/2357-syzygy.sage")
print("# The syzygies and cofactors are Singular 4.4.1's, through Sage's libSingular.")
seed = FIRST_SEED
for name, counts in CASES:
    for shape in SHAPES:
        for n in counts:
            print()
            print(case(name, n, shape, seed), end="")
            seed += 1
