# Radicals of zero-dimensional ideals over finite fields, from Singular through Sage (#2354).
#
# Run:
#   sage tools/reference/2354-radical.sage > tests/fixtures/grobner/2354-radical.txt
#
# Each case is an ideal, the reduced degrevlex basis of its radical, and the vector-space
# dimension of the quotient by that radical, which is the number of points over the algebraic
# closure. The test in `tests/radical.rs` replays the file.
#
# Two oracles, named on each case's `oracle` line:
#   - "singular": Singular's `radical` (`primdec.lib`), reached through `I.radical()`.
#   - "elimination": `primdec.lib` refuses a prime above 2^31 (`hasFieldCoefficient`), so over
#     the 64-bit prime and BN254's scalar field the radical is assembled here instead, from
#     Singular's elimination ideals and Sage's univariate `radical()`. Wherever Singular's
#     `radical` does run, the script asserts that the two agree.
#
# Elements of an extension field are written as integers: the bit pattern over GF(2^8), and the
# base-13 digits of the coefficient list over GF(13^4), which is how Zeebra's parsers read them.
# The moduli are Zeebra's: x^8 + x^4 + x^3 + x + 1 for `Gf256` and x^4 + x^3 + 1 for `Gf13Pow4`.
#
# Four shapes of input:
#   - "square" and "product": J^2 and J*K for random zero-dimensional J and K;
#   - "triangular": a univariate with repeated factors and one generator per further variable
#     that is a power in it;
#   - "frobenius": generators x_i^p - c_i and their relatives, where every derivative vanishes and
#     the squarefree part needs a p-th root of the coefficients. Small characteristic only.

BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2^64 - 2^32 + 1
FIRST_SEED = 2354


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


def random_zero_dimensional(R, degree):
    """`n` random polynomials of the given degree in `n` variables, redrawn until finite."""
    while True:
        J = R.ideal([R.random_element(degree=degree, terms=4) for _ in R.gens()])
        if J.dimension() == 0:
            return J


def square(R, seed):
    J = random_zero_dimensional(R, 2)
    return (J * J).gens()


def product(R, seed):
    return (random_zero_dimensional(R, 2) * random_zero_dimensional(R, 1 + seed % 2)).gens()


def triangular(R, seed):
    xs = R.gens()
    k = R.base_ring()
    a, b = k.random_element(), k.random_element()
    first = (xs[0] - a) ^ 2 * (xs[0] ^ 2 + xs[0] + b) ^ (1 + seed % 2) * (xs[0] - b)
    rest = [
        (x - R.random_element(degree=1, terms=2)(*([xs[0]] * len(xs)))) ^ (2 + (seed + i) % 2)
        for i, x in enumerate(xs[1:])
    ]
    return [first] + rest


def frobenius(R, seed):
    xs = R.gens()
    k = R.base_ring()
    p = k.characteristic()
    generators = [xs[0] ^ p - k.random_element()]
    for i, x in enumerate(xs[1:]):
        previous = xs[i]
        if (seed + i) % 2 == 0:
            generators.append(x ^ p - k.random_element() * previous ^ p - k.random_element())
        else:
            generators.append((x ^ 2 - previous) ^ p * (x - k.random_element()))
    return generators


def radical_by_elimination(I):
    """I with the squarefree part of each variable's elimination polynomial adjoined."""
    R = I.ring()
    adjoined = []
    for x in R.gens():
        (eliminant,) = I.elimination_ideal([y for y in R.gens() if y != x]).gens()
        adjoined.append(R(eliminant.univariate_polynomial().radical()(x)))
    return I + R.ideal(adjoined)


def case(name, n, shape, seed):
    set_random_seed(seed)
    R = PolynomialRing(field(name), ["x", "y", "z"][:n], order="degrevlex")
    generators = [g for g in shape(R, seed) if g != 0]
    I = R.ideal(generators)
    assert I.dimension() == 0, (name, n, seed)
    radical = radical_by_elimination(I)
    oracle = "elimination"
    if R.base_ring().characteristic() < 2^31:
        oracle = "singular"
        assert I.radical() == radical, (name, n, seed)
        radical = I.radical()
    # Independent of `radical`: it contains I, lies in I's radical, and is its own radical.
    assert all(g in radical for g in generators)
    assert all(R.ideal(1) == I.saturation(R.ideal(g))[0] for g in radical.gens())
    assert radical_by_elimination(radical) == radical
    lines = [
        ("field", name),
        ("shape", shape.__name__),
        ("oracle", oracle),
        ("variables", ", ".join(R.variable_names())),
        ("ideal", listed(generators)),
        ("radical", listed(p for p in radical.groebner_basis() if p != 0)),
        ("is-radical", int(radical == I)),
        ("dimension", I.vector_space_dimension()),
        ("radical-dimension", radical.vector_space_dimension()),
    ]
    return "".join("%s = %s\n" % line for line in lines)


CASES = [
    # (field, shapes, variable counts)
    ("2", [square, product, triangular, frobenius], [2, 3]),
    ("3", [square, product, triangular, frobenius], [2, 3]),
    ("7", [square, product, triangular, frobenius], [2]),
    ("32003", [square, product, triangular], [2, 3]),
    (str(GOLDILOCKS), [square, product, triangular], [2]),
    (str(BN254), [square, product, triangular], [2]),
    ("2^8", [square, product, triangular, frobenius], [2]),
    ("13^4", [square, product, triangular, frobenius], [2]),
]

print("# %s. Written by" % version())
print("# sage tools/reference/2354-radical.sage")
seed = FIRST_SEED
for name, shapes, counts in CASES:
    for shape in shapes:
        for n in counts:
            print()
            print(case(name, n, shape, seed), end="")
            seed += 1
