# Primary decompositions of zero-dimensional ideals over finite fields, from Singular through
# Sage (#2355).
#
# Run:
#   sage tools/reference/2355-primary.sage > tests/fixtures/grobner/2355-primary.txt
#
# Each case is an ideal and its primary components. A component is three lines: the reduced
# degrevlex basis of the primary ideal, that of its prime, and the vector-space dimension of the
# quotient by the primary ideal. The test in `tests/primary.rs` replays the file and compares the
# components as a set.
#
# Three oracles, named on each case's `oracle` line:
#   - "singular-gtz": Singular's `primdecGTZ` (`primdec.lib`), reached through
#     `I.complete_primary_decomposition(algorithm="gtz")`.
#   - "singular-sy": Singular's `primdecSY`, the same call with `algorithm="sy"`, in
#     characteristic below 13. There `primdecGTZ` warns that "the characteristic is perhaps too
#     small to use the algorithm of Gianni/Trager/Zacharias" and did not return on the first
#     GF(2) case of this file (it printed "loop in primaryTest" until stopped).
#   - "form": `primdec.lib` refuses a prime above 2^31, so over the 64-bit prime and BN254's
#     scalar field the decomposition is assembled here instead: a random linear form u, the
#     minimal polynomial of multiplication by u on the quotient from Sage's linear algebra, its
#     factorization by Sage, and I + <g(u)^e> for each factor g^e. A form is accepted only when
#     every prime I + <g(u)> + (squarefree eliminants) has a quotient of dimension deg g, which
#     makes that quotient the field k[t]/g. This is the method Zeebra uses, carried out by other
#     code, so it is a weaker check than Singular's. Over the fields of more than 1000 elements
#     where Singular does run, the script asserts that the two agree.
#
# Elements of an extension field are written as integers: the bit pattern over GF(2^8), and the
# base-13 digits of the coefficient list over GF(13^4), which is how Zeebra's parsers read them.
# The moduli are Zeebra's: x^8 + x^4 + x^3 + x + 1 for `Gf256` and x^4 + x^3 + 1 for `Gf13Pow4`.
#
# Shapes of input:
#   - "square" and "product": J^2 and J*K for random zero-dimensional J and K;
#   - "triangular": a univariate with repeated factors and one generator per further variable
#     that is a power in it;
#   - "conjugate": the same irreducible polynomial in each variable, to a power in the first, so
#     that several components share a residue field and no variable tells them apart;
#   - "grid": powers of the field equations, whose q^n rational points no linear form over
#     GF(q) can separate. Small fields only;
#   - "frobenius": generators x_i^p - c_i and their relatives, where every derivative vanishes.
#     Small characteristic only.

from sage.version import version as SAGE_VERSION

BN254 = 21888242871839275222246405745257275088548364400416034343698204186575808495617
GOLDILOCKS = 2^64 - 2^32 + 1
FIRST_SEED = 2355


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
        if J.dimension() == 0 and not J.is_one():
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


def conjugate(R, seed):
    xs = R.gens()
    g = PolynomialRing(R.base_ring(), "t").irreducible_element(2 + seed % 2)
    return [g(xs[0]) ^ 2] + [g(x) for x in xs[1:]]


def grid(R, seed):
    q = R.base_ring().order()
    return [(x ^ q - x) ^ (1 + (seed + i) % 2) for i, x in enumerate(R.gens())]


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


def minimal_polynomial(I, u):
    """Of multiplication by u on the quotient by I, from its matrix on the normal basis."""
    R = I.ring()
    basis = list(I.normal_basis())
    index = {b: i for i, b in enumerate(basis)}
    M = matrix(R.base_ring(), len(basis), len(basis))
    for j, b in enumerate(basis):
        for c, m in I.reduce(u * b):
            M[index[m], j] = c
    return M.minimal_polynomial()


def decomposition_by_form(I):
    """[(primary, prime)] of the zero-dimensional I, by a linear form checked to separate."""
    R = I.ring()
    k = R.base_ring()
    for _ in range(64):
        u = sum(k.random_element() * x for x in R.gens())
        found = []
        for g, e in minimal_polynomial(I, u).factor():
            primary = I + R.ideal(g(u) ^ e)
            prime = radical_by_elimination(I + R.ideal(g(u)))
            if prime.vector_space_dimension() != g.degree():
                break
            found.append((primary, prime))
        else:
            return found
    raise ValueError("no linear form in general position")


def key(pair):
    return (listed(pair[1].groebner_basis()), listed(pair[0].groebner_basis()))


def case(name, n, shape, seed):
    set_random_seed(seed)
    R = PolynomialRing(field(name), ["x", "y", "z"][:n], order="degrevlex")
    generators = [g for g in shape(R, seed) if g != 0]
    I = R.ideal(generators)
    assert I.dimension() == 0, (name, n, seed)
    oracle = "form"
    if R.base_ring().characteristic() < 2^31:
        algorithm = "sy" if R.base_ring().characteristic() < 13 else "gtz"
        oracle = "singular-" + algorithm
        pairs = I.complete_primary_decomposition(algorithm=algorithm)
        if R.base_ring().order() > 1000:
            other = decomposition_by_form(I)
            assert sorted(map(key, pairs)) == sorted(map(key, other)), (name, n, seed)
    else:
        pairs = decomposition_by_form(I)
    pairs = sorted(pairs, key=key)
    # Independent of how the pairs were found.
    assert I == R.ideal(1).intersection(*[Q for Q, _ in pairs]) if len(pairs) > 1 else I == pairs[0][0]
    dimensions = [Q.vector_space_dimension() for Q, _ in pairs]
    assert sum(dimensions) == I.vector_space_dimension()
    for Q, P in pairs:
        assert radical_by_elimination(Q) == P
    lines = [
        ("field", name),
        ("shape", shape.__name__),
        ("oracle", oracle),
        ("variables", ", ".join(R.variable_names())),
        ("ideal", listed(generators)),
        ("dimension", I.vector_space_dimension()),
    ]
    for (Q, P), dimension in zip(pairs, dimensions):
        lines += [
            ("primary", listed(p for p in Q.groebner_basis() if p != 0)),
            ("prime", listed(p for p in P.groebner_basis() if p != 0)),
            ("multiplicity", dimension),
        ]
    return "".join("%s = %s\n" % line for line in lines)


CASES = [
    # (field, shapes, variable counts)
    ("2", [square, product, triangular, conjugate, grid, frobenius], [2, 3]),
    ("3", [square, product, triangular, conjugate, grid, frobenius], [2]),
    ("7", [product, triangular, conjugate, frobenius], [2]),
    ("32003", [square, product, triangular, conjugate], [2, 3]),
    (str(GOLDILOCKS), [square, product, triangular, conjugate], [2]),
    (str(BN254), [square, product, triangular, conjugate], [2]),
    ("2^8", [square, product, triangular, conjugate, frobenius], [2]),
    ("13^4", [product, triangular, conjugate], [2]),
]

print("# SageMath version %s. Written by" % SAGE_VERSION)
print("# sage tools/reference/2355-primary.sage")
seed = FIRST_SEED
for name, shapes, counts in CASES:
    for shape in shapes:
        for n in counts:
            print()
            print(case(name, n, shape, seed), end="")
            seed += 1
