# Ideal-operation cases over prime fields Singular's own front end cannot name (#2353).
#
# Run:
#   sage tools/reference/2353-ideal-operations.sage \
#       > src/grobner/differential/ideal_operations_large_fields.txt
#
# `zeebra-differential --ideal-operations` asks Singular directly and Singular's `ring` takes a
# characteristic below 2^31, so its table stops at 2147483647. Sage reaches libSingular through
# coefficient domains with no such bound. This script writes cases in the layout of
# `src/grobner/differential/ideal_operations.txt` over a 64-bit prime and a 4-limb prime, and the
# test beside that table replays them.
#
# The questions have the shape `IdealOperationCase::draw` gives them: `I = <g^2*f1, g*f2, ...>`,
# a two-generator `J`, a homogeneous ideal saturated by a variable, and four probes for
# membership. Radical membership is asked as "the saturation by the probe is the unit ideal", and
# the three relations are `I : g^oo = I : g`, `I meet J = I*J` and `I + J` being proper.

FIELDS = [
    2^64 - 2^32 + 1,
    21888242871839275222246405745257275088548364400416034343698204186575808495617,
]
VARIABLES = [2, 3]
SEEDS_PER_RING = 2
FIRST_SEED = 2353


def text(polynomial):
    return str(polynomial).replace(" ", "")


def listed(polynomials):
    return ", ".join(text(p) for p in polynomials)


def basis(ideal):
    return listed(p for p in ideal.groebner_basis() if p != 0)


def padded(polynomial, x):
    """Each term raised to the total degree by a power of `x`, a variable already in the ring."""
    degree = polynomial.degree()
    return sum(c * m * x ^ (degree - m.degree()) for c, m in polynomial)


def case(p, n, seed):
    set_random_seed(seed)
    R = PolynomialRing(GF(p), ["x%d" % (i + 1) for i in range(n)], order="degrevlex")
    xs = R.gens()
    factors = [R.random_element(degree=2, terms=4) for _ in range(n)]
    other = [R.random_element(degree=2, terms=3) for _ in range(2)]
    variable = seed % n
    x = xs[variable]
    g = R.random_element(degree=1, terms=3)
    if g.degree() < 1:
        g += x
    ideal = [g * f for f in factors[: max(2, n - 1)]]
    ideal[0] *= g
    homogeneous = [padded(f, x) for f in factors[: n - 1]]
    homogeneous[0] *= x
    probes = [g * factors[0], ideal[0] * other[0] + ideal[1], g, other[0]]
    exponent = 2 + seed % 2

    I, J, H = R.ideal(ideal), R.ideal(other), R.ideal(homogeneous)
    reduced = I.groebner_basis()
    pair = [x, xs[(variable + 1) % n]]
    unit = R.ideal(1)
    saturation, quotient = I.saturation(R.ideal(g))[0], I.quotient(R.ideal(g))
    relations = [saturation == quotient, I.intersection(J) == I * J, I + J != unit]
    lines = [
        ("field", p),
        ("variable", variable),
        ("divisor", text(g)),
        ("exponent", exponent),
        ("variables", listed(xs)),
        ("ideal", listed(ideal)),
        ("other", listed(other)),
        ("homogeneous", listed(homogeneous)),
        ("probes", listed(probes)),
        ("saturation", basis(saturation)),
        ("quotient", basis(quotient)),
        ("intersection", basis(I.intersection(J))),
        ("variable-saturation", basis(H.saturation(R.ideal(x))[0])),
        ("elimination", basis(J.elimination_ideal([x]))),
        ("pair-elimination", basis((I + J).elimination_ideal(pair))),
        ("sum", basis(I + J)),
        ("product", basis(I * J)),
        ("power", basis(J ^ exponent)),
        ("membership", ", ".join(str(int(q.reduce(reduced) == 0)) for q in probes)),
        (
            "radical-membership",
            ", ".join(
                str(int(q == 0 or I.saturation(R.ideal(q))[0] == unit)) for q in probes
            ),
        ),
        ("relations", ", ".join(str(int(holds)) for holds in relations)),
    ]
    return "".join("%s = %s\n" % line for line in lines)


print("# %s. Written by" % version())
print("# sage tools/reference/2353-ideal-operations.sage")
seed = FIRST_SEED
for p in FIELDS:
    for n in VARIABLES:
        for _ in range(SEEDS_PER_RING):
            print()
            print(case(p, n, seed), end="")
            seed += 1
