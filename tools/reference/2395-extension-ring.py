#!/usr/bin/env python3
"""Reference answers for `runtime_ring::PolynomialRing` over extension fields (#2395): GF(2^8),
GF(3^5) and GF(65521^2), and the embeddings of subfields.

Run with the Python of a SageMath installation, with that installation's `bin` on `PATH`, from
the repository root:

    PATH=<sage prefix>/bin:$PATH <sage prefix>/bin/python tools/reference/2395-extension-ring.py \
        tests/fixtures/runtime_ring/2395-sage.txt

The records go to the file named, as `2393-runtime-ring.py` writes them and in its format, with
these differences:

    ring <p>:<modulus> <order> <names>
                                  the field is GF(p)[a] / (modulus), the modulus Sage builds
                                  GF(p^k) with, written as its coefficients from the constant
                                  term to the leading one, joined by `,`
    embed <subfield> <f> <image>  f is over the subfield, written as a ring line writes a field
                                  (a prime field as `p`), in the same variables; the image is
                                  under the embedding that sends the subfield's generator to
                                  the power (p^k - 1) / (p^d - 1) of this field's

A coefficient is a polynomial in the generator `a`, which Sage writes in parentheses before a
monomial. An operation Sage refuses, or does not finish in LIMIT seconds, writes no record.
"""

import random
import sys
from collections import Counter

from cysignals.alarm import AlarmInterrupt, alarm, cancel_alarm
from sage.all import GF, PolynomialRing, set_random_seed
from sage.version import version

SEED = 2395
LIMIT = 20

FIELDS = [(2, 8), (3, 5), (65521, 2)]
# The subfields whose embedding is recorded: (p, d) into (p, k), with d = 1 the prime field.
SUBFIELDS = {(2, 8): [1, 2, 4], (3, 5): [1], (65521, 2): [1]}
ORDERS = {"grevlex": "degrevlex", "lex": "lex", "grlex": "deglex"}
RINGS = [(["x", "y", "z"], "grevlex"), (["x", "y"], "lex")]

counts = Counter()
lines = []


def text(f):
    return str(f).replace(" ", "")


def listed(polynomials):
    polynomials = [text(f) for f in polynomials]
    return ";".join(polynomials) if polynomials else "0"


def within_limit(compute):
    """`compute()`, or None when Sage refuses or runs past LIMIT seconds."""
    alarm(LIMIT)
    try:
        return compute()
    except (Exception, AlarmInterrupt):
        return None
    finally:
        cancel_alarm()


def record(p, name, *fields):
    counts[(p, name)] += 1
    lines.append("\t".join([name, *[str(field) for field in fields]]))


def homogeneous(R, rng, degree, terms):
    monomials = list(R.monomials_of_degree(degree))
    chosen = rng.sample(monomials, min(terms, len(monomials)))
    return sum(R.base_ring().random_element() * m for m in chosen)


def systems(R, rng):
    xs = R.gens()
    n = len(xs)

    def c():
        return R(rng.randrange(50))

    def rnd(degree, terms):
        return R.random_element(degree=degree, terms=terms)

    return [
        # As many random quadrics as variables.
        [rnd(2, 4) for _ in xs],
        # A triangular system whose points are rational.
        [(xs[0] - c()) * (xs[0] - c())] + [xs[i] - c() * xs[i - 1] - c() for i in range(1, n)],
        # Not radical.
        [(xs[0] - c()) ** 2 * (xs[0] - c())] + [(xs[i] - c()) ** (1 + i % 2) for i in range(1, n)],
        # Fewer equations than variables.
        [rnd(2, 3) for _ in range(n - 1)],
        [rnd(3, 4)],
        # Two components, and one of them embedded.
        [xs[0] * xs[1], xs[0] * xs[-1]],
        [xs[0] ** 2 * (xs[1] - c()), xs[0] * (xs[-1] + c()) * xs[1]],
        # Homogeneous.
        [homogeneous(R, rng, 2, 3) for _ in range(2)],
        [homogeneous(R, rng, 2, 3) for _ in xs],
        [xs[0] ** 2, xs[0] * xs[1], xs[-1] ** 3],
        # The unit ideal, the zero ideal and a linear system.
        [xs[0], xs[0] + 1],
        [R(0)],
        [xs[i] + c() * xs[(i + 1) % n] + c() for i in range(n)],
    ]


def arithmetic(p, R, rng):
    xs = R.gens()
    for _ in range(6):
        f = R.random_element(degree=3, terms=5)
        g = R.random_element(degree=2, terms=4)
        record(p, "add", text(f), text(g), text(f + g))
        record(p, "sub", text(f), text(g), text(f - g))
        record(p, "mul", text(f), text(g), text(f * g))
        record(p, "neg", text(f), text(-f))
        e = rng.randrange(5)
        record(p, "pow", text(g), e, text(g**e))
        variable = rng.choice(xs)
        record(p, "subs", text(f), variable, text(g), text(f.subs({variable: g})))
        point = [R.base_ring().random_element() for _ in xs]
        record(p, "eval", text(f), ",".join(text(v) for v in point), text(f(*point)))
        record(p, "deg", text(f), f.degree() if f != 0 else -1)
        record(p, "lt", text(f), text(f.lt()) if f != 0 else 0)
    record(p, "deg", "0", -1)
    record(p, "lt", "0", 0)
    record(p, "pow", "0", 0, "1")


def ideals(p, R, names, rng):
    xs = R.gens()
    n = len(xs)
    all_systems = systems(R, rng)
    graded = PolynomialRing(R.base_ring(), names, order="degrevlex")
    with_h = PolynomialRing(R.base_ring(), names + ["h"], order="degrevlex")
    for at, generators in enumerate(all_systems):
        I = R.ideal(generators)
        gens = listed(generators)

        basis = within_limit(lambda: list(R.ideal(list(I.groebner_basis())).interreduced_basis()))
        if basis is None:
            continue
        # Sage writes the unit ideal's basis as [1] and the zero ideal's as [0].
        record(p, "gb", gens, listed(basis))

        f = R.random_element(degree=3, terms=4)
        member = sum(R.random_element(degree=1, terms=2) * g for g in generators)
        for candidate in (f, member):
            reduced = within_limit(lambda: candidate.reduce(basis))
            if reduced is not None:
                record(p, "nf", gens, text(candidate), text(reduced))
                record(p, "in", gens, text(candidate), 1 if reduced == 0 else 0)

        for variables in ([xs[0]], list(xs[: n - 1]), [xs[-1]]):
            kept = within_limit(lambda: I.elimination_ideal(variables).gens())
            if kept is not None:
                record(p, "elim", gens, ",".join(str(v) for v in variables), listed(kept))

        for g in (xs[0], xs[-1] + rng.randrange(50), xs[0] * xs[1]):
            saturated = within_limit(lambda: I.saturation(R.ideal(g))[0].gens())
            if saturated is not None:
                record(p, "sat", gens, text(g), listed(saturated))
            quotient = within_limit(lambda: I.quotient(R.ideal(g)).gens())
            if quotient is not None:
                record(p, "quo", gens, text(g), listed(quotient))

        other = all_systems[(at + 1) % len(all_systems)]
        meet = within_limit(lambda: I.intersection(R.ideal(other)).gens())
        if meet is not None:
            record(p, "cap", gens, listed(other), listed(meet))

        dimension = within_limit(lambda: int(I.dimension()))
        if dimension is not None:
            record(p, "dim", gens, dimension)

        if all(g.is_homogeneous() for g in generators):
            numerator = within_limit(lambda: I.hilbert_numerator().list())
            if numerator is not None:
                record(p, "hs", gens, ",".join(str(c) for c in numerator) or "0")
        homogenized = within_limit(
            lambda: with_h.ideal(
                [
                    with_h(g).homogenize("h")
                    for g in graded.ideal([graded(g) for g in generators]).groebner_basis()
                ]
            )
            .hilbert_numerator()
            .list()
        )
        if homogenized is not None:
            record(p, "ahs", gens, ",".join(str(c) for c in homogenized) or "0")

        if dimension == 0:
            radical = within_limit(lambda: I.radical().gens())
            if radical is not None:
                record(p, "rad", gens, listed(radical))
            variety = within_limit(lambda: I.variety())
            if variety is not None:
                points = [",".join(text(point[v]) for v in xs) for point in variety]
                record(p, "sol", gens, ";".join(sorted(points)) if points else "-")


def field_token(K):
    if K.degree() == 1:
        return str(K.characteristic())
    return f"{K.characteristic()}:{','.join(str(c) for c in K.modulus().list())}"


def embeddings(key, R, names, order):
    p, k = key
    K = R.base_ring()
    for d in SUBFIELDS[(p, k)]:
        small = GF(p**d, "a")
        image = K.gen() ** ((p**k - 1) // (p**d - 1)) if d > 1 else None
        # `hom` refuses an image that is not a root of the subfield's modulus, so building it
        # checks that the two Conway polynomials are compatible in this way.
        into = small.hom([image]) if d > 1 else K.coerce_map_from(small)
        S = PolynomialRing(small, names, order=ORDERS[order])
        for _ in range(8):
            f = S.random_element(degree=3, terms=5)
            record(key, "embed", field_token(small), text(f), text(f.map_coefficients(into, K)))


def main():
    lines.append(f"# SageMath {version}, tools/reference/2395-extension-ring.py, seed {SEED}")
    set_random_seed(SEED)
    rng = random.Random(SEED)
    for key in FIELDS:
        p, k = key
        K = GF(p**k, "a")
        for names, order in RINGS:
            R = PolynomialRing(K, names, order=ORDERS[order])
            lines.append("\t".join(["ring", field_token(K), order, ",".join(names)]))
            arithmetic(key, R, rng)
            ideals(key, R, names, rng)
            embeddings(key, R, names, order)
    with open(sys.argv[1], "w") as out:
        out.write("\n".join(lines) + "\n")
    operations = sorted({name for _, name in counts})
    for key in FIELDS:
        row = " ".join(f"{name}={counts[(key, name)]}" for name in operations)
        print(f"{key[0]}^{key[1]}: {row}", file=sys.stderr)
    print(f"total: {sum(counts.values())}", file=sys.stderr)


if __name__ == "__main__":
    main()
