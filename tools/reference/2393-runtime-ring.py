#!/usr/bin/env python3
"""Reference answers for `runtime_ring::PolynomialRing` (#2393): element arithmetic and ideal
operations over GF(2), a small prime, a 31-bit prime, Goldilocks and BN254 Fr.

Run with the Python of a SageMath installation, with that installation's `bin` on `PATH`, from
the repository root:

    PATH=<sage prefix>/bin:$PATH <sage prefix>/bin/python tools/reference/2393-runtime-ring.py \
        tests/fixtures/runtime_ring/2393-sage.txt

The records go to the file named, and not to standard output, where Singular writes warnings of
its own. They are deterministic for a given Sage version: the seed is fixed below. CI has no
Sage, so the file is committed and `tests/runtime_ring.rs` reads it. A count of the records
written, by field and operation, goes to standard error.

An operation Sage refuses, or does not finish in LIMIT seconds, writes no record. With Sage
10.10 that is the radical over the three primes of 31 bits and more, which Singular's `radical`
refuses; the variety over those comes from Sage's own triangular decomposition.

Format: one record per line, fields separated by tabs. A polynomial is Sage's text without
spaces; a list of polynomials is joined by `;`; a point is its coordinates in the ring's variable
order joined by `,`, and a list of points is joined by `;`, `-` when empty.

    ring <p> <order> <names>      every record that follows is in GF(p)[names] under the order
                                  (grevlex, lex or grlex); names are joined by `,`
    add <f> <g> <f+g>
    sub <f> <g> <f-g>
    mul <f> <g> <f*g>
    neg <f> <-f>
    pow <f> <e> <f^e>
    subs <f> <variable> <g> <f with g for the variable>
    eval <f> <point> <f(point)>
    deg <f> <total degree>        -1 for zero
    lt <f> <leading term>         0 for zero
    gb <I> <the reduced Groebner basis under the ring's order>
    nf <I> <f> <f reduced modulo that basis>
    in <I> <f> <1 if f is in I, else 0>
    elim <I> <variables> <generators of I without the variables>
    sat <I> <g> <generators of I : g^infinity>
    quo <I> <g> <generators of I : g>
    cap <I> <J> <generators of the intersection>
    dim <I> <Krull dimension>     -1 for the unit ideal
    hs <I> <numerator>            I homogeneous: the numerator of its Hilbert series over
                                  (1 - t)^n, coefficients ascending, joined by `,`
    ahs <I> <numerator>           the same for the homogenization of I, over (1 - t)^(n + 1)
    rad <I> <generators of the radical>           I zero-dimensional
    sol <I> <the points of I over GF(p)>          I zero-dimensional
"""

import random
import sys
from collections import Counter

from cysignals.alarm import AlarmInterrupt, alarm, cancel_alarm
from sage.all import GF, PolynomialRing, set_random_seed
from sage.version import version

SEED = 2393
LIMIT = 20

GOLDILOCKS = 2**64 - 2**32 + 1
BN254_FR = 21888242871839275222246405745257275088548364400416034343698204186575808495617
FIELDS = [2, 101, 2147483629, GOLDILOCKS, BN254_FR]
ORDERS = {"grevlex": "degrevlex", "lex": "lex", "grlex": "deglex"}
RINGS = [(["x", "y", "z"], "grevlex"), (["x", "y"], "lex"), (["a", "b", "c", "d"], "grlex")]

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
    for _ in range(10):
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
        record(p, "eval", text(f), ",".join(str(v) for v in point), f(*point))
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
                points = [",".join(str(point[v]) for v in xs) for point in variety]
                record(p, "sol", gens, ";".join(sorted(points)) if points else "-")


def main():
    lines.append(f"# SageMath {version}, tools/reference/2393-runtime-ring.py, seed {SEED}")
    set_random_seed(SEED)
    rng = random.Random(SEED)
    for p in FIELDS:
        for names, order in RINGS:
            R = PolynomialRing(GF(p), names, order=ORDERS[order])
            lines.append("\t".join(["ring", str(p), order, ",".join(names)]))
            arithmetic(p, R, rng)
            ideals(p, R, names, rng)
    with open(sys.argv[1], "w") as out:
        out.write("\n".join(lines) + "\n")
    operations = sorted({name for _, name in counts})
    for p in FIELDS:
        row = " ".join(f"{name}={counts[(p, name)]}" for name in operations)
        print(f"{p}: {row}", file=sys.stderr)
    print(f"total: {sum(counts.values())}", file=sys.stderr)


if __name__ == "__main__":
    main()
