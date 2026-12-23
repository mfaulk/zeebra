"""#2007: PolyBoRi (BRiAl through Sage) on one ANF fixture, one JSON line.

    <sage env>/bin/python pbori_points.py <fixture.anf> <variables> [--all]

The ring is Sage's `BooleanPolynomialRing` in degree-reverse-lexicographic order, so x^2 = x is in
the ring and no field equation is written. Three figures, kept apart:

- `basis`: the Groebner basis (`groebner_basis()`), its size, terms and ZDD nodes. `{1}` is the
  basis-only reading of "no root".
- `point`: one root by fixing variables in turn: x(i) = 0 is kept when the basis of the ideal
  with x(i) added is not `{1}`, otherwise x(i) + 1 is added. n more basis calls, no search.
- `--all`: the count from Sage's `variety()`, which enumerates.

The witness is x(0) first; the caller checks it against the fixture.
"""
import json
import sys
import time

from sage.all import BooleanPolynomialRing


def main(argv):
    path, variables = argv[1], int(argv[2])
    ring = BooleanPolynomialRing(variables, "x", order="degrevlex")
    x = ring.gens()
    system = []
    for line in open(path):
        poly = ring.zero()
        for term in line.replace(" ", "").strip().split("+"):
            if term in ("", "0"):
                continue
            monomial = ring.one()
            if term != "1":
                for factor in term.split("*"):
                    monomial *= x[int(factor[2:-1])]
            poly += monomial
        system.append(poly)

    start = time.perf_counter()
    basis = list(ring.ideal(system).groebner_basis())
    basis_s = time.perf_counter() - start
    record = {
        "arm": "polybori",
        "basis_size": len(basis),
        "basis_terms": sum(len(p) for p in basis),
        "basis_zdd_nodes": sum(p.set().n_nodes() for p in basis),
        "input_zdd_nodes": sum(p.set().n_nodes() for p in system),
        "basis_s": round(basis_s, 6),
    }
    unit = len(basis) == 1 and basis[0] == ring.one()
    start = time.perf_counter()
    if unit:
        record.update(status="unsat", witness=None)
    else:
        current, witness = basis, []
        for i in range(variables):
            trial = list(ring.ideal(current + [x[i]]).groebner_basis())
            if len(trial) == 1 and trial[0] == ring.one():
                trial = list(ring.ideal(current + [x[i] + 1]).groebner_basis())
                witness.append("1")
            else:
                witness.append("0")
            current = trial
        record.update(status="sat", witness="".join(witness))
    record["point_s"] = round(time.perf_counter() - start, 6)
    if "--all" in argv:
        start = time.perf_counter()
        record["count"] = 0 if unit else len(ring.ideal(basis).variety())
        record["count_s"] = round(time.perf_counter() - start, 6)
    print(json.dumps(record))


if __name__ == "__main__":
    main(sys.argv)
