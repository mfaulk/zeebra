#!/usr/bin/env python3
"""Deterministic GF(2) fixtures for #2007, each with its exhaustively enumerated solution set.

    fixtures.py write DIR     # DIR/<name>.anf and DIR/fixtures.json
    fixtures.py check DIR     # regenerate in memory and compare; exit 1 on any difference

A fixture is a system of Boolean polynomials in x(0)..x(n-1), one equation `p = 0` a line, in the
ANF text Bosphorus reads (`x(3)*x(7) + x(1) + 1`). Every monomial is multilinear: the ring is the
Boolean ring, x^2 = x, which is how every engine in the study is asked to read it.

The solution set is not taken from any solver. Algebraic fixtures are enumerated over all 2^n
points with one 2^n-bit truth table a polynomial. Circuit fixtures are enumerated over their input
bits, since every other variable is a gate output those inputs determine; each enumerated point is
then checked against the equations themselves.
"""
import hashlib
import json
import random
import sys
from pathlib import Path

# ---- polynomials -------------------------------------------------------------------------------
# A monomial is a sorted tuple of variable indices, () for 1. A polynomial is a set of monomials.


def text(poly):
    """One equation in Bosphorus's syntax, highest degree first, then by variables."""
    monomials = sorted(poly, key=lambda m: (-len(m), m))
    if not monomials:
        return "0"
    return " + ".join("*".join(f"x({v})" for v in m) if m else "1" for m in monomials)


def parse(line):
    """The inverse of `text`; a repeated monomial cancels, as in GF(2)."""
    poly = set()
    for term in line.replace(" ", "").split("+"):
        if term in ("", "0"):
            continue
        monomial = () if term == "1" else tuple(sorted({int(f[2:-1]) for f in term.split("*")}))
        poly ^= {monomial}
    return poly


def value(poly, point):
    """`poly` at `point`, a list of 0/1."""
    return sum(all(point[v] for v in m) for m in poly) & 1


def satisfies(system, point):
    return all(value(poly, point) == 0 for poly in system)


def enumerate_all(system, n):
    """Every root of `system` among the 2^n points, ascending in the integer whose bit i is x(i)."""
    size = 1 << n
    ones = (1 << size) - 1
    tables = []
    for i in range(n):
        period = 1 << (i + 1)
        block = ((1 << (1 << i)) - 1) << (1 << i)
        tables.append(block * (ones // ((1 << period) - 1)))
    roots = ones
    for poly in system:
        table = 0
        for monomial in poly:
            term = ones
            for v in monomial:
                term &= tables[v]
            table ^= term
        roots &= ~table & ones
    out = []
    while roots:
        low = roots & -roots
        out.append(low.bit_length() - 1)
        roots ^= low
    return out


def bits(index, n):
    return [index >> i & 1 for i in range(n)]


# ---- generators --------------------------------------------------------------------------------


def planted(rng, n, supports):
    """One equation a support, the constant chosen so a seeded point is a root."""
    point = [rng.getrandbits(1) for _ in range(n)]
    system = []
    for support in supports:
        poly = set(support)
        if value(poly, point):
            poly ^= {()}
        system.append(poly)
    return system


def dense_quadratic(rng, n):
    """Each x(i)*x(j), i < j, and each x(i), with probability 1/2."""
    monomials = [(i, j) for i in range(n) for j in range(i + 1, n)] + [(i,) for i in range(n)]
    return {m for m in monomials if rng.getrandbits(1)}


def sparse_quadratic(rng, n, quadratic, linear):
    poly = set()
    while len(poly) < quadratic:
        i, j = rng.randrange(n), rng.randrange(n)
        if i != j:
            poly.add((min(i, j), max(i, j)))
    while len(poly) < quadratic + linear:
        poly.add((rng.randrange(n),))
    return poly


def affine(rng, n):
    """Each variable with probability 1/2: a long XOR."""
    return {(i,) for i in range(n) if rng.getrandbits(1)}


def multiplier(k, product):
    """A k-by-k array multiplier as gate equations, its 2k output bits fixed to `product`.

    Variables: a_0..a_{k-1}, b_0..b_{k-1}, then one a gate. Partial products are AND gates; rows
    are added by ripple carry with s = x + y + c and carry = x*y + x*c + y*c, all degree 2.
    Returns (system, n, simulate), where simulate(a, b) is the full assignment those inputs force.
    """
    system, gates = [], []  # gates: (variable, polynomial over earlier variables)
    count = [2 * k]

    def gate(poly):
        v = count[0]
        count[0] += 1
        gates.append((v, poly))
        system.append(poly | {(v,)})
        return v

    def pair(x, y):
        return (min(x, y), max(x, y))

    a, b = list(range(k)), list(range(k, 2 * k))
    partial = [[gate({pair(a[i], b[j])}) for i in range(k)] for j in range(k)]
    acc = list(partial[0]) + [None] * k
    for j in range(1, k):
        carry = None
        for i in range(k):
            x, y = acc[j + i], partial[j][i]
            operands = [w for w in (x, y, carry) if w is not None]
            if len(operands) == 1:
                acc[j + i], carry = operands[0], None
            else:
                acc[j + i] = gate({(w,) for w in operands})
                carry = gate({pair(u, w) for n_, u in enumerate(operands) for w in operands[n_ + 1:]})
        acc[j + k] = carry
    for position, wire in enumerate(acc):
        system.append({(wire,)} ^ ({()} if product >> position & 1 else set()))
    n = count[0]

    def simulate(x, y):
        point = [x >> i & 1 for i in range(k)] + [y >> i & 1 for i in range(k)] + [0] * (n - 2 * k)
        for v, poly in gates:
            point[v] = value(poly, point)
        return point

    return system, n, simulate


def build():
    """Every fixture: name, family, n, system, roots (lists of 0/1), how they were enumerated."""
    out = []

    def algebraic(name, family, n, system):
        roots = [bits(index, n) for index in enumerate_all(system, n)]
        out.append((name, family, n, system, roots, f"all 2^{n} points"))

    for n, m in ((16, 16), (16, 32), (20, 40)):
        rng = random.Random(f"mq-dense-n{n}-m{m}")
        algebraic(f"mq-dense-n{n}-m{m}", "dense-mq", n,
                  planted(rng, n, [dense_quadratic(rng, n) for _ in range(m)]))

    rng = random.Random("mq-dense-n16-m10")
    algebraic("mq-dense-n16-m10", "dense-mq-many", 16,
              planted(rng, 16, [dense_quadratic(rng, 16) for _ in range(10)]))

    # No root: a planted system with constants flipped, the first seeded flip that leaves none.
    rng = random.Random("mq-dense-n16-m24-unsat")
    base = planted(rng, 16, [dense_quadratic(rng, 16) for _ in range(24)])
    while True:
        system = [poly ^ ({()} if rng.getrandbits(1) else set()) for poly in base]
        if not enumerate_all(system, 16):
            break
    algebraic("mq-dense-n16-m24-unsat", "dense-mq-unsat", 16, system)

    rng = random.Random("mq-sparse-n20-m20")
    algebraic("mq-sparse-n20-m20", "sparse-mq", 20,
              planted(rng, 20, [sparse_quadratic(rng, 20, 3, 3) for _ in range(20)]))

    for n, rows, quadratics in ((20, 12, 8), (24, 14, 10)):
        rng = random.Random(f"xor-heavy-n{n}")
        supports = [affine(rng, n) for _ in range(rows)]
        supports += [sparse_quadratic(rng, n, 3, 2) for _ in range(quadratics)]
        algebraic(f"xor-heavy-n{n}", "xor-heavy", n, planted(rng, n, supports))

    for k, products in ((3, (49, 35, 12, 37)), (4, (225, 143, 36, 251))):
        for product in products:
            system, n, simulate = multiplier(k, product)
            roots = [simulate(x, y) for y in range(1 << k) for x in range(1 << k)
                     if x * y == product]
            assert all(satisfies(system, root) for root in roots)
            # A non-factorisation must fail, or the gate equations do not define the product.
            assert not satisfies(system, simulate(1, 1)) or product == 1
            out.append((f"mul{k}x{k}-c{product}", "circuit", n, system, roots,
                        f"all 2^{2 * k} input pairs; other variables are gate outputs"))
    return out


def render():
    """{filename: text} for every fixture file and the manifest."""
    files, manifest = {}, []
    for name, family, n, system, roots, method in build():
        assert len(roots) < 256, name
        body = "".join(text(poly) + "\n" for poly in system)
        assert [parse(line) for line in body.splitlines()] == system
        files[f"{name}.anf"] = body
        manifest.append({
            "name": name,
            "family": family,
            "variables": n,
            "equations": len(system),
            "terms": sum(len(poly) for poly in system),
            "solutions": len(roots),
            # x(0) first. Every fixture here has fewer than 256 roots, so this is all of them.
            "roots": ["".join(map(str, root)) for root in roots],
            "enumerated": method,
            "sha256": hashlib.sha256(body.encode()).hexdigest(),
        })
    files["fixtures.json"] = json.dumps(manifest, indent=1) + "\n"
    return files


def main(argv):
    if len(argv) != 3 or argv[1] not in ("write", "check"):
        print(__doc__, file=sys.stderr)
        return 2
    directory = Path(argv[2])
    files = render()
    if argv[1] == "write":
        directory.mkdir(parents=True, exist_ok=True)
        for name, body in files.items():
            (directory / name).write_text(body)
        return 0
    stale = [name for name, body in files.items()
             if not (directory / name).is_file() or (directory / name).read_text() != body]
    for name in stale:
        print(f"differs: {directory / name}")
    return 1 if stale else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
