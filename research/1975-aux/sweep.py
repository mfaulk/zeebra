"""Sparse nonlinear substitutions. A monomial is a sorted tuple of variable indices."""
import sys
from collections import Counter, defaultdict
from math import comb, prod
from pathlib import Path
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "1977-structure"))
from census import models
from research_records import sha256_file

AIR = {
    1: "515bf972d07354903ec01ddfb5f9907d8ab728aeed5074ea11db067899452f51",
    2: "ea9bacfa5cf70a84103e447f1fd0191449f5c1c12d228804d7368383210faeef",
    4: "fca6639c29e21dffd312afd805af54fb481324b10f5122fc401fc49c88e35a2b",
}
ARMS = ((0, 1), (3, 2), (5, 2), (7, 2), (9, 2), (9, 4))
SOLVE = ("air1", "koalabear/pt-poseidon2-rf2-rp2-s6")


def parse(line):
    row = {}
    for term in line.rstrip(",\n").split(" + "):
        factors = term.split("*")
        c = 1 if factors[0].startswith("x_") else int(factors.pop(0))
        m = []
        for f in factors:
            v, _, power = f.removeprefix("x_").partition("^")
            m.extend([int(v)] * int(power or 1))
        key = tuple(sorted(m))
        assert key not in row and c > 0
        row[key] = c
    return row


def inputs(work):
    for height, digest in AIR.items():
        assert sha256_file(work / f"chain{height}.ms") == digest
        with (work / f"chain{height}.ms").open() as f:
            n = 16 + 298 * height
            assert f.readline().strip().split(",") == [f"x_{i}" for i in range(n)]
            p = int(f.readline())
            assert p == 2013265921
            yield f"air{height}", n, p, [parse(line) for line in f]
    for name, labels, rows in models():
        if "poseidon2" in name:
            p = 2130706433 if name.startswith("koalabear") else 2**64 - 2**32 + 1
            yield name, len(labels), p, [{m: c for c, m in row} for row in rows]


def degree(rows):
    return max((len(m) for row in rows for m in row), default=0)


def scope(row):
    return Counter(i for m in row for i in m)


def expand(row, v, powers, p):
    out = defaultdict(int)
    for m, c in row.items():
        e = m.count(v)
        if e == 0:
            out[m] += c
            continue
        rest = tuple(i for i in m if i != v)
        for mon, coeff in powers[e].items():
            out[tuple(sorted(rest + mon))] += c * coeff
    return {m: c % p for m, c in out.items() if c % p}


def sweep(original, n, p, cap, fill):
    rows = original.copy()
    lift = []
    if not cap or degree(rows) > cap:
        return rows, lift
    count = sum(map(len, rows))
    limit = fill * count
    uses = [set() for _ in range(n)]
    counts = list(map(scope, rows))
    for i, variables in enumerate(counts):
        for v in variables:
            uses[v].add(i)
    for v, touched in enumerate(uses):
        choices = [i for i in touched if counts[i][v] == 1 and (v,) in rows[i]]
        if len(choices) != 1:
            continue
        i, = choices
        d = degree([rows[i]])
        if d < 2:
            continue
        # Bound the work before expanding, then test exact fill after merging.
        exponents = Counter()
        high = 0
        for j in touched - {i}:
            for m in rows[j]:
                if v in m:
                    e = m.count(v)
                    exponents[e] += 1
                    high = max(high, len(m) + e * (d - 1))
        r = len(rows[i]) - 1
        if high > cap or sum(k * comb(r+e-1, e) for e, k in exponents.items()) > min(50000, 16 * limit):
            continue
        scale = -pow(rows[i][v,], -1, p)
        h = {m: c * scale % p for m, c in rows[i].items() if m != (v,)}
        powers = {1: h}
        for e in range(2, max(exponents, default=0) + 1):
            powers[e] = expand({(v,) + m: c for m, c in powers[e-1].items()},
                               v, powers, p)
        new = {j: expand(rows[j], v, powers, p) for j in touched - {i}}
        total = count - sum(len(rows[j]) for j in touched) + sum(map(len, new.values()))
        if total > limit:
            continue
        count = total
        lift.append((v, h))
        new[i] = {}
        for j, row in new.items():
            for u in counts[j]:
                uses[u].remove(j)
            rows[j] = row
            counts[j] = scope(row)
            for u in counts[j]:
                uses[u].add(j)
    return [r for r in rows if r], lift


def evaluate(row, point, p):
    return sum(c * prod(point[v] for v in m) for m, c in row.items()) % p


def recover(original, keep, lift, values, p):
    point = dict(zip(keep, values, strict=True))
    for v, h in reversed(lift):
        point[v] = evaluate(h, point, p)
    assert all(evaluate(row, point, p) == 0 for row in original)
    return point


def write(path, rows, keep):
    index = {v: i for i, v in enumerate(keep)}
    with path.open("w") as out:
        for row in rows:
            for m, c in sorted(row.items()):
                print(c, *(index[v] for v in m), file=out)
            print(file=out)


def cases(work):
    for name, n, p, original in inputs(work):
        assert all(0 < c < p for row in original for c in row.values())
        for cap, fill in ARMS:
            start = perf_counter_ns()
            rows, lift = sweep(original, n, p, cap, fill)
            elapsed = perf_counter_ns() - start
            keep = sorted(set(range(n)) - {v for v, _ in lift})
            record = dict(name=name, cap=cap, fill=fill, n=len(keep), terms=sum(map(len, rows)),
                          degree=degree(rows), removed=[v for v, _ in lift], prep_ns=elapsed)
            yield record, rows, original, keep, lift, p
