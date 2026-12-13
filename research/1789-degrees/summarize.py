#!/usr/bin/env python3
"""Summarize the raw record beside this script. Pass a different path for a smoke run."""

import argparse
import json
import sys
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402
from collect import smoke


def compressed(n, dimension):
    """Fill degrees in order, supposing evaluation has maximal rank."""
    h = []
    while dimension:
        d = len(h)
        h.append(min(dimension, comb(n+d-1, d)))
        dimension -= h[-1]
    return h


def semiregular(n, m, degree):
    """First nonpositive coefficient of (1-t^degree)^m / (1-t)^n."""
    assert m >= n > 0 and degree > 0
    for d in range(n*(degree-1)+2):
        if sum((-1)**j * comb(m, j) * comb(n+d-degree*j-1, n-1)
               for j in range(min(m, d//degree)+1)) <= 0:
            return d
    raise AssertionError("no truncation")


def metrics(r, engine):
    batches = [(d, a, b) for d, a, b in r[engine] if a and b]
    _, rows, cols = max(batches, key=lambda t: t[1]*t[2])
    return max(d for d, _, _ in batches), rows, cols


def validate(records):
    original = list(map(json.loads, (HERE.parent / "1789-minrank/smoke.jsonl").read_text().splitlines()[1:]))
    prior = {r["id"]: r for r in original}
    assert set(prior) == set(smoke.ROWS)
    expected = [name.replace("-s1@", f"-s{seed}@") for seed in (1, 2) for name in smoke.ROWS]
    assert [r["id"] for r in records] == expected
    binaries = {}
    for r in records:
        name = r["id"]
        n = r["variables"]
        assert binaries.setdefault(n, r["binary"]) == r["binary"]
        assert len(r["binary"]) == len(r["digest"]) == len(r["input"]) == 64
        assert r["hilbert"][0] == 1 and all(c > 0 for c in r["hilbert"])
        assert r["singular"]["dimension"] == 0
        assert sum(r["hilbert"]) == r["singular"]["vdim"]
        assert r["dimension"] == smoke.predicted_vdim(name)
        assert r["msolve"]["basis_size"] == r["singular"]["basis_size"]
        for ref in ("msolve", "singular"):
            assert r[ref]["reduced_basis_digest"] == r["digest"]
        if name in prior:
            old = prior[name]
            assert old["normalized_input_digest"] == r["input"]
            for ref in old["references"].values():
                assert ref["reduced_basis_digest"] == r["digest"]
        for engine in ("f4", "sig"):
            assert all(min(t) >= 0 for t in r[engine])
            assert min(metrics(r, engine)) > 0


def report(records):
    validate(records)
    print("| Seed 1 at GF(31) | D | Compressed H | Observed H | Semi | Basis | Pair | F4 | Sig |")
    print("|---|---:|---|---|---:|---:|---:|---|---|")
    refs = {}
    for r in records:
        if r["id"].endswith("-s1@gf31"):
            key = r["id"].split("-s1@")[0]
            refs[key] = r
            n = r["variables"]
            h = compressed(n, r["dimension"])
            semi = semiregular(n, r["equations"], r["degree"])
            print(f'| {key[8:]} | {r["dimension"]} | {h} | {r["hilbert"]} | {semi} | '
                  f'{r["basis_degree"]} | {r["pair"]} | {cell(r, "f4")} | {cell(r, "sig")} |')
    print("\n## Model checks across both seeds\n")
    semi = [semiregular(r["variables"], r["equations"], r["degree"]) for r in records]
    matches = sum(compressed(r["variables"], r["dimension"]) == r["hilbert"] for r in records)
    print(f"Compressed H matches {matches}/{len(records)} staircases.\n")
    for key, getter in [("first empty degree", lambda r: len(r["hilbert"])),
                        ("F4 column degree", lambda r: metrics(r, "f4")[0]),
                        ("signature batch degree", lambda r: metrics(r, "sig")[0])]:
        hits = sum(d == getter(r) for d, r in zip(semi, records))
        print(f"- Semi matches {key} on {hits}/{len(records)} rows.")
    print("\n## Seed 2 predictions from seed 1 at GF(31)\n")
    test = [r for r in records if "-s2@" in r["id"]]
    print("| Engine | Max degree matches | Peak shape matches | Largest area factor |")
    print("|---|---:|---:|---:|")
    for engine in ("f4", "sig"):
        degrees = shapes = 0
        factor = 1
        for r in test:
            ref = refs[r["id"].split("-s2@")[0]]
            d, a, b = metrics(ref, engine)
            e, x, y = metrics(r, engine)
            degrees += d == e
            shapes += (a, b) == (x, y)
            factor = max(factor, a*b/(x*y), x*y/(a*b))
        print(f"| {engine} | {degrees}/{len(test)} | {shapes}/{len(test)} | {factor:.3f} |")
    print("\n## All rows\n")
    print("| Input | H | Basis | Pair | F4 | Sig |")
    print("|---|---|---:|---:|---|---|")
    for r in records:
        print(f'| {r["id"]} | {r["hilbert"]} | {r["basis_degree"]} | {r["pair"]} | '
              f'{cell(r, "f4")} | {cell(r, "sig")} |')


def cell(r, engine):
    degree, rows, cols = metrics(r, engine)
    return f"{degree} · {rows} × {cols}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    print("# MinRank degree and matrix counts (#1789)\n")
    print("**Measured at:** `62953e1d`, 2026-12-13. [Definitions](README.md).\n")
    print("Record SHA-256", sha256_file(path))
    print("\nEngine cells give maximum degree · largest matrix by area. The maxima can occur in different batches.\n")
    report(list(iter_jsonl(path)))
