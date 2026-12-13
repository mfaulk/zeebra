"""Check each permutation and result before comparing grevlex and conversion."""
import argparse
from pathlib import Path
from statistics import mean
from collect import MODELS, ORDERS
from research_records import iter_jsonl, sha256_file

HERE = Path(__file__).resolve().parent
SIZES = dict(k2=20, k3=21, g2=11, g3=12, m7=7, m8=8, m9=9, air=314, katsura=8, mq=8)


def validate(records):
    assert {r["model"] for r in records} == set(MODELS)
    assert len({r["binary"] for r in records}) == 1
    for model in MODELS:
        group = [r for r in records if r["model"] == model]
        n = SIZES[model]
        natural = list(range(n))
        assert {r["rep"] for r in group} == {0, 1}
        first, second = [[r for r in group if r["rep"] == rep] for rep in range(2)]
        assert [r["sources"] for r in first] == [r["sources"] for r in reversed(second)]
        assert len({tuple(r["sources"]) for r in first}) == len(first)
        for run in (first, second):
            assert sorted(k for r in run for k in r["orders"]) == sorted(ORDERS)
        for a, b in zip(first, reversed(second)):
            assert a["orders"] == b["orders"]
            if "digest" in a and "digest" in b:
                for key in ("digest", "rows", "cols", "dimension", "border", "missing"):
                    assert a.get(key) == b.get(key), (model, key)
        assert len({r["dimension"] for r in group if "dimension" in r}) <= 1
        assert len({r["outcome"] for r in group if "outcome" in r}) <= 1
        for r in group:
            assert sorted(r["sources"]) == natural
            if "import" in r["orders"] or "early" in r["orders"]:
                assert r["sources"] == natural
            if "reverse" in r["orders"]:
                assert r["sources"] == natural[::-1]
            assert r["rss"] > 0 and r["basis_ns"] > 0
            assert ("stop" in r) != ("outcome" in r)
            if "dimension" in r:
                assert 0 <= r["missing"] <= r["border"] <= r["dimension"]
                assert r["conversion_ns"] > 0
            if "outcome" in r:
                assert r["outcome"] in ("point", "none", "unit")
                assert r["extraction_ns"] > 0 and r["digest"]


def complete(r, stage):
    return stage in r and not r.get("stop", "").startswith(stage.split("_")[0] + " ")


def times(pair, *stages):
    if all(complete(r, k) for r in pair for k in stages):
        return mean(sum(r[k] for k in stages) for r in pair) / 1e6
    return None


def status(r):
    if "outcome" in r:
        return r["outcome"]
    return " ".join(r["stop"].split()[:2])


def report(records):
    validate(records)
    print("| Fixture | Orders | F4 ms | Speedup | Largest matrix | Peak MiB | D | Missing / border | FGLM ms | F4 + FGLM ms | Outcome or stop |")
    print("|---|---|---:|---:|---|---:|---:|---:|---:|---:|---|")
    for model in MODELS:
        group = [r for r in records if r["model"] == model]
        ref = times([r for r in group if "import" in r["orders"]], "basis_ns")
        for r in group:
            if r["rep"] != 0:
                continue
            pair = [v for v in group if v["orders"] == r["orders"]]
            basis = times(pair, "basis_ns")
            conversion = times(pair, "conversion_ns")
            total = times(pair, "basis_ns", "conversion_ns")
            matrix = max(pair, key=lambda v: v["rows"] * v["cols"])
            shape = next((v for v in pair if "dimension" in v), None)
            outcomes = ", ".join(dict.fromkeys(map(status, pair)))
            fields = [model, ", ".join(r["orders"]), f"{basis:.4f}" if basis else "—",
                      f"{ref/basis:.3f}" if ref and basis else "—",
                      f'{matrix["rows"]} × {matrix["cols"]}', f'{max(v["rss"] for v in pair)/2**20:.1f}',
                      str(shape["dimension"]) if shape else "—",
                      f'{shape["missing"]} / {shape["border"]}' if shape else "—",
                      f"{conversion:.3f}" if conversion else "—", f"{total:.3f}" if total else "—", outcomes]
            print("| " + " | ".join(fields) + " |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    print("# Grevlex variable orders (#1979)\n")
    print("**Measured at:** `a72b1980`, 2026-12-13. [Definitions](README.md).\n")
    print("Record SHA-256", sha256_file(path))
    print()
    report(list(iter_jsonl(path)))
