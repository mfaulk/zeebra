#!/usr/bin/env python3
"""Summarize the raw record beside this script. Pass a different path for a smoke run."""

import argparse
from statistics import mean
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402
from sweep import ARMS, SOLVE


def validate(records):
    groups = {}
    for rec in records:
        groups.setdefault(rec["name"], []).append(rec)
    assert len(groups) == 26 and set(SOLVE) <= set(groups)
    for name, group in groups.items():
        assert [(r["cap"], r["fill"]) for r in group] == list(ARMS)
        base = group[0]
        for r in group:
            assert r["n"] + len(set(r["removed"])) == base["n"]
            assert len(r["removed"]) == len(set(r["removed"]))
            assert all(0 <= v < base["n"] for v in r["removed"])
            assert 0 < r["terms"] <= r["fill"] * base["terms"]
            assert r["degree"] <= max(base["degree"], r["cap"])
            if not r["removed"]:
                assert (r["degree"], r["terms"]) == (base["degree"], base["terms"])
                assert r.get("system") == base.get("system")
            assert ("runs" in r) == (name in SOLVE)
        if name in SOLVE:
            runs = [run for r in group for run in r["runs"]]
            assert len({run["dimension"] for run in runs if "outcome" in run}) == 1
            assert {run["outcome"] for run in runs if "outcome" in run} == {"point"}
            for r in group:
                assert len(r["runs"]) == 2 and r["roundtrip"]
                assert len(r["system"]) == len(r["binary"]) == 64
                for run in r["runs"]:
                    assert run["rss"] > 0 and run["basis"] > 0
                    assert ("outcome" in run) != ("stop" in run)
                    if "outcome" in run:
                        assert len(run["point"]) == base["n"]
                        assert min(run[k] for k in ("convert", "extract", "verify")) > 0
    return groups


def report(groups):
    print("| Input | Base | 3 | 5 | 7 | 9 | 9 (4×) |")
    print("|---|---|---|---|---|---|---|")
    for name, group in groups.items():
        cells = [f'{r["n"]} / {r["terms"]} / {r["degree"]}' for r in group]
        print("| " + " | ".join([name] + cells) + " |")
    print("\n## Conventional grevlex F4 through point extraction\n")
    print("| Input | Cap | Fill | Prep ms | Basis ms | Conversion | Extract ms | Call ms | Peak MiB | Lift + check ms | Result |")
    print("|---|---|---|---:|---:|---|---:|---:|---:|---:|---|")
    for name in SOLVE:
        for r in groups[name]:
            runs = r["runs"]
            def ms(*keys):
                return f'{mean(sum(x[k] for k in keys) for x in runs)/1e6:.2f}'
            routes = sorted({x.get("route", "—") for x in runs})
            status = sorted({x.get("outcome") or " ".join(x["stop"].split()[:2]) for x in runs})
            ok = status == ["point"]
            cells = [name, str(r["cap"] or "base"), str(r["fill"]), f'{r["prep_ns"]/1e6:.2f}',
                     ms("basis"), ", ".join(routes) + (" " + ms("convert") if ok else ""),
                     ms("extract") if ok else "—", ms("basis", "convert", "extract") if ok else "—",
                     f'{max(x["rss"] for x in runs)/2**20:.1f}', ms("verify") if ok else "—",
                     ", ".join(status)]
            print("| " + " | ".join(cells) + " |")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    data = validate(list(iter_jsonl(path)))
    print("# Auxiliary substitution (#1975)\n")
    print("**Measured at:** `a874b219`, 2026-12-13. [Protocol](README.md).\n")
    print("Record SHA-256", sha256_file(path))
    print("\nCells give variables / terms / maximum degree. A cap below input degree leaves the input unchanged.\n")
    report(data)
