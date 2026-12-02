#!/usr/bin/env python3
"""Compares counts-4af48b1e.jsonl.gz (counts.sh on the bench host) with the laptop's base arm in
../counts.jsonl.gz: the basis digest and every statistic both builds report must be equal, and the
entries examined per reducer lookup are printed for both."""
import gzip
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def lines(path):
    with gzip.open(path, "rt") as f:
        return [json.loads(line) for line in f]


base = {r["row"]: r for r in lines(HERE.parent / "counts.jsonl.gz") if r["arm"] == "base"}
print("| Row | Lookups | Examined per lookup, scan | Lead index | Fewer |")
print("|---|---:|---:|---:|---:|")
for r in lines(HERE / "counts-4af48b1e.jsonl.gz"):
    b = base[r["row"]]
    assert r["basis_m33"] == b["basis_m33"], r["row"]
    assert r["reducer_lookups"] == b["reducer_lookups"], r["row"]
    shared = set(r["statistics"]) & set(b["statistics"])
    assert len(shared) >= 40, sorted(shared)
    differ = sorted(k for k in shared if r["statistics"][k] != b["statistics"][k])
    assert not differ, (r["row"], differ)
    per_b = b["reducer_scanned"] / b["reducer_lookups"]
    per_r = r["reducer_scanned"] / r["reducer_lookups"]
    print(f"| {r['row']} | {r['reducer_lookups']:,} | {per_b:,.1f} | {per_r:.1f} | {per_b / per_r:.1f}× |")
