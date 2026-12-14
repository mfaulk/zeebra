#!/usr/bin/env python3
"""Check the archived digests and batch accounting, then report per-row shares."""
import argparse
from collections import Counter
from pathlib import Path
import sys

from collect import ROWS

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def counts(row, scope):
    totals = Counter()
    retained = 0
    for i, batch in enumerate(row["reuse"]):
        b = batch[scope]
        calls, hits = b["calls"], b["hits"]
        distinct, old = b["distinct"], b["old"]
        if not (0 <= old <= min(retained, distinct) and 0 <= hits <= calls and
                old <= hits and distinct - old <= calls - hits and
                bool(old) == bool(hits) and bool(distinct - old) == bool(calls - hits) and
                b["retained"] == retained + distinct - old and b["bytes"] == 4 * row["n"] * calls):
            raise ValueError(f"{row['id']} batch {i + 1}: invalid {scope} counts")
        retained = b["retained"]
        totals.update(b)
    totals["retained"] = retained
    if not totals["calls"]:
        raise ValueError(f"{row['id']}: no {scope} hashes")
    return totals


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    records = list(iter_jsonl(path))
    reference = {r["id"]: r for r in iter_jsonl(HERE.parent / "1939-width/runs.jsonl.gz")}
    if len(records) != len(ROWS) or {r["id"] for r in records} != set(ROWS):
        sys.exit("Missing, duplicate or unexpected fixture")
    print("Row | Scope | Batches | Calls | Bytes | Hits | Hit % | Distinct | Old | Old % | Retained")
    passed = True
    for r in records:
        name = r["id"]
        if any(r[k] != reference[name][k] for k in ("n", "digest", "basis_sha256")):
            sys.exit(f"{name} disagrees with #1939")
        for b in r["reuse"]:
            if any(b["symbolic"][k] > b["all"][k] for k in ("hits", "calls", "distinct", "old", "retained")):
                sys.exit(f"{name}: symbolic count exceeds batch count")
        for scope in ("all", "symbolic"):
            t = counts(r, scope)
            print(name, scope, len(r["reuse"]), t["calls"], t["bytes"], t["hits"],
                  f"{100*t['hits']/t['calls']:.2f}", t["distinct"], t["old"],
                  f"{100*t['old']/t['distinct']:.2f}", t["retained"], sep=" | ")
            if scope == "all" and name.startswith("poseidon2"):
                passed &= 2*t["hits"] > t["calls"]
    print("Enter prototype:", passed)
    print("SHA-256:", sha256_file(path))


if __name__ == "__main__":
    main()
