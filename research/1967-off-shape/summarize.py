#!/usr/bin/env python3
"""Summarize the raw record beside this script. Pass a different path for a smoke run."""

import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    records = list(iter_jsonl(args.record))
    census = {r["census"]: r for r in records if "census" in r}
    trials = {r["row"]: r for r in records if "row" in r}
    names = {f"{kind}-4-{d}" for d in (2, 3, 4, 5, 6, 10) for kind in ("wdns", "wdnr")}
    if (set(trials) != names | {"powers"} or set(census) != names | {"powers", "cyclic-7", "wd-4-8"}
            or len(records) != len(trials) + len(census)):
        sys.exit("Missing, extra or duplicate rows")

    # Require a single historical answer for each large control across all engines.
    for name in ("wdns-4-10", "wdnr-4-10"):
        answers = {r["basis_m33"]
                   for path in (HERE.parent / "1039-wiedemann-lex").glob("records-*.jsonl.gz")
                   for r in iter_jsonl(path) if r["row"] == name and r["basis_m33"]}
        trial = trials[name]
        if answers != {trial["basis_m33"]}:
            sys.exit(f"{name} disagrees with #1039 or missing reference")
        if (trial["core"], trial["route"], trial["operators"], trial["span_cells"]) != (10000, "Wiedemann", 1, 0):
            sys.exit(f"Unexpected conversion for {name}")

    print("row D all last largest 2D*all N*D*largest core")
    for name, row in census.items():
        cells, d = row["cells"], row["dimension"]
        print(name, d, sum(cells), cells[-1], max(cells), 2*d*sum(cells),
              len(cells)*d*max(cells), trials.get(name, {}).get("core", "-"))
    print(f"SHA-256: {sha256_file(args.record)}")


if __name__ == "__main__":
    main()
