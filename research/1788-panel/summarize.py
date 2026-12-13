#!/usr/bin/env python3
"""Summarize the raw record beside this script. Pass a different path for a smoke run."""

import argparse
import json
import re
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
    grid = json.loads((HERE / "inputs.json").read_text())
    by_id = {row["id"]: row for row in grid}
    expected = {row["id"] for row in grid if row["tier"] == "smoke"}
    if len(grid) != 38 or len(by_id) != 38 or len(expected) != 10:
        sys.exit("Unexpected panel size or duplicate input")
    for row in iter_jsonl(args.record):
        name, basis = row["id"], row["basis"]
        if name not in expected:
            sys.exit(f"Duplicate or unexpected smoke row {name}")
        expected.remove(name)
        if row["input"] != by_id[name]["identity"]["normalized_input_digest"]:
            sys.exit(f"Wrong input for {name}")
        if (set(basis) != {"zeebra", "msolve", "grobx"} or len(set(basis.values())) != 1
                or not re.fullmatch("[0-9a-f]{64}", basis["zeebra"] or "")):
            sys.exit(f"Missing or mismatched basis for {name}")
    if expected:
        sys.exit(f"Missing smoke rows {sorted(expected)}")
    print("All 10 smoke rows agree across 3 engines.")
    for n in (18, 20, 22):
        for field in ("gf31", "m31"):
            supports = {by_id[f"mq-dense-{n}-s{s}@{field}"]["support"] for s in (n, 178800 + n)}
            print(f"MQ-{n} {field} distinct supports = {len(supports)}")
    print(f"SHA-256: {sha256_file(args.record)}")


if __name__ == "__main__":
    main()
