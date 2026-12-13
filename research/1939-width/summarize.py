#!/usr/bin/env python3
"""Summarize the raw record beside this script. Pass a different path for a smoke run."""

import argparse
import sys
import re
from collect import ROWS, WIDTHS
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    rows = list(iter_jsonl(args.record))
    by_id = {r["id"]: r for r in rows}
    if len(rows) != len(ROWS) or set(by_id) != set(ROWS):
        sys.exit("Missing, duplicate or unexpected row")
    # Independent historical answers for the intersection with #1935.
    for old in iter_jsonl(HERE.parent / "1935-f4-remainder-clocks/staged.jsonl.gz"):
        reply = old["reply"]
        row = by_id[reply["id"]]
        if any(row[key] != reply[key] for key in ("digest", "basis_sha256")):
            sys.exit(f"Disagrees with #1935 on {row['id']}")
    print("row N exponent support degree dense32 dense8 sparse")
    for row in rows:
        if row["basis_sha256"] != row["reference"] or not re.fullmatch("[0-9a-f]{64}", row["reference"]):
            sys.exit(f"Control mismatch on {row['id']}")
        n = row["n"]
        widths = [row[key] for key in WIDTHS]
        for exponent, support, degree in widths:
            if not (0 < support <= n and max(exponent, support) <= degree <= exponent * support):
                sys.exit(f"Invalid width on {row['id']}")
        exponent, support, degree = map(max, zip(*widths))
        # Payload only. Sparse records use a four-byte header and four bytes per slot.
        fits = exponent < 256 and degree < 256
        print(row["id"], n, exponent, support, degree, 4*n, n+1 if fits else "-",
              4+4*support if fits and n <= 65536 else "-")
    print(f"SHA-256: {sha256_file(args.record)}")


if __name__ == "__main__":
    main()
