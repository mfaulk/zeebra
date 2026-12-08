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
    rows = sum(1 for _ in iter_jsonl(args.record))
    print(f"Rows: {rows}")
    print(f"SHA-256: {sha256_file(args.record)}")


if __name__ == "__main__":
    main()
