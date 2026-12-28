#!/usr/bin/env python3
"""Median, min and max of each crossover ratio over the rounds in a sweep directory.

usage: summarize.py <dir>   (the files sweep.sh writes: <sweep>-<field>-r<round>.md)
Prints one table per sweep: degree by field, `median [min-max]` of classical / half-GCD.
"""
import re
import statistics
import sys
from collections import defaultdict
from pathlib import Path

COLUMN = {"gcd": 4, "resultant": 4, "bezout": [2, 3]}  # 1-based cell index of the ratio


def cells(line):
    return [c.strip() for c in line.strip().strip("|").split("|")]


def main(directory):
    data = defaultdict(list)  # (sweep, column, field, degree) -> ratios
    for path in sorted(Path(directory).glob("*-r*.md")):
        match = re.fullmatch(r"(gcd|resultant|bezout)-(\w+)-r\d+\.md", path.name)
        if not match:
            continue
        sweep, field = match.groups()
        columns = COLUMN[sweep] if isinstance(COLUMN[sweep], list) else [COLUMN[sweep]]
        for line in path.read_text().splitlines():
            row = cells(line)
            if not row or not row[0].isdigit():
                continue
            for column in columns:
                data[(sweep, column, field, int(row[0]))].append(float(row[column - 1]))
    names = {("gcd", 4): "gcd", ("resultant", 4): "resultant", ("bezout", 2): "xgcd",
             ("bezout", 3): "partial_bezout"}
    fields = ["koalabear", "goldilocks", "bn254"]
    for (sweep, column), name in names.items():
        degrees = sorted({k[3] for k in data if k[:2] == (sweep, column)})
        if not degrees:
            continue
        print(f"\n## {name}: classical / half-GCD, median [min-max] over rounds\n")
        print("| n | " + " | ".join(fields) + " |")
        print("|--:|" + "--:|" * len(fields))
        for degree in degrees:
            row = []
            for field in fields:
                values = data.get((sweep, column, field, degree))
                row.append(
                    f"{statistics.median(values):.3f} [{min(values):.2f}-{max(values):.2f}]"
                    if values else ""
                )
            print(f"| {degree} | " + " | ".join(row) + " |")


if __name__ == "__main__":
    main(sys.argv[1])
