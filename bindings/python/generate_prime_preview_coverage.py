"""Summarize a Python wheel's JUnit test results as preview coverage.

Run pytest with --junitxml first. This report counts executed tests; it does not
infer full galois compatibility from a passing test file.
"""

import argparse
from collections import defaultdict
from pathlib import Path
import xml.etree.ElementTree as ET


AREAS = {
    "test_numpy_buffer": "Buffer bridge",
    "test_field_array_construction": "Array construction",
    "test_field_array_views": "Array views and assignment",
    "test_field_array_arithmetic": "Array arithmetic",
    "test_field_array_reductions": "Array reductions",
    "test_field_array_linalg": "Exact linear algebra",
    "test_field_array_subspaces": "Subspaces",
    "test_poly_construction": "Polynomial construction",
    "test_poly_arrays": "Polynomial arrays",
    "test_field_array_rings": "Multivariate rings",
    "test_galois_contract": "galois contract",
    "test_import_without_galois": "Optional dependencies",
    "test_zeebra": "Existing Python API",
    "test_algebra": "Existing Python API",
    "test_rings": "Existing Python API",
}


def render(xml_path):
    root = ET.parse(xml_path).getroot()
    counts = defaultdict(lambda: [0, 0, 0])
    for case in root.iter("testcase"):
        module = case.get("classname", "").split(".")[-1]
        area = AREAS.get(module, module)
        index = 2 if case.find("failure") is not None or case.find("error") is not None else (
            1 if case.find("skipped") is not None else 0)
        counts[area][index] += 1
    if not counts:
        raise ValueError("JUnit XML has no test cases")
    lines = [
        "<!-- Generated from pytest JUnit XML by generate_prime_preview_coverage.py. -->",
        "| Tested area | Passed | Skipped | Failed |",
        "|---|---:|---:|---:|",
    ]
    for area, values in sorted(counts.items()):
        lines.append(f"| {area} | {values[0]} | {values[1]} | {values[2]} |")
    totals = [sum(row[index] for row in counts.values()) for index in range(3)]
    lines.append(f"| **Total** | **{totals[0]}** | **{totals[1]}** | **{totals[2]}** |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("junit", type=Path)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    report = render(args.junit)
    if args.output:
        args.output.write_text(report)
    else:
        print(report, end="")


if __name__ == "__main__":
    main()
