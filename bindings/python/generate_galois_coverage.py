"""Render the coverage table from galois-compatibility.json; --check verifies it is current."""

import argparse
import json
from pathlib import Path
import xml.etree.ElementTree as ET


HERE = Path(__file__).resolve().parent
INVENTORY = HERE / "galois-compatibility.json"
REPORT = HERE.parent.parent / "docs/guide/galois-compatibility.md"
START = "<!-- coverage-table:start -->"
END = "<!-- coverage-table:end -->"


def render(data):
    rows = data["operations"]
    ids = [row["id"] for row in rows]
    assert len(ids) == len(set(ids)), "duplicate compatibility test ID"
    assert all(row["status"] in data["statuses"] for row in rows)
    lines = [
        f"Reference: `galois=={data['reference']['version']}`. Total: {len(rows)} operations.",
        "",
        "| ID | Area | galois operation | Status | Current Zeebra behavior | Migration | Passing test |",
        "|---|---|---|---|---|---|---|",
    ]
    for row in rows:
        cells = [row[key] for key in ("id", "area", "galois", "status", "zeebra", "migration")]
        assert all("\n" not in cell for cell in cells)
        evidence = ", ".join(
            f"[{item.split('::')[1]}](../../{item.split('::')[0]})"
            for item in row.get("tests", [])
        ) or "—"
        lines.append("| " + " | ".join(cell.replace("|", "\\|") for cell in cells)
                     + " | " + evidence + " |")
    lines.extend(["", "Status counts: " + ", ".join(
        f"{status} {sum(row['status'] == status for row in rows)}"
        for status in data["statuses"]
    ) + "."])
    return "\n".join(lines)


def verify_tests(data, junit):
    """Require every supported row to cite executed passing tests in the wheel run."""
    cases = list(ET.parse(junit).getroot().iter("testcase"))
    for row in data["operations"]:
        tests = row.get("tests", [])
        if row["status"] == "supported" and not tests:
            raise ValueError(f"supported row {row['id']} has no test evidence")
        for nodeid in tests:
            file, function = nodeid.split("::", 1)
            if not (HERE.parent.parent / file).is_file():
                raise ValueError(f"test source for {row['id']} is missing: {file}")
            matches = [case for case in cases
                       if case.get("classname", "").split(".")[-1] == Path(file).stem
                       and case.get("name", "").split("[")[0] == function]
            if not matches or any(case.find(kind) is not None for case in matches
                                  for kind in ("failure", "error", "skipped")):
                raise ValueError(f"test evidence for {row['id']} did not pass: {nodeid}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the committed table is stale")
    parser.add_argument("--junit", type=Path, help="verify evidence against installed-wheel tests")
    args = parser.parse_args()
    data = json.loads(INVENTORY.read_text())
    assert data["schema_version"] == 1
    if args.junit:
        verify_tests(data, args.junit)
    elif any(row["status"] == "supported" and not row.get("tests")
             for row in data["operations"]):
        parser.error("every supported row needs test evidence")
    report = REPORT.read_text()
    head, marker, tail = report.partition(START)
    assert marker and END in tail, "coverage table markers are missing"
    _, _, suffix = tail.partition(END)
    updated = head + START + "\n" + render(data) + "\n" + END + suffix
    if args.check:
        if updated != report:
            parser.error("coverage table is stale; run generate_galois_coverage.py")
    else:
        REPORT.write_text(updated)


if __name__ == "__main__":
    main()
