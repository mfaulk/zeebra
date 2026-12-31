"""Render the coverage table from galois-compatibility.json; --check verifies it is current."""

import argparse
import json
from pathlib import Path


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
        "| ID | Area | galois operation | Status | Current Zeebra behavior | Migration |",
        "|---|---|---|---|---|---|",
    ]
    for row in rows:
        cells = [row[key] for key in ("id", "area", "galois", "status", "zeebra", "migration")]
        assert all("\n" not in cell for cell in cells)
        lines.append("| " + " | ".join(cell.replace("|", "\\|") for cell in cells) + " |")
    lines.extend(["", "Status counts: " + ", ".join(
        f"{status} {sum(row['status'] == status for row in rows)}"
        for status in data["statuses"]
    ) + "."])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if the committed table is stale")
    args = parser.parse_args()
    data = json.loads(INVENTORY.read_text())
    assert data["schema_version"] == 1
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
