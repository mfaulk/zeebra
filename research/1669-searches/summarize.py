"""Validate reader parity against the five historical first-sighting counts."""
import argparse
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def summarize(rows):
    historical = (HERE.parent / "1653-table-rounds/counts.md").read_text()
    expected = re.findall(r"^([\w-]+): .*? (\d+) lookups\n  .*?searches (\d+)$",
                          historical, re.MULTILINE)
    expected = list(dict.fromkeys(expected))  # Both historical dispatches use the same traces.
    hashes = dict(line.split(": ", 1) for line in (HERE / "traces.sha256").read_text().splitlines())
    assert len(expected) == len(hashes) == 5
    assert len(rows) == 15 and len({r["binary"] for r in rows}) == 1
    print("| Trace | Rounds | Cached | Scanned | Indexed | Total | Matrix and table digest |")
    print("|---|---:|---:|---:|---:|---:|---|")
    for name, lookups, searches in expected:
        arms = [r for r in rows if r["row"] == name]
        assert [r["workers"] for r in arms] == [0, 1, 8]
        r = arms[0]
        for arm in arms:
            assert arm == dict(r, workers=arm["workers"])
        assert hashes[name].split()[-1] == r["trace"]
        assert r["lookups"] == int(lookups)
        assert r["sightings"] == int(searches) == r["cached"] + r["scans"] + r["indexed"]
        print(f'| {name} | {r["rounds"]} | {r["cached"]} | {r["scans"]} | '
              f'{r["indexed"]} | {searches} | `{r["digest"]}` |')


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    path = parser.parse_args().record
    print("Record SHA-256", sha256_file(path))
    print()
    summarize(list(iter_jsonl(path)))
