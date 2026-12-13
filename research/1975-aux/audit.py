"""Reproduce all projections and check every stored witness without running F4."""
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from summarize import HERE, iter_jsonl, sha256_file, validate
from sweep import cases, evaluate, recover, write


def audit(work, records):
    groups = validate(records)
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "input"
        for rec, (fresh, rows, original, keep, lift, p) in zip(records, cases(work), strict=True):
            for key in ("name", "cap", "fill", "n", "degree", "terms", "removed"):
                assert fresh[key] == rec[key], (rec["name"], key)
            if "runs" not in rec:
                continue
            write(path, rows, keep)
            assert sha256_file(path) == rec["system"]
            base = groups[rec["name"]][0]
            for run in base["runs"] + rec["runs"]:
                if "point" in run:
                    point = run["point"]
                    assert all(0 <= x < p for x in point)
                    assert all(evaluate(row, point, p) == 0 for row in rows)
                    full = recover(original, keep, lift, [point[v] for v in keep], p)
                    assert full == dict(enumerate(point))


if __name__ == "__main__":
    audit(Path(sys.argv[1]), list(iter_jsonl(HERE / "runs.jsonl.gz")))
