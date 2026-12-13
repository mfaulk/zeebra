"""Require matching reduced bases and reconcile every call with the traced matrices."""
import sys
from pathlib import Path
from statistics import median

from collect import PANEL

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def arm(trace, timed):
    matrices = trace["matrices"]
    assert not timed["matrices"]
    assert len(trace["calls"]) == 1 and len(timed["calls"]) == 11
    assert trace["digest"] == timed["digest"] and len(trace["digest"]) == 64
    for ns, batches, rows, cols in trace["calls"] + timed["calls"]:
        assert ns > 0 and batches == len(matrices)
        assert rows == max((r for r, c in matrices), default=0)
        assert cols == max((c for r, c in matrices), default=0)
    r, c = max(matrices, default=(0, 0), key=lambda m: m[0] * m[1])
    us = median(call[0] for call in timed["calls"][1:]) / 1000
    return r * c, f"{r} × {c} | {len(matrices)} | {us:.1f}"


def main(path):
    records = list(iter_jsonl(path))
    index = {(r["name"], r["key"], r["trace"]): r for r in records}
    assert len(records) == len(index) == 4 * len(PANEL)
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Fixture | Total largest | Batches | µs | Weighted largest | Batches | µs | Area ratio |")
    print("|" + "---|" * 8)
    for name in PANEL:
        left, right = (index[name, k, True] for k in ("total", "weighted"))
        assert left["digest"] == right["digest"], name
        if name == "unit":
            assert left["matrices"] == right["matrices"]
        a, first = arm(left, index[name, "total", False])
        b, second = arm(right, index[name, "weighted", False])
        ratio = f"{a/b:.3f}×" if b else "—"
        print(f"| {name} | {first} | {second} | {ratio} |")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz")
