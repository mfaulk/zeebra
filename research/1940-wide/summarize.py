"""Check repeatability and report cumulative work through the column stop."""
import sys
from pathlib import Path
from statistics import median

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file


def times(run):
    stages = run["time"].copy()
    stages["other"] = stages["wall"] - sum(v for k, v in stages.items() if k != "wall")
    for key in ("intern", "lookup", "ordering"):
        stages[key] = sum(b["clock"][key] for b in run["batches"].values())
    return stages


def summarize(path):
    runs = list(iter_jsonl(path))
    assert [r["details"] for r in runs] == [True, False, False, False]
    first = runs[0]
    batches = first["batches"]
    p = first["pairs"]
    assert list(batches) == ["1", "2", "3", "4"]
    assert p["visited"] == p["singular"] + p["created"]
    assert p["created"] == p["product"] + p["koszul"] + p["pushed"]
    assert p["zero"] == 0
    m = batches["4"]["memory"]
    # Selection also sees the 314 inputs. Promoted reducers bypass the queue.
    selected = p["pushed"] + 314 - m["pending"] - p["rewrite"] - p["duplicate"]
    assert p["targets"] - selected == 2
    for run in runs:
        assert run["stop"] == "Budget(TooManyColumns { limit: 50000 })"
        assert run["pairs"] == p and run["batches"].keys() == batches.keys()
        for k, b in run["batches"].items():
            assert b["memory"] == batches[k]["memory"]
            q = b["query"]
            assert q["total"] == q["cached"] + q["scan"] + q["indexed"]
            assert 0 <= q["blind"] <= q["high"] <= q["total"]
            assert (q["total"] > 50000) == (k == "4")
            for key in q.keys() - {"high", "blind"}:
                assert q[key] == batches[k]["query"][key]
    print("**Measured at:** Zeebra `0ac54f2b`, Apple M4 Pro, one worker. [Protocol](README.md).\n")
    print(f"SHA-256 of {path.name} is `{sha256_file(path)}`.\n")
    print("| Batch | Queries | High | Blind | Cached | Scan | Trie | Nodes | Children |")
    print("|" + "---|" * 9)
    queries = [b["query"] for b in batches.values()]
    for label, rows in [*[(k, [b["query"]]) for k, b in batches.items()], ("All", queries)]:
        counts = [sum(q[key] for q in rows) for key in
                  ("total", "high", "blind", "cached", "scan", "indexed", "entered", "visited")]
        print(f"| {label} | " + " | ".join(f"{n:,}" for n in counts) + " |")
    print("\n| Stage (s) | Run 1 | Run 2 | Run 3 | Median |\n|---|---|---|---|---|")
    trials = [times(r) for r in runs[1:]]
    for key in trials[0]:
        values = [t[key] / 1e9 for t in trials]
        print(f"| {key} | " + " | ".join(f"{x:.4f}" for x in values + [median(values)]) + " |")
    print("\nThe last three rows are inside symbolic.\n")
    print("| Final allocation | Bytes |\n|---|---|")
    sizes = {k: v for k, v in m.items() if k not in ("entries", "basis", "row_count", "pending")}
    for key, size in sorted(sizes.items(), key=lambda item: -item[1]):
        print(f"| {key} | {size:,} |")
    print(f"| Total | {sum(sizes.values()):,} |")
    print("\n| Pair counter | Count |\n|---|---|")
    for key, count in p.items():
        print(f"| {key} | {count:,} |")


if __name__ == "__main__":
    summarize(Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "runs.jsonl.gz")
