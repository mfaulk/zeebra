"""Validate and summarize a complete setup run."""
import argparse
import sys
from pathlib import Path
from statistics import mean

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402

STAGES = "start columns convert allocate metadata pivots policy pack".split()


def validate(rows):
    for mode in ("alloc", "probe"):
        assert len({r["binary"] for r in rows if (r["mode"] == "alloc") == (mode == "alloc")}) == 1
    assert len(rows) == 24
    for name in ("mq12", "k13", "mq14"):
        group = [r for r in rows if r["row"] == name]
        assert len({(r["input"], r["basis"]) for r in group}) == 1
        assert [(r["workers"], r["mode"]) for r in group] == [
            (8, "check"), (8, "alloc"), (8, "base"), (8, "team"),
            (8, "team"), (8, "base"), (1, "base"), (1, "team")]
        for key in ("parallel_targets", "parallel_pack"):
            assert any(b[key] for b in group[0]["batches"])
        for r in group:
            batches = r["batches"]
            assert batches and r["wall"] >= r["setup"] > 0 and r["rss"] > 0
            assert sum(b[k] for b in batches for k in STAGES) == r["setup"]
            assert len(r["allocator"]) == (len(batches) if r["mode"] == "alloc" else 0)
            assert sum(r["allocator"]) <= r["setup"]
            if r["workers"] == 1 or r["mode"] in ("base", "alloc"):
                assert not any(b["parallel_targets"] or b["parallel_pack"] for b in batches)
            else:
                for k in ("parallel_targets", "parallel_pack"):
                    assert [b[k] for b in batches] == [b[k] for b in group[0]["batches"]]
            for k in ("entries", "targets", "reducers", "lane"):
                assert [b[k] for b in batches] == [b[k] for b in group[0 if r["workers"] == 8 else 6]["batches"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    rows = list(iter_jsonl(args.record))
    validate(rows)
    print("# Elimination setup attempts (#1958)\n")
    print("**Measured at:** `70e0647807aad1f8ccef9e962ff792fac32962a2`, 2026-12-13.")
    print("See [units and method](README.md).\n")
    print("SHA-256", sha256_file(args.record))
    print()
    print("| Row | Workers | Mode | Wall s | Setup ms |", " | ".join(STAGES),
          "| Allocator ms | Peak MiB | Target jobs | Pack jobs |")
    print("|---" * (9 + len(STAGES)) + "|")
    for r in rows:
        def total(k):
            return sum(b[k] for b in r["batches"])
        times = " | ".join(f"{total(k)/1e6:.2f}" for k in STAGES)
        alloc = f'{sum(r["allocator"])/1e6:.2f}' if r["allocator"] else "—"
        print(f'| {r["row"]} | {r["workers"]} | {r["mode"]} | {r["wall"]/1e9:.3f} | '
              f'{r["setup"]/1e6:.2f} | {times} | {alloc} | {r["rss"]/2**20:.1f} | '
              f'{total("parallel_targets")} | {total("parallel_pack")} |')
    print("\n| Row | Workers | Wall speedup | Setup speedup | Peak ratio |")
    print("|---|---|---|---|---|")
    for name in ("mq12", "k13", "mq14"):
        for workers in (1, 8):
            group = [r for r in rows if r["row"] == name and r["workers"] == workers]
            def values(mode, key):
                return [r[key] for r in group if r["mode"] == mode]
            def speedup(key):
                return mean(values("base", key)) / mean(values("team", key))
            peak = max(values("team", "rss")) / max(values("base", "rss"))
            print(f'| {name} | {workers} | {speedup("wall"):.3f} | {speedup("setup"):.3f} | {peak:.3f} |')


if __name__ == "__main__":
    main()
