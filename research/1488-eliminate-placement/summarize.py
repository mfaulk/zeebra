"""Per row and arm of an ab.sh log: median seconds, cycles and instructions, and the median of the
per-round ratio to the first arm named (seconds and cycles), with its range.

usage: summarize.py LOG.jsonl[.gz] BASE [ARM...]
"""
import gzip
import json
import statistics as st
import sys
from collections import defaultdict


def main(path, base, *arms):
    runs = defaultdict(lambda: defaultdict(dict))
    digests = defaultdict(set)
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as lines:
        for line in lines:
            r = json.loads(line)
            rep = r["reply"]
            assert rep["status"] == "complete", rep
            runs[rep["id"]][r["round"]][r["arm"]] = (
                rep["call_ns"] / 1e9,
                r["perf"]["cycles:u"] / 1e9,
                r["perf"]["instructions:u"] / 1e9,
            )
            digests[rep["id"]].add(rep["basis_sha256"])
    print("| Row | Arm | Call s | Cycles G | Instructions G | Call ÷ base [range] | Cycles ÷ base [range] |")
    print("|---|---|---:|---:|---:|---:|---:|")
    spread = {}
    for rid, rounds in runs.items():
        assert len(digests[rid]) == 1, f"{rid}: arms disagree on the basis"
        names = [base, *(arms or sorted({a for v in rounds.values() for a in v} - {base}))]
        full = [v for v in rounds.values() if all(a in v for a in names)]
        medians = []
        for arm in names:
            col = lambda k: st.median(v[arm][k] for v in full)
            ratio = lambda k: [v[arm][k] / v[base][k] for v in full]
            fmt = lambda xs: f"{st.median(xs):.3f} [{min(xs):.3f}, {max(xs):.3f}]"
            medians.append(st.median(ratio(1)))
            print(f"| `{rid}` | {arm} | {col(0):.3f} | {col(1):.3f} | {col(2):.3f} | "
                  f"{fmt(ratio(0))} | {fmt(ratio(1))} |")
        spread[rid] = max(medians) / min(medians)
    print()
    for rid, s in spread.items():
        print(f"`{rid}`: slowest ÷ fastest arm, median cycles, {s:.3f} ({len(runs[rid])} rounds)")


if __name__ == "__main__":
    main(*sys.argv[1:])
