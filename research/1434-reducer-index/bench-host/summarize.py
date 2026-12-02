"""Paired summary of an ab2.sh log: per row, median seconds per arm and the median paired ratio."""
import gzip
import json
import statistics as st
import sys
from collections import defaultdict


def main(path, base, new):
    rows = defaultdict(lambda: defaultdict(dict))
    sym = defaultdict(lambda: defaultdict(list))
    digests = defaultdict(set)
    counts = defaultdict(set)
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as lines:
        for line in lines:
            r = json.loads(line)
            rep = r["reply"]
            assert rep["status"] == "complete", rep
            rows[rep["id"]][r["round"]][r["arm"]] = rep["call_ns"] / 1e9
            digests[rep["id"]].add(rep["basis_sha256"])
            counters = rep.get("counters") or {}
            counts[rep["id"]].add(json.dumps({k: v for k, v in counters.items() if not k.endswith("_ns")}, sort_keys=True))
            ns = counters.get("symbolic_ns")
            if ns:
                sym[rep["id"]][r["arm"]].append(ns / 1e9)
    print(f"| Row | {base} s | {new} s | Ratio [range] | Symbolic s, {base} → {new} | Digests | Count sets |")
    print("|---|---:|---:|---:|---:|---:|---:|")
    for rid, rounds in rows.items():
        pairs = [(v[base], v[new]) for v in rounds.values() if len(v) == 2]
        ratios = [n / o for o, n in pairs]
        s = sym[rid]
        stage = f"{st.median(s[base]):.3f} → {st.median(s[new]):.3f}" if s else "n/a"
        print(
            f"| `{rid}` | {st.median(o for o, _ in pairs):.3f} | {st.median(n for _, n in pairs):.3f} | "
            f"{st.median(ratios):.3f} [{min(ratios):.3f}, {max(ratios):.3f}] | {stage} | {len(digests[rid])} | {len(counts[rid])} |"
        )


if __name__ == "__main__":
    main(*sys.argv[1:4])
