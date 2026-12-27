#!/usr/bin/env python3
"""Summarize the #2428 sweep records into the tables the note quotes.

    python3 research/2428-primitive-axes/summarize.py research/2428-primitive-axes/records

Reads every `<set>.jsonl.gz` (or `.jsonl`) in the directory, one line per (row, arm) as
`tools/external/univariate-primitives-compare.sh` writes them, and prints Markdown: the ratio of
each structure to dense, the worker-scaling ratios, and Zeebra's allocation and RSS figures beside
the comparands' RSS growth.
"""
import gzip
import json
import sys
from collections import defaultdict
from pathlib import Path


def load(directory):
    rows = []
    for path in sorted(Path(directory).iterdir()):
        if path.name.endswith(".jsonl.gz"):
            opener = gzip.open
        elif path.name.endswith(".jsonl"):
            opener = open
        else:
            continue
        with opener(path, "rt") as handle:
            for line in handle:
                record = json.loads(line)
                record["set"] = path.name.split(".")[0]
                rows.append(record)
    return rows


def index(rows):
    """(set, field, structure, primitive, n, threads) -> {arm: record}"""
    table = defaultdict(dict)
    for r in rows:
        key = (r["set"], r["field"], r["structure"], r["primitive"], r["n"], r["threads"])
        table[key][r["arm"]] = r
    return table


def ratio(arms, other):
    if other not in arms or "zeebra" not in arms:
        return None
    return arms["zeebra"]["time_ns"] / arms[other]["time_ns"]


def fmt(x, digits=2):
    return "—" if x is None else f"{x:.{digits}f}"


def structure_table(table):
    print("## Zeebra ÷ FLINT by structure (structure and planted sets)\n")
    print("| field | primitive | n | structure | Zeebra ms | Z÷FLINT | Z÷NTL | Z÷FLINT, dense |")
    print("|---|---|--:|---|--:|--:|--:|--:|")
    dense = {}
    for (s, f, st, p, n, t), arms in table.items():
        if s == "structure" and st == "dense":
            dense[(f, p, n)] = ratio(arms, "flint")
    for key in sorted(k for k in table if k[0] in ("structure", "planted")):
        s, f, st, p, n, t = key
        if st == "dense":
            continue
        arms = table[key]
        z = arms["zeebra"]["time_ns"] / 1e6
        print(
            f"| {f} | {p} | {n} | {st} | {z:.3f} | {fmt(ratio(arms, 'flint'))} | "
            f"{fmt(ratio(arms, 'ntl'))} | {fmt(dense.get((f, p, n)))} |"
        )
    print()


def worker_table(table):
    print("## Worker scaling: time at k threads ÷ time at 1 (workers and ntt sets)\n")
    print("| field | primitive | n | arm | 2 | 4 | 8 | Z÷FLINT at 1 | at 8 |")
    print("|---|---|--:|---|--:|--:|--:|--:|--:|")
    groups = defaultdict(dict)
    for (s, f, st, p, n, t), arms in table.items():
        if s in ("workers", "ntt"):
            groups[(f, p, n)][t] = arms
    for (f, p, n) in sorted(groups):
        by_t = groups[(f, p, n)]
        if 1 not in by_t or 8 not in by_t:
            continue
        for arm in ("zeebra", "flint", "ntl"):
            if arm not in by_t[1]:
                continue
            base = by_t[1][arm]["time_ns"]
            cells = [
                fmt(by_t[t][arm]["time_ns"] / base) if t in by_t and arm in by_t[t] else "—"
                for t in (2, 4, 8)
            ]
            r1 = ratio(by_t[1], "flint") if arm == "zeebra" else None
            r8 = ratio(by_t[8], "flint") if arm == "zeebra" else None
            print(f"| {f} | {p} | {n} | {arm} | {' | '.join(cells)} | {fmt(r1)} | {fmt(r8)} |")
    print()


def allocation_table(table):
    print("## Allocation and memory per call, one thread, dense (structure, workers sets)\n")
    print(
        "| field | primitive | n | Zeebra allocs | Zeebra MB allocated | Zeebra peak heap MB | "
        "RSS growth MB: Zeebra · FLINT · NTL | first ÷ median: Zeebra · FLINT | "
        "convert ms (allocs) |"
    )
    print("|---|---|--:|--:|--:|--:|---|---|---|")
    seen = set()
    for key in sorted(table):
        s, f, st, p, n, t = key
        if st != "dense" or t != 1 or s not in ("structure", "workers"):
            continue
        if (f, p, n) in seen:
            continue
        seen.add((f, p, n))
        arms = table[key]
        z = arms["zeebra"]
        rss = " · ".join(
            fmt(arms[a]["rss_growth_bytes"] / 2**20, 1) if a in arms else "—"
            for a in ("zeebra", "flint", "ntl")
        )
        first = " · ".join(
            fmt(arms[a]["first_ns"] / arms[a]["time_ns"]) if a in arms else "—"
            for a in ("zeebra", "flint")
        )
        print(
            f"| {f} | {p} | {n} | {z['allocs']} | {z['alloc_bytes'] / 2**20:.1f} | "
            f"{z['peak_heap_bytes'] / 2**20:.2f} | {rss} | {first} | "
            f"{z['convert_ns'] / 1e6:.1f} ({z['convert_allocs']}) |"
        )
    print()


def main():
    if len(sys.argv) != 2:
        print(__doc__, file=sys.stderr)
        return 2
    table = index(load(sys.argv[1]))
    if not table:
        print("no records", file=sys.stderr)
        return 1
    structure_table(table)
    worker_table(table)
    allocation_table(table)
    return 0


if __name__ == "__main__":
    sys.exit(main())
