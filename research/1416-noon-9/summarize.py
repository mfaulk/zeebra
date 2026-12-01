#!/usr/bin/env python3
"""Prints every figure docs/research/m37-noon-9-attribution.md states (#1416).

    python3 research/1416-noon-9/summarize.py

Reads the archives beside it: the paired reads, grobx's plain-only replies, Zeebra's
conventional-route replies and the split build's replies.
"""
import gzip
import json
import pathlib
import re
import statistics

HERE = pathlib.Path(__file__).parent
ZEEBRA_STAGES = ("symbolic_ns", "bookkeeping_ns", "elimination_ns", "interreduction_ns")
# grobx's per-round clocks, grouped as Zeebra's stage clocks group the same work.
GROBX_STAGES = {
    "symbolic": ("symbolic",),
    "pair update": ("select", "update"),
    "elimination": ("encode", "reduce", "backsub", "record", "decode"),
}
ROUND_COUNTS = ("rows", "entries", "pairs", "reductions", "zero-rows", "subtracted")


def records(name):
    with gzip.open(HERE / name, "rt") as lines:
        return [json.loads(line) for line in lines]


def fields(line):
    return dict(m.groups() for m in re.finditer(r"(\S+?)=(\S+)", line))


def grobx_report(report):
    """Per-run counts and clocks, the handover that left the signature run, and the tail."""
    runs, handover, tail = [], None, {"inter": 0.0, "text": 0.0, "ran": 0.0}
    for line in report.splitlines():
        kind, f = line.split()[1], fields(line)
        if kind == "run":
            runs.append({"engine": f["engine"], "reduce": f["reduce"], "rounds": 0, "max_rows": 0,
                         "max_columns": 0, **{k: 0 for k in ROUND_COUNTS},
                         **{k: 0.0 for k in GROBX_STAGES}})
        elif kind == "round":
            run = runs[-1]
            run["rounds"] += 1
            run["max_rows"] = max(run["max_rows"], int(f["rows"]))
            run["max_columns"] = max(run["max_columns"], int(f["columns"]))
            for k in ROUND_COUNTS:
                run[k] += int(f.get(k, 0))
            for stage, clocks in GROBX_STAGES.items():
                run[stage] += sum(float(f[c]) for c in clocks)
        elif kind == "handover" and f["verdict"] != "stay":
            handover = line.split(None, 2)[2]
        elif kind == "inter":
            tail["inter"] += sum(float(f[c]) for c in ("symbolic", "encode", "reduce", "decode"))
            tail["inter_subtracted"] = int(f["subtracted"])
            tail["inter_entries"] = int(f["entries"])
        elif kind in ("text", "ran"):
            tail[kind] += float(f["time"])
    return runs, handover, tail


def median(values):
    return round(statistics.median(values), 3)


def paired(name):
    arms = {}
    for r in records(name):
        arms.setdefault(r["arm"], []).append(r)
    loads = [r["load1"] for rs in arms.values() for r in rs]
    print(f"== {name}: load {min(loads)}-{max(loads)}")
    entry = arms["zeebra-entry"]
    print(f"  zeebra entry: route {entry[0]['statistics']['route']}, call median "
          f"{median(r['call_ns'] / 1e9 for r in entry)} s, n={len(entry)}")
    forced = arms["zeebra-sigf4"]
    s = forced[0]["statistics"]
    total = median(r["statistics"]["total_ns"] / 1e9 for r in forced)
    print(f"  zeebra sigf4: total {total} s; " + "; ".join(
        f"{k[:-3]} {median(r['statistics'][k] / 1e9 for r in forced)}" for k in ZEEBRA_STAGES)
        + f"; rest {median((r['statistics']['total_ns'] - sum(r['statistics'][k] for k in ZEEBRA_STAGES)) / 1e9 for r in forced)}")
    print("  zeebra counts: " + ", ".join(f"{k} {s[k]}" for k in (
        "batches", "targets", "reducer_rows", "reductions_to_zero", "coefficient_products",
        "max_matrix_rows", "max_matrix_columns", "pairs_created", "signature_basis_elements",
        "interreduction_products", "interreduction_nonzeros")))
    print(f"  zeebra criterion mask tests at pair creation: {s['pair_work']['creation_queries']['masks']}")
    for arm in ("grobx", "grobx-gated"):
        replies = arms[arm]
        parsed = [grobx_report(r["report"]) for r in replies]
        runs, handover, tail = parsed[0]
        print(f"  {arm}: solve median {median(r['solve_ns'] / 1e9 for r in replies)} s, n={len(replies)}; "
              f"handover: {handover}")
        for i, run in enumerate(runs):
            clocks = {k: median(p[0][i][k] for p in parsed) for k in GROBX_STAGES}
            print(f"    run {i + 1}: " + ", ".join(
                f"{k} {v}" for k, v in run.items() if k not in GROBX_STAGES) + f"; clocks {clocks}")
        print(f"    interreduction {median(p[2]['inter'] for p in parsed)} s "
              f"(subtracted {tail['inter_subtracted']}, entries {tail['inter_entries']}), "
              f"text {median(p[2]['text'] for p in parsed)} s, ran {median(p[2]['ran'] for p in parsed)} s")
        ratios = [z["call_ns"] / g["solve_ns"] for z, g in zip(entry, replies)]
        print(f"    zeebra entry / {arm}, paired: median {median(ratios)}, "
              f"range {round(min(ratios), 3)}-{round(max(ratios), 3)}")


def plain():
    print("== grobx-plain-noon-9.jsonl.gz: the route grobx does not take on Noon-9")
    for r in records("grobx-plain-noon-9.jsonl.gz"):
        runs, _, tail = grobx_report(r["report"])
        print(f"  {r['arm']}: solve {round(r['solve_ns'] / 1e9, 2)} s (one unpinned run), ran {tail['ran']}; "
              + ", ".join(f"{k} {v}" for k, v in runs[0].items() if k not in GROBX_STAGES))


def split():
    print("== split.jsonl.gz: the research-sigf4-split + research-sigf4-usage build, --release")
    for r in records("split.jsonl.gz"):
        s, u = r["statistics"]["split"]["symbolic"], r["statistics"]["usage"]
        total = s["total_ns"]
        shares = {k[:-3]: f"{100 * s[k] / total:.1f}%" for k in (
            "reducer_search_ns", "multiply_ns", "interning_ns", "column_sort_ns")}
        print(f"  {r['name']}: symbolic {round(total / 1e9, 3)} s in this build; {shares}; "
              f"terms {s['terms']}; columns searched {s['searches']}; "
              f"reducer lookups {u['reducer_lookups']}, lead masks scanned {u['reducer_scanned']} "
              f"({u['reducer_scanned'] // u['reducer_lookups']} per lookup); "
              f"elements {u['elements']}; minimal selection "
              f"{round(r['statistics']['split']['minimal_selection_ns'] / 1e9, 3)} s")


def conventional():
    print("== conventional.jsonl.gz: Zeebra's conventional F4 at default limits, pinned, once")
    for r in records("conventional.jsonl.gz"):
        s = r["statistics"]
        print(f"  {r['name']}: {r['status']}; call {round(r['call_ns'] / 1e9, 2)} s, "
              f"batches {s['batches']}, pairs reduced {s['pairs_reduced']}, zero rows {s['zero_rows']}, "
              f"largest matrix {s['max_matrix_rows']} x {s['max_matrix_columns']}")


if __name__ == "__main__":
    paired("paired-noon-9.jsonl.gz")
    paired("paired-noon-10.jsonl.gz")
    plain()
    conventional()
    split()
