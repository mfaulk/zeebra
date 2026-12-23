#!/usr/bin/env python3
"""Tables of the #2001 replay from `results.jsonl.gz` (or the path given), as Markdown."""

import argparse
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402


def ms(ns):
    return f"{ns / 1e6:,.1f}"


def load(path):
    """row -> {"zeebra": reply, "flint": reply, "mathic": {(arm, mode): reply}}"""
    rows = {}
    for record in iter_jsonl(path):
        row = rows.setdefault(record["row"], {"mathic": {}})
        reply = record["reply"]
        if record["tool"] == "mathic":
            row["mathic"][(reply["arm"], reply["mode"])] = reply
        else:
            row[record["tool"]] = reply
    return rows


def table(header, lines):
    out = ["| " + " | ".join(header) + " |", "|" + "|".join("---" if i == 0 else "--:" for i in range(len(header))) + "|"]
    out += ["| " + " | ".join(str(cell) for cell in line) + " |" for line in lines]
    return "\n".join(out) + "\n"


def traces(rows):
    lines = []
    for name, row in rows.items():
        z = row["zeebra"]
        engine = z["engine"] or {}
        lines.append([
            name, z["variables"], z["batches"], f"{z['inserts']:,}", f"{z['queries']:,}",
            f"{z['queries_with_divisor']:,}", f"{z['divisors_total']:,}", z["divisors_per_query_max"],
            f"{z['sort_generators']['terms']:,}", f"{z['sort_new_rows']['terms']:,}",
            f"{engine.get('divisor_queries', 0):,}", ms(engine.get("call_ns", 0)),
            z["trace_sha256"][:12],
        ])
    return table(["Row", "Variables", "Batches", "Inserts", "Queries", "With a divisor", "Divisors",
                  "Most per query", "Generator terms", "New-row terms", "Engine's queries",
                  "Call (ms)", "Trace SHA-256"], lines)


def storage(rows):
    lines = []
    for name, row in rows.items():
        z, f = row["zeebra"], row["flint"]
        mathic = next(iter(row["mathic"].values()))
        lines.append([
            name, z["max_exponent"], z["max_degree"], z["bytes_per_term"]["full_width"],
            mathic["bytes_per_term"], f"{f['bits']} bits: {f['bytes_per_term']}",
            f"{f['widen']['bits']} bits: {f['widen']['bytes_per_term']}",
            f"{f['largest_degree_at_bits']:,}", f"{z['bytes_per_term']['support_list_mean']:.1f}",
        ])
    return table(["Row", "Largest exponent", "Largest degree", "`Monomial<N>`", "Mathic, one byte each",
                  "FLINT packed", "FLINT, next width", "Degree that forces it", "Support list, mean"],
                 lines)


def lookups(rows):
    out = []
    for name, row in rows.items():
        z, f = row["zeebra"], row["flint"]
        queries = z["queries"]
        call = (z["engine"] or {}).get("call_ns")

        def line(label, tests, ns, wrong=0):
            share = f"{100 * ns / call:.2f}%" if call else "–"
            return [label, f"{tests:,}", f"{tests / queries:,.1f}", ms(ns), f"{ns / queries:,.0f}", share,
                    f"{wrong:,}"]

        lines = [
            line("Zeebra: full-width scan (`find_divisor`)", z["scan_full"]["exponent_tests"], z["scan_full"]["ns"]),
            line("Zeebra: folded mask, full-width test (#1937)", z["mask_full"]["exponent_tests"], z["mask_full"]["ns"]),
            line("Zeebra: folded mask, support lists (#1939)", z["mask_lists"]["exponent_tests"], z["mask_lists"]["ns"]),
            line("FLINT packed: scan", f["scan"]["exponent_tests"], f["scan"]["ns"]),
            line("FLINT packed: folded mask, then scan", f["mask_scan"]["exponent_tests"], f["mask_scan"]["ns"]),
        ]
        for (arm, mode), reply in row["mathic"].items():
            label = f"Mathic `{arm}`, " + ("any divisor" if mode == "any" else "all divisors, smallest index")
            lines.append(line(label, reply["divide_calls"], reply["query_ns"], reply["not_first"]))
        out.append(f"### {name}: {queries:,} queries\n\n" + table(
            ["Arm", "Elements tested", "Per query", "Queries (ms)", "ns per query", "Share of the call",
             "Answers that are not the first divisor"], lines))
    return "\n".join(out)


def indexes(rows):
    lines = []
    for name, row in rows.items():
        z = row["zeebra"]
        for (arm, mode), reply in row["mathic"].items():
            if mode != "first":
                continue
            lines.append([name, f"`{arm}`", f"{z['inserts'] - reply['repeated_leads_skipped']:,}",
                          reply["repeated_leads_skipped"], ms(reply["insert_ns"]),
                          f"{reply['index_bytes']:,}", f"{reply['exponent_reads']:,}"])
    return table(["Row", "Mathic arm", "Entries", "Repeated leads left out", "Inserts and rebuilds (ms)",
                  "Index bytes, without the monomials", "Exponent reads, all queries"], lines)


def sorts(rows):
    lines = []
    for name, row in rows.items():
        z, f = row["zeebra"], row["flint"]
        for label, key in (("generators", "sort_generators"), ("new rows", "sort_new_rows")):
            zs, fs = z[key], f[key]
            lines.append([name, label, f"{zs['terms']:,}", f"{zs['comparisons']:,}", ms(zs["ns"]),
                          f"{fs['comparisons']:,}", ms(fs["compare_ns"]), ms(fs["radix_ns"]),
                          f"{zs['ns'] / fs['compare_ns']:.1f}×"])
    packing = [[name, f"{row['flint']['pack']['terms']:,}", f"{row['flint']['pack']['bytes']:,}",
                ms(row["flint"]["pack"]["ns"]), f"{row['flint']['widen']['bytes']:,}",
                ms(row["flint"]["widen"]["ns"])] for name, row in rows.items()]
    return table(["Row", "Lists", "Terms", "Zeebra comparisons", "Zeebra comparator sort (ms)",
                  "FLINT comparisons", "FLINT comparison sort (ms)", "FLINT `sort_terms` (ms)",
                  "Zeebra ÷ FLINT comparison sort"], lines) + "\n" + table(
        ["Row", "Terms packed", "Bytes written", "Pack (ms)", "Bytes at the next width", "Repack (ms)"],
        packing)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", nargs="?", type=Path, default=HERE / "results.jsonl.gz")
    args = parser.parse_args()
    rows = load(args.record)
    print(f"# #2001 replay tables\n\nFrom `{args.record.name}` (SHA-256 `{sha256_file(args.record)}`), "
          "by `tables.py`. Times are the minimum of the passes, unpinned: development figures.\n")
    print("## Traces\n\n" + traces(rows))
    print("## Bytes per term\n\n" + storage(rows))
    print("## Divisor lookup\n\n" + lookups(rows))
    print("## Mathic's index\n\n" + indexes(rows))
    print("## Sorts and packing\n\n" + sorts(rows))


if __name__ == "__main__":
    main()
