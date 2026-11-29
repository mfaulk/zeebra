#!/usr/bin/env python3
"""#1292: tables of the dropped-element census from `sig_f4_study` reports.

    census.py run --bin SIG_F4_STUDY --out records/eco.jsonl
    census.py tables records/eco.jsonl.gz

`run` makes one fresh process per row, one worker; `tables` prints the note's tables. Every figure
is a count, so neither depends on the machine.
"""

import argparse
import gzip
import json
import subprocess

ROWS = [
    ("eco-12", ["--field", "wide64", "--name", "eco-12", "--generate"]),
    ("eco-13", ["--field", "wide64", "--name", "eco-13", "--generate"]),
    # #1272's Eco-14: 2^64 - 59, under m34_matrix --research-envelope's batch limits.
    ("eco-14", ["--field", "w59", "--name", "eco-14", "--generate",
                "--live-gib", "48", "--matrix-side", "20000000"]),
]


def find(d, key):
    if isinstance(d, dict):
        if key in d:
            return d[key]
        for v in d.values():
            x = find(v, key)
            if x is not None:
                return x
    return None


def run(a):
    with open(a.out, "w") as out:
        for row, argv in ROWS:
            report = subprocess.run([a.bin, *argv, "--engine", "sigf4", "--digest-only"],
                                    check=True, capture_output=True, text=True).stdout
            record = {"row": row, "report": json.loads(report)}
            out.write(json.dumps(record, separators=(",", ":")) + "\n")


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f]


def pct(a, b):
    return f"{100 * a / b:.1f}%" if b else "–"


def tables(a):
    records = load(a.records)
    print("## Totals\n")
    print("| Row | Basis digest | Products | Zero rows | Dropped | of which dominated at birth "
          "| dominated later | Kept | Dropped elements (at birth) | Never a reducer | Never consulted "
          "| Reducer rows from dropped | Mean lag |")
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in records:
        rep = r["report"]
        census = find(rep, "dropped_census")
        assert census["aligned"], r["row"]
        rows = census["by_degree"]
        s = lambda k: sum(x[k] for x in rows)
        call = find(rep, "coefficient_products")
        drop, birth = s("products_dropped"), s("products_dropped_at_birth")
        reducer = s("reducer_rows_dropped") + s("reducer_rows_kept")
        later = s("dropped") - s("dropped_at_birth")
        print(f"| {r['row']} | `{find(rep, 'basis_m33')[:8]}` | {call / 1e6:,.1f} M "
              f"| {pct(find(rep, 'products_on_zero_rows'), call)} | {pct(drop, call)} "
              f"| {pct(birth, call)} | {pct(drop - birth, call)} | {pct(s('products_kept'), call)} "
              f"| {s('dropped'):,} ({s('dropped_at_birth'):,}) "
              f"| {s('dropped_never_reducer')} ({pct(s('products_dropped_never_reducer'), call)}) "
              f"| {s('dropped_never_consulted')} ({pct(s('products_dropped_never_consulted'), call)}) "
              f"| {pct(s('reducer_rows_dropped'), reducer)} | {s('lag_batches') / later:.2f} |")
    for r in records:
        rep = r["report"]
        rows = find(rep, "dropped_census")["by_degree"]
        call = find(rep, "coefficient_products")
        drop = sum(x["products_dropped"] for x in rows)
        print(f"\n## {r['row']} by batch degree\n")
        print("| Degree | Elements | Dropped (at birth) | Dropped products, of the call "
              "| at birth | Share of all dropped products | Reducer rows: dropped / kept "
              "| Dropped never a reducer |")
        print("|--:|--:|--:|--:|--:|--:|--:|--:|")
        for x in rows:
            if not x["dropped"] and x["products_kept"] < call / 1000:
                continue
            print(f"| {x['degree']} | {x['elements']:,} | {x['dropped']:,} ({x['dropped_at_birth']:,}) "
                  f"| {pct(x['products_dropped'], call)} | {pct(x['products_dropped_at_birth'], call)} "
                  f"| {pct(x['products_dropped'], drop)} "
                  f"| {x['reducer_rows_dropped']:,} / {x['reducer_rows_kept']:,} "
                  f"| {x['dropped_never_reducer']} |")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    sub = p.add_subparsers(dest="command", required=True)
    r = sub.add_parser("run")
    r.add_argument("--bin", required=True)
    r.add_argument("--out", required=True)
    t = sub.add_parser("tables")
    t.add_argument("records")
    a = p.parse_args()
    {"run": run, "tables": tables}[a.command](a)


if __name__ == "__main__":
    main()
