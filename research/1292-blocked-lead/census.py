#!/usr/bin/env python3
"""#1292: what plain reduction past the blocked lead makes of the rows dominated at birth.

    census.py run --bin SIG_F4_STUDY --out records/eco.jsonl
    census.py tables records/eco.jsonl.gz

`run` makes one fresh process per row, one worker, the rows and options of
`research/1292-dropped-census`; `tables` checks each record against that census's own totals and
prints the note's tables. Every figure is a count, so neither depends on the machine.
"""

import argparse
import gzip
import json
import subprocess
from collections import defaultdict

LIMIT = 10**11
ROWS = [
    ("eco-12", ["--field", "wide64", "--name", "eco-12", "--generate"]),
    ("eco-13", ["--field", "wide64", "--name", "eco-13", "--generate"]),
    ("eco-14", ["--field", "w59", "--name", "eco-14", "--generate",
                "--live-gib", "48", "--matrix-side", "20000000"]),
]
OUTCOMES = ["zero", "redundant", "new", "capped"]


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
            report = subprocess.run([a.bin, *argv, "--engine", "sigf4", "--digest-only",
                                     "--past-lead", str(LIMIT)],
                                    check=True, capture_output=True, text=True).stdout
            out.write(json.dumps({"row": row, "report": json.loads(report)},
                                 separators=(",", ":")) + "\n")
            out.flush()


def load(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt") as f:
        return [json.loads(line) for line in f]


def pct(a, b):
    return f"{100 * a / b:.1f}%" if b else "–"


def checked(r):
    """The record's rows, after checking them against the dropped-element census of the same run."""
    rep = r["report"]
    rows = find(rep, "past_lead")
    census = find(rep, "dropped_census")
    assert census["aligned"], r["row"]
    by_degree = census["by_degree"]
    birth = sum(x["dropped_at_birth"] for x in by_degree)
    birth_products = sum(x["products_dropped_at_birth"] for x in by_degree)
    assert sum(x["elements"] for x in rows) == birth, r["row"]
    assert sum(x["engine_products"] for x in rows) == birth_products, r["row"]
    assert not any(x["outcome"] == "capped" for x in rows), r["row"]
    for x in rows:
        assert x["outcome"] == "new" or x["essential"] == x["repeated"] == 0
        assert x["repeated"] <= x["elements"] and x["essential"] <= x["elements"]
    return rows


def tables(a):
    records = load(a.records)
    print("## Totals\n")
    print("Shares of products are of the call's `coefficient_products`. *Plain* is what the reduction "
          "past the lead took, both passes.\n")
    print("| Row | Digest | At birth | Zero | Redundant | New (essential, repeated) | Mean batches ahead "
          "| Engine products: zero / redundant / new | Plain products | Reducer rows: zero / redundant / new |")
    print("|---|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in records:
        rep = r["report"]
        rows = checked(r)
        call = find(rep, "coefficient_products")
        t = defaultdict(lambda: defaultdict(int))
        for x in rows:
            for k, v in x.items():
                if isinstance(v, int):
                    t[x["outcome"]][k] += v
        n = sum(t[o]["elements"] for o in OUTCOMES)
        new = t["new"]
        print(f"| {r['row']} | `{find(rep, 'basis_m33')[:8]}` | {n:,} "
              f"| {t['zero']['elements']:,} ({pct(t['zero']['elements'], n)}) "
              f"| {t['redundant']['elements']:,} ({pct(t['redundant']['elements'], n)}) "
              f"| {new['elements']:,} ({pct(new['elements'], n)}; {new['essential']:,}, {new['repeated']:,}) "
              f"| {new['ahead_batches'] / new['elements']:.2f} "
              f"| {pct(t['zero']['engine_products'], call)} / {pct(t['redundant']['engine_products'], call)} "
              f"/ {pct(new['engine_products'], call)} "
              f"| {pct(sum(t[o]['products'] for o in OUTCOMES), call)} "
              f"| {t['zero']['reducer_rows']:,} / {t['redundant']['reducer_rows']:,} / {new['reducer_rows']:,} |")
    for r in records:
        rep = r["report"]
        rows = checked(r)
        call = find(rep, "coefficient_products")
        by = defaultdict(dict)
        for x in rows:
            by[x["degree"]][x["outcome"]] = x
        print(f"\n## {r['row']} by batch degree\n")
        print("| Degree | Zero | Redundant | New (essential) | Engine products of the call: zero / redundant / new "
              "| Plain products |")
        print("|--:|--:|--:|--:|--:|--:|")
        for d in sorted(by):
            g = lambda o, k: by[d].get(o, {}).get(k, 0)
            plain = sum(g(o, "products") for o in OUTCOMES)
            print(f"| {d} | {g('zero', 'elements')} | {g('redundant', 'elements')} "
                  f"| {g('new', 'elements')} ({g('new', 'essential')}) "
                  f"| {pct(g('zero', 'engine_products'), call)} / {pct(g('redundant', 'engine_products'), call)} "
                  f"/ {pct(g('new', 'engine_products'), call)} | {pct(plain, call)} |")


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
