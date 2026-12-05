#!/usr/bin/env python3
"""Render tables.md from the laptop sweep's TSV files (#1656). Usage: tables.py [directory]."""
import collections
import csv
import pathlib
import re
import sys

HERE = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).parent
ORDERS = ["grevlex", "grlex", "lex", "block", "weighted"]
WORKERS = ("w1", "w4", "w8", "w16")
VERDICTS = {
    "=": "equal",
    "DIFF": "**different**",
    "s/c": "one stops on a size limit, one completes",
    "s/s": "both stop on a size limit",
    "t": "past the wall budget",
}


def read(name):
    with open(HERE / name, newline="") as handle:
        return list(csv.DictReader(handle, delimiter="\t", quoting=csv.QUOTE_NONE))


def table(header, rows):
    out = ["| " + " | ".join(header) + " |", "|" + "---|" * len(header)]
    out += ["| " + " | ".join(str(c) for c in row) + " |" for row in rows]
    return "\n".join(out)


def instance_key(instance, field):
    size = re.search(r"\d+", instance)
    return (int(size.group()) if size else 0, instance, field)


def verdicts(rows):
    counts = collections.Counter((r["order"], r["verdict"]) for r in rows)
    seen = [v for v in VERDICTS if any(counts[(o, v)] for o in ORDERS)]
    body = [[o] + [counts[(o, v)] for v in seen] + [sum(counts[(o, v)] for v in seen)] for o in ORDERS]
    body.append(["**all**"] + [sum(counts[(o, v)] for o in ORDERS) for v in seen] + [len(rows)])
    return table(["order"] + [VERDICTS[v] for v in seen] + ["rows"], body)


def every_instance(rows):
    cells = collections.defaultdict(dict)
    route = collections.defaultdict(dict)
    for r in rows:
        key = (r["instance"], r["field"])
        cells[key].setdefault(r["order"], {})[r["workers"]] = r["verdict"]
        if r["order"] == "grevlex":
            route[key][r["workers"]] = r["route"]
    body = []
    for key in sorted(cells, key=lambda k: instance_key(*k)):
        marks = [
            " ".join(cells[key][o].get(w, "·") for w in ("1", "4")) if o in cells[key] else "·"
            for o in ORDERS
        ]
        one, four = route[key].get("1", "·"), route[key].get("4", "·")
        body.append([key[0], key[1], one if one == four else f"{one} / {four}"] + marks)
    return table(["instance", "field", "grevlex route"] + ORDERS, body)


def not_equal(rows):
    body = [
        [r[k] for k in ("instance", "field", "order", "workers", "verdict", "route", "conventional", "adaptive")]
        for r in rows
        if r["verdict"] != "="
    ]
    header = ["instance", "field", "order", "workers", "verdict", "route", "conventional F4", "Adaptive"]
    return table(header, body) if body else "None."


def route_census(routes):
    census = collections.Counter()
    for r in routes:
        for w in WORKERS:
            census[(r["order"], w, r[w])] += 1
    rules = sorted({k[2] for k in census})
    body = [
        [o, w[1:]] + [census[(o, w, rule)] for rule in rules]
        for o in ("grevlex", "grlex")
        for w in WORKERS
    ]
    return table(["order", "workers"] + rules, body)


def route_cases(routes):
    body = []
    grevlex = [r for r in routes if r["order"] == "grevlex"]
    for r in sorted(grevlex, key=lambda r: instance_key(r["instance"], r["field"])):
        by_workers = [r[w] for w in WORKERS]
        shown = by_workers[0] if len(set(by_workers)) == 1 else " / ".join(by_workers)
        body.append(
            [r["instance"], r["field"], shown]
            + [r[k] for k in ("variables", "generators", "degrees", "terms", "infinity")]
        )
    header = ["instance", "field", "rule at 1 / 4 / 8 / 16 workers", "variables", "generators"]
    return table(header + ["nonlinear degrees", "terms", "zero at infinity"], body)


def limit_table(limits):
    body = [
        [
            r["instance"],
            r["field"],
            r["limit"],
            r["workers"],
            r["from"] if r["from"] == r["to"] else f'{r["from"]}–{r["to"]}',
            r["conventional"],
            r["adaptive"],
            r["route"],
        ]
        for r in limits
    ]
    header = ["instance", "field", "limit", "workers", "values", "conventional F4", "Adaptive"]
    return table(header + ["Adaptive's route"], body)


def work_table(work):
    body = []
    for r in work:
        stopped = r["batches"].startswith("stopped")
        keys = ("products", "second_products")
        products = r["batches"] if stopped else " + ".join(f"{int(r[k]):,}" for k in keys)
        body.append(
            [r["instance"], r["field"], r["workers"], r["route"], r["engine"]]
            + ["-" if stopped else r["batches"], products, r["max_matrix"] or "-", r["basis"] or "-"]
        )
    header = ["instance", "field", "workers", "Adaptive's rule", "engine", "batches", "products"]
    return table(header + ["largest matrix", "basis elements"], body)


def main():
    rows, routes, limits, work = (read(n) for n in ("rows.tsv", "routes.tsv", "limits.tsv", "work.tsv"))
    out = [
        "# #1656 tables",
        "",
        "Generated by `tables.py` from the TSV files beside it. The commit and the command are in",
        "`README.md`.",
        "",
        "## 1. Verdicts",
        "",
        verdicts(rows),
        "",
        "## 2. Every instance",
        "",
        "A cell is the verdict at 1 worker, then at 4: `=` equal, `s/c` one engine stops on a size",
        "limit and the other completes, `s/s` both stop, `t` past the wall budget, `DIFF` different",
        "bases; `·` is an order not run for that instance. The route is `Adaptive`'s under grevlex,",
        "at 1 and at 4 workers where they differ.",
        "",
        every_instance(rows),
        "",
        "## 3. Rows that are not `=`",
        "",
        not_equal(rows),
        "",
        "## 4. Routing: which rule fired",
        "",
        "`signature_route` on every case, by the caller's worker cap. Counts of cases:",
        "",
        route_census(routes),
        "",
        "Every case under grevlex. Graded-lex takes `Order` wherever grevlex takes `Signature` or",
        "`WorkerCrossover`, and the same rule elsewhere.",
        "",
        route_cases(routes),
        "",
        "## 5. Tightened limits",
        "",
        "One limit set to each power of two from 1 until both engines complete twice running, the",
        "others at their defaults, grevlex. A line is a run of values with the same pair of",
        "outcomes. Every completion is the unlimited basis (asserted).",
        "",
        limit_table(limits),
        "",
        "## 6. Work under each route",
        "",
        "Conventional F4 and the forced signature engine, configured as the dispatch configures",
        "each. Conventional products are forward row operations + backward coefficient products;",
        "the signature engine's are elimination + final interreduction coefficient products. The",
        "two engines' first figures are not one unit.",
        "",
        work_table(work),
        "",
    ]
    (HERE / "tables.md").write_text("\n".join(out))


if __name__ == "__main__":
    main()
