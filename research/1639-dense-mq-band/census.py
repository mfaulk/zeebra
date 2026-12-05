#!/usr/bin/env python3
"""#1639: where the four-row band sweeps on dense MQ, and what the switch can cost there.

    census.py run --split M34_SPLIT --matrix M34_MATRIX --catalog CATALOG --out RECORDS.jsonl.gz
    census.py table RECORDS.jsonl.gz          # tables.md

`--split` is `m34_matrix` built with `research-sigf4-split`; `--matrix` is the default build.
`run` takes three kinds of record:

- `split`: `--engine sig --workers 1 --stages`, the band on and off: each batch's targets,
  products, `band_rows`, pass clocks and the reducer block's lane nonzeros by storage.
- `adaptive`: `--engine adaptive` at 1 and 8 workers, the band on and off: `band_rows`.
- `pair`: `--engine adaptive`, the band on and off back to back, the order alternating, PAIRS
  times at 1 and at 8 workers: the call's wall time.

The counts are deterministic and `table` refuses records where the switch changes a product, a
batch or the basis. The clocks are a laptop's.
"""

import argparse
import gzip
import json
import statistics
import subprocess
import sys

DENSE = [
    ("mq-full-11-s0@m31", "dense MQ-11, 2³¹ − 1"),
    ("mq-full-12-s0@m31", "dense MQ-12, 2³¹ − 1"),
    ("mq-full-11-s0@babybear", "dense MQ-11, BabyBear"),
    ("mq-full-12-s0@babybear", "dense MQ-12, BabyBear"),
]
# A row the band is adopted for, read the same way for scale.
CONTRAST = [("katsura-12@m31", "Katsura-12, 2³¹ − 1")]
PAIRED = ["mq-full-11-s0@m31", "mq-full-12-s0@m31"]
PAIRS = 12
W = 8
SWITCH = {True: "--band", False: "--no-band"}


def solve(binary, catalog, system, engine, workers, band, stages):
    argv = [binary, "--catalog", catalog, "--id", system, "--engine", engine]
    argv += ["--workers", str(workers), SWITCH[band]] + (["--stages"] if stages else [])
    return json.loads(subprocess.run(argv, capture_output=True, text=True, check=True).stdout)


def run(args):
    with gzip.open(args.out, "wt") as out:

        def put(record, reply, keys):
            for key in keys:
                record[key] = reply[key]
            out.write(json.dumps(record, sort_keys=True) + "\n")
            print(*(record[k] for k in ("kind", "id", "workers", "band")), file=sys.stderr)

        for system, _ in DENSE + CONTRAST:
            for band in (True, False):
                reply = solve(args.split, args.catalog, system, "sig", 1, band, True)
                record = {"kind": "split", "id": system, "workers": 1, "band": band}
                record["products"] = reply["counters"]["coefficient_products"]
                record["targets"] = reply["counters"]["targets"]
                record["split_batches"] = reply["counters"]["split_batches"]
                put(record, reply, ("status", "basis_sha256", "batches", "band_rows", "call_ns"))
        for system, _ in DENSE + CONTRAST:
            for workers in (1, W):
                for band in (True, False):
                    reply = solve(args.matrix, args.catalog, system, "adaptive", workers, band, False)
                    record = {"kind": "adaptive", "id": system, "workers": workers, "band": band}
                    record["route"] = reply["route"]
                    put(record, reply, ("status", "basis_sha256", "band_rows", "call_ns"))
        for system in PAIRED:
            for workers in (1, W):
                for pair in range(PAIRS):
                    for band in ((True, False), (False, True))[pair % 2]:
                        reply = solve(args.matrix, args.catalog, system, "adaptive", workers, band, False)
                        record = {"kind": "pair", "id": system, "workers": workers, "band": band}
                        record["pair"] = pair
                        put(record, reply, ("status", "basis_sha256", "band_rows", "call_ns"))


def load(path):
    with gzip.open(path, "rt") as lines:
        records = [json.loads(line) for line in lines]
    assert all(r["status"] == "complete" for r in records)
    return records


def pct(part, whole, digits=2):
    return f"{100 * part / whole:.{digits}f}%" if whole else "none"


def ms(ns):
    return f"{ns / 1e6:.1f}"


def table(args):
    records = load(args.records)
    names = dict(DENSE + CONTRAST)
    split = {(r["id"], r["band"]): r for r in records if r["kind"] == "split"}
    adaptive = {(r["id"], r["workers"], r["band"]): r for r in records if r["kind"] == "adaptive"}

    # The switch changes no count and no basis, on either arm.
    for system in names:
        on, off = split[system, True], split[system, False]
        assert on["basis_sha256"] == off["basis_sha256"]
        assert (on["products"], on["targets"], on["batches"]) == (
            off["products"],
            off["targets"],
            off["batches"],
        )
        assert off["band_rows"] == 0
        for a, b in zip(on["split_batches"], off["split_batches"], strict=True):
            for key in ("degree", "targets", "reducers", "columns", "products", "lane_nonzeros"):
                assert a[key] == b[key], (system, key)
            assert a["lane_sparse_nonzeros"] == b["lane_sparse_nonzeros"]
            assert b["band_rows"] == 0
            swept = a["band_rows"] > 0
            # The entry rule, as `Engine::bands` reads it at 50%.
            assert swept == (
                a["lane_nonzeros"] > 0 and 2 * a["lane_sparse_nonzeros"] >= a["lane_nonzeros"]
            ), (system, a)
        assert sum(b["band_rows"] for b in on["split_batches"]) == on["band_rows"]
        for workers in (1, W):
            a, b = adaptive[system, workers, True], adaptive[system, workers, False]
            assert a["basis_sha256"] == b["basis_sha256"] == on["basis_sha256"]
            assert a["route"] == b["route"]
            assert b["band_rows"] == 0
        # The adaptive route's one-worker engine is the `sig` arm's; above one it does not band.
        assert adaptive[system, 1, True]["band_rows"] == on["band_rows"]
        assert adaptive[system, W, True]["band_rows"] == 0

    print("# #1639: the band on dense MQ\n")
    print("Generated by `census.py table`. The clocks are a laptop's.\n")
    print("## 1. What the band sweeps\n")
    print("One worker, `--engine sig`, the band on. Products and batches are those of the band off.\n")
    print(
        "| Row | Batches | Swept | Targets | `band_rows` | Products | In swept batches |"
        " Serial pass, swept batches | Of the call |"
    )
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|")
    for system, name in DENSE + CONTRAST:
        on = split[system, True]
        swept = [b for b in on["split_batches"] if b["band_rows"]]
        products = sum(b["products"] for b in swept)
        clock = sum(b["serial_pass_ns"] for b in swept)
        print(
            f"| {name} | {on['batches']} | {len(swept)} | {on['targets']} | {on['band_rows']} |"
            f" {on['products']:,} | {pct(products, on['products'], 3)} | {ms(clock)} ms |"
            f" {pct(clock, on['call_ns'])} |"
        )
    print("\n`band_rows` on `--engine adaptive`, the band on:\n")
    print(f"| Row | Route | 1 worker | {W} workers |")
    print("|---|---|--:|--:|")
    for system, name in DENSE + CONTRAST:
        one, many = adaptive[system, 1, True], adaptive[system, W, True]
        print(f"| {name} | {one['route']} | {one['band_rows']} | {many['band_rows']} |")

    print("\n## 2. By batch\n")
    print(
        "The reducer block's lane nonzeros in rows stored sparse are what the entry rule reads:"
        " a batch is swept at 50% or more.\n"
    )
    for system, name in DENSE:
        on, off = split[system, True], split[system, False]
        print(f"**{name}**\n")
        print(
            "| Degree | Targets | Reducers | Columns | Products | Block stored sparse |"
            " `band_rows` | Serial pass, on | off |"
        )
        print("|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
        for a, b in zip(on["split_batches"], off["split_batches"]):
            print(
                f"| {a['degree']} | {a['targets']} | {a['reducers']} | {a['columns']} |"
                f" {a['products']:,} | {pct(a['lane_sparse_nonzeros'], a['lane_nonzeros'], 1)} |"
                f" {a['band_rows']} | {ms(a['serial_pass_ns'])} ms | {ms(b['serial_pass_ns'])} ms |"
            )
        print()

    print("## 3. The switch on against off, one binary\n")
    print(
        f"`--engine adaptive`, {PAIRS} pairs a cell, the order alternating. The ratio is off ÷ on"
        " inside a pair: below 1 the band on is slower. Median, with the least and the most.\n"
    )
    print("| Row | Workers | `band_rows`, on | off, median | off ÷ on | Least–most | Pairs below 1 |")
    print("|---|--:|--:|--:|--:|--:|--:|")
    pairs = {}
    for r in records:
        if r["kind"] == "pair":
            pairs.setdefault((r["id"], r["workers"], r["pair"]), {})[r["band"]] = r
    for system in PAIRED:
        for workers in (1, W):
            cell = [p for (s, w, _), p in sorted(pairs.items()) if (s, w) == (system, workers)]
            assert len(cell) == PAIRS and all(len(p) == 2 for p in cell)
            assert len({p[True]["band_rows"] for p in cell}) == 1
            assert all(p[False]["band_rows"] == 0 for p in cell)
            ratios = [p[False]["call_ns"] / p[True]["call_ns"] for p in cell]
            off = statistics.median(p[False]["call_ns"] for p in cell)
            print(
                f"| {names[system]} | {workers} | {cell[0][True]['band_rows']} | {off / 1e9:.3f} s |"
                f" {statistics.median(ratios):.3f} | {min(ratios):.3f}–{max(ratios):.3f} |"
                f" {sum(r < 1 for r in ratios)} of {PAIRS} |"
            )


def main():
    parser = argparse.ArgumentParser()
    commands = parser.add_subparsers(dest="command", required=True)
    r = commands.add_parser("run")
    for flag in ("--split", "--matrix", "--catalog", "--out"):
        r.add_argument(flag, required=True)
    r.set_defaults(call=run)
    t = commands.add_parser("table")
    t.add_argument("records")
    t.set_defaults(call=table)
    args = parser.parse_args()
    args.call(args)


if __name__ == "__main__":
    main()
