#!/usr/bin/env python3
"""#1640: the four-row band on aarch64, read as paired arms of `m34_matrix`.

    read.py run --catalog CATALOG --out RECORDS.jsonl --pairs N \
        --arm NAME=BINARY[,FLAG...] --arm NAME=BINARY[,FLAG...] [--rows ID,...]
    read.py tables RECORDS.jsonl --base NAME

`run` solves every row once per arm inside a repetition, one fresh process a solve, the arm order
rotated from one repetition to the next, and appends one line per attempt. `tables` prints, for
each row and each arm other than `--base`, the median over repetitions of base time ÷ arm time
(above 1: the arm is faster) with a paired-bootstrap 95% interval, and whether the basis digests
agree. Unpinned: macOS has no `taskset`. A development read, never a publication figure.
"""

import argparse
import json
import random
import statistics
import subprocess
import sys

ROWS = [
    "katsura-12@m31",
    "eco-12@m31",
    "gen-chandrasekhar-h-12@m31",
    "mq-full-11-s0@m31",
    "noon-9@m31",
]


def run(args):
    arms = []
    for spec in args.arm:
        name, _, rest = spec.partition("=")
        binary, *flags = rest.split(",")
        arms.append((name, binary, flags))
    rows = args.rows.split(",") if args.rows else ROWS
    with open(args.out, "a") as out:
        for repetition in range(args.pairs):
            for row in rows:
                shift = repetition % len(arms)
                for name, binary, flags in arms[shift:] + arms[:shift]:
                    command = [binary, "--catalog", args.catalog, "--id", row]
                    command += ["--engine", "adaptive", "--workers", "1"] + flags
                    reply = subprocess.run(command, capture_output=True, text=True, check=True)
                    record = json.loads(reply.stdout.strip().splitlines()[-1])
                    if record["status"] != "complete":
                        sys.exit(f"{row} {name}: {record['status']} {record['error']}")
                    line = {
                        "row": row,
                        "arm": name,
                        "repetition": repetition,
                        "call_ns": record["call_ns"],
                        "basis_sha256": record["basis_sha256"],
                        "route": record["route"],
                    }
                    out.write(json.dumps(line) + "\n")
                    out.flush()
                    print(row, name, repetition, record["call_ns"] / 1e9, file=sys.stderr)


def interval(ratios, rng):
    medians = sorted(
        statistics.median(rng.choices(ratios, k=len(ratios))) for _ in range(10_000)
    )
    return medians[249], medians[9749]


def tables(args):
    records = [json.loads(line) for line in open(args.records)]
    rows, arms = [], []
    for record in records:
        if record["row"] not in rows:
            rows.append(record["row"])
        if record["arm"] not in arms:
            arms.append(record["arm"])
    others = [arm for arm in arms if arm != args.base]
    rng = random.Random(1640)
    header = "".join(f" {args.base} ÷ `{arm}` |" for arm in others)
    print(f"| Row | `{args.base}` (s) |{header} pairs | digests |")
    print("|---|--:|" + "--:|" * len(others) + "--:|---|")
    for row in rows:
        times = {}
        for record in records:
            if record["row"] == row:
                times.setdefault(record["arm"], {})[record["repetition"]] = record["call_ns"]
        digests = {record["basis_sha256"] for record in records if record["row"] == row}
        base = times[args.base]
        cells, pairs = "", 0
        for arm in others:
            ratios = [base[r] / t for r, t in sorted(times[arm].items()) if r in base]
            pairs = len(ratios)
            low, high = interval(ratios, rng)
            cells += f" {statistics.median(ratios):.3f} ({low:.3f}–{high:.3f}) |"
        seconds = statistics.median(base.values()) / 1e9
        equal = "equal" if len(digests) == 1 else "DIFFER"
        print(f"| {row} | {seconds:.3f} |{cells} {pairs} | {equal} |")


def main():
    parser = argparse.ArgumentParser(description="#1640: the band on aarch64, paired arms")
    commands = parser.add_subparsers(dest="command", required=True)
    r = commands.add_parser("run")
    r.add_argument("--catalog", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--pairs", type=int, default=9)
    r.add_argument("--arm", action="append", required=True)
    r.add_argument("--rows")
    r.set_defaults(call=run)
    t = commands.add_parser("tables")
    t.add_argument("records")
    t.add_argument("--base", required=True)
    t.set_defaults(call=tables)
    args = parser.parse_args()
    args.call(args)


if __name__ == "__main__":
    main()
