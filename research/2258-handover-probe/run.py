#!/usr/bin/env python3
"""Run #2258's hand-over trace: one `sig_f4_study --engine handover-trace` process per row.

Writes one JSON line per row to --out: the instrument's record under `trace`, or its exit status
and the tail of its stderr. Exit 0: every row traced; 1: at least one row did not; 2: the run
could not start (no binary, no catalog)."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FIELD = "m31"
# Cheapest first, so a budget stop loses the largest rows. A MinRank row is read from a catalog
# `tools/minrank_corpus.py` writes; `m` overrides a dense MQ row's 2n equations.
ROWS = [
    {"name": "cyclic-7"},
    {"name": "noon-8"},
    {"name": "katsura-10"},
    {"name": "eco-11"},
    {"name": "mq-dense-10-s1"},
    {"name": "mq-dense-8-s1", "m": 9},
    {"name": "minrank-ks-m5-n5-k4-r2-s1", "minrank": True},
    {"name": "minrank-ks-m5-n5-k4-r3-s1", "minrank": True},
    {"name": "minrank-sm-m5-n5-k4-r2-s1", "minrank": True},
    {"name": "katsura-11"},
    {"name": "eco-12"},
    {"name": "mq-dense-11-s1"},
    {"name": "noon-9"},
    {"name": "cyclic-8"},
    {"name": "minrank-ks-m6-n6-k4-r3-s1", "minrank": True},
    {"name": "mq-dense-12-s1"},
    {"name": "katsura-12"},
    {"name": "eco-13"},
    # A second pass beside the first, on another CCD: dense MQ at 2n equations and the 10-variable
    # pencils finish in under a second, so these are the shapes with a run to hand over.
    {"name": "mq-dense-10-s1", "m": 12},
    {"name": "mq-dense-11-s1", "m": 13},
    {"name": "minrank-ks-m6-n6-k5-r3-s1", "minrank": True},
    {"name": "minrank-ks-m7-n7-k4-r2-s1", "minrank": True},
    {"name": "mq-dense-10-s1", "m": 11},
    {"name": "mq-dense-12-s1", "m": 14},
    {"name": "minrank-ks-m7-n7-k6-r3-s1", "minrank": True},
    {"name": "mq-dense-11-s1", "m": 12},
]


def row_id(row):
    return row["name"] + (f"-m{row['m']}" if "m" in row else "")


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def command(binary, row, wall, repeat, work):
    argv = [str(binary), "--field", FIELD, "--engine", "handover-trace", "--wall-s", str(wall),
            "--repeat", str(repeat)]
    if row.get("minrank"):
        catalog = work / f"{row['name']}.json"
        with open(catalog, "w") as out:
            subprocess.run([sys.executable, str(ROOT / "tools/minrank_corpus.py"), "catalog",
                            f"{row['name']}@{FIELD}"], check=True, stdout=out)
        return argv + ["--catalog", str(catalog), "--name", f"{row['name']}@{FIELD}"]
    argv += ["--generate", "--name", row["name"]]
    if "m" in row:
        argv += ["--m", str(row["m"])]
    return argv


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bin", required=True, type=Path, help="the sig_f4_study binary")
    parser.add_argument("--out", required=True, type=Path)
    parser.add_argument("--work", required=True, type=Path, help="scratch for the catalogs")
    parser.add_argument("--cpu", help="pin every process to this CPU with taskset")
    parser.add_argument("--wall-s", type=int, default=60, help="the budget of one solve")
    parser.add_argument("--row-s", type=int, default=600, help="the budget of one row's process")
    parser.add_argument("--budget-s", type=int, default=1800, help="start no row after this")
    parser.add_argument("--repeat", type=int, default=2, help="timed repeats of the pure routes")
    parser.add_argument("--rows", nargs="*", help="only these rows, a dense MQ shape as NAME-mM")
    args = parser.parse_args()
    if not args.bin.is_file():
        print(f"{args.bin}: no such binary", file=sys.stderr)
        return 2
    args.work.mkdir(parents=True, exist_ok=True)
    commit = subprocess.run(["git", "-C", str(ROOT), "rev-parse", "HEAD"], capture_output=True,
                            text=True).stdout.strip()
    binary = sha256(args.bin)
    rows = [r for r in ROWS if not args.rows or row_id(r) in args.rows]
    started, missed = time.monotonic(), 0
    with open(args.out, "a") as out:
        for row in rows:
            record = {"row": row["name"], "field": FIELD, "m": row.get("m"), "commit": commit,
                      "binary_sha256": binary, "cpu": args.cpu, "load_before": os.getloadavg()[0]}
            if time.monotonic() - started > args.budget_s:
                record["outcome"] = "not-started: budget"
            else:
                try:
                    argv = command(args.bin, row, args.wall_s, args.repeat, args.work)
                except (subprocess.CalledProcessError, OSError) as error:
                    print(f"{row['name']}: {error}", file=sys.stderr)
                    return 2
                if args.cpu:
                    argv = ["taskset", "-c", args.cpu] + argv
                record["argv"] = argv[argv.index(str(args.bin)) + 1:]
                clock = time.monotonic()
                try:
                    done = subprocess.run(argv, capture_output=True, text=True, timeout=args.row_s)
                    record["process_s"] = round(time.monotonic() - clock, 3)
                    if done.returncode == 0:
                        record["outcome"] = "traced"
                        record["trace"] = json.loads(done.stdout.strip().splitlines()[-1])
                    else:
                        record["outcome"] = f"exit {done.returncode}"
                        record["stderr"] = done.stderr[-600:]
                except subprocess.TimeoutExpired:
                    record["outcome"] = f"timeout: {args.row_s} s"
            missed += record["outcome"] != "traced"
            out.write(json.dumps(record, sort_keys=True) + "\n")
            out.flush()
            print(f"{row['name']}: {record['outcome']} {record.get('process_s', '')}",
                  file=sys.stderr, flush=True)
    return 1 if missed else 0


if __name__ == "__main__":
    sys.exit(main())
