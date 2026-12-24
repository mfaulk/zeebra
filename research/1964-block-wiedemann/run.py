#!/usr/bin/env python3
"""Runs #1964's generator grid: one fresh `matrix_generator` process a cell, arms rotated.

    run.py --bin PATH/matrix_generator --commit SHA --out records.jsonl

Each line of the output is the instrument's own JSON line with the commit, the repetition and the
one-minute load before the cell added. A cell is repeated `--repeats` times unless its first
repetition took longer than `--single-above` seconds. `--self-test` checks the grid.
"""

import argparse
import json
import os
import subprocess
import sys

# (field, D, the row the dimension stands for)
ROWS = [
    ("goldilocks", 2401, "pt-poseidon2-rf2-rp2-s1@goldilocks"),
    ("goldilocks", 16807, "pt-poseidon2-rf2-rp3-s0@goldilocks"),
    ("wide353", 4096, "conv-katsura-13@wide64"),
    ("wide353", 8192, "conv-katsura-14@wide64"),
    ("f65537", 4096, "pquad-12-1"),
    ("m31", 46656, "wd-6-6@m31"),
]
WIDTHS = [4, 8, 16, 32]
# (arm, threads)
ARMS = [("quadratic", 1), ("quadratic", 8), ("divided", 1), ("divided", 8)]
BASE = 32
TIMEOUT_SECONDS = 1200


def cells():
    """Every cell of the grid, in the order of the first repetition."""
    out = []
    for field, dimension, row in ROWS:
        out.append({"field": field, "dimension": dimension, "row": row, "arm": "scalar",
                    "width": 1, "threads": 1})
        for width in WIDTHS:
            for arm, threads in ARMS:
                out.append({"field": field, "dimension": dimension, "row": row, "arm": arm,
                            "width": width, "threads": threads})
    return out


def command(binary, cell):
    return [binary, "--field", cell["field"], "--dimension", str(cell["dimension"]),
            "--width", str(cell["width"]), "--arm", cell["arm"], "--threads", str(cell["threads"]),
            "--base", str(BASE)]


def self_test():
    grid = cells()
    assert len(grid) == len(ROWS) * (1 + len(WIDTHS) * len(ARMS)) == 102
    assert len({json.dumps(c, sort_keys=True) for c in grid}) == len(grid)
    assert command("x", grid[1])[:5] == ["x", "--field", "goldilocks", "--dimension", "2401"]
    assert all(c["width"] == 1 for c in grid if c["arm"] == "scalar")
    print("run.py self-test: ok")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--bin")
    parser.add_argument("--commit")
    parser.add_argument("--out")
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--single-above", type=float, default=30.0)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test:
        return self_test()
    if not (args.bin and args.commit and args.out):
        parser.error("--bin, --commit and --out are required")
    grid = cells()
    single = set()
    with open(args.out, "a", encoding="utf-8") as out:
        for repetition in range(args.repeats):
            # Rotate the grid so that no arm always follows the same neighbour.
            shift = repetition * 7 % len(grid)
            for at, cell in enumerate(grid[shift:] + grid[:shift]):
                key = json.dumps(cell, sort_keys=True)
                if key in single:
                    continue
                load = os.getloadavg()[0]
                try:
                    done = subprocess.run(command(args.bin, cell), capture_output=True, text=True,
                                          timeout=TIMEOUT_SECONDS, check=False)
                    lines = [l for l in done.stdout.splitlines() if l.startswith("{")]
                    record = json.loads(lines[-1]) if lines else {"outcome": "no-reply"}
                    record["exit"] = done.returncode
                except subprocess.TimeoutExpired:
                    record = {"outcome": "timeout", "exit": None}
                record.update(row=cell["row"], commit=args.commit, repetition=repetition,
                              load_before=round(load, 2), cell=cell)
                out.write(json.dumps(record, sort_keys=True) + "\n")
                out.flush()
                if record.get("seconds", TIMEOUT_SECONDS) > args.single_above:
                    single.add(key)
                print(f"{repetition} {at + 1}/{len(grid)} {cell['row']} {cell['arm']} "
                      f"w={cell['width']} t={cell['threads']}: {record.get('seconds')}",
                      file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
