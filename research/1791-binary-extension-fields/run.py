#!/usr/bin/env python3
"""#1791: every row at GF(16), GF(256) and GF(31), Zeebra's arms then Singular and M4GB.

    python3 research/1791-binary-extension-fields/run.py <binary_extension_rows> <workdir> \
        > research/1791-binary-extension-fields/rows.jsonl

`binary_extension_rows` is `rows.rs` built as an example (README). For each (row, field) it runs
Zeebra's arms in one process and writes the comparands' inputs; then Singular `std` under
`option(redSB)` (the script checks its basis at the planted point itself) and M4GB at one thread,
whose basis file is read back and checked against the point when it is linear. One line per
(row, field, engine, repetition). Wall clocks are process walls taken here, except Singular's
`ms`, which is its `rtimer` around `std` alone. Development figures on a shared laptop.
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

ROWS = ["mq-n8-m16-s1", "mq-n10-m20-s1", "mq-n12-m24-s1", "mq-n14-m28-s1",
        "ks-m5-n5-k4-r2-s1", "ks-m6-n6-k5-r3-s1"]
FIELDS = {"gf16": 16, "gf256": 256, "gf31": 31}
ENGINES = {"gf16": "f4,adaptive,sig", "gf256": "f4,adaptive,sig", "gf31": "f4,adaptive,sig,sig-lane16"}
M4GB = Path(os.environ.get("ZEEBRA_EXT_PREFIX", Path.home() / ".local/opt/zeebra-ext")) / "bin"
REPS = int(os.environ.get("REPS", "1"))


def variables(row):
    v = [int(p[1:]) for p in row.split("-")[1:]]
    return v[0] if row.startswith("mq-") else v[2] + v[3] * (v[1] - v[3])


def m4gb(stem, field, n, point, work):
    binary = M4GB / f"m4gb_n{n}_gf{FIELDS[field]}"
    if not binary.exists():
        return dict(status="not-built", binary=binary.name)
    out = work / f"{stem}.m4gb.out"
    clock = time.perf_counter_ns()
    run = subprocess.run([str(binary), "-s", "--default", "--loglevel", "1", "--nrthreads", "1",
                          "-i", str(work / "in" / f"{stem}.m4gb"), "-o", str(out)],
                         capture_output=True, text=True, timeout=900)
    wall = time.perf_counter_ns() - clock
    if run.returncode != 0:
        return dict(status="failed", wall_ns=wall, error=(run.stderr or run.stdout)[-300:])
    lines = [l.strip() for l in out.read_text().splitlines() if l.strip()]
    linear = all("^" not in l and l.count("*") == 0 and l.count("x") == 1 for l in lines)
    status = "complete"
    if linear and len(lines) == n:
        q = FIELDS[field]
        found = {}
        for l in lines:
            var, _, const = l.partition("+")
            c = int(const.strip()) if const.strip() else 0
            # x + c = 0: x = c in characteristic two, −c mod q otherwise.
            found[int(var.strip()[1:])] = c if q in (16, 256) else (-c) % q
        status = "verified" if [found.get(i + 1) for i in range(n)] == point else "WRONG"
    cpu = next((float(l.split(":")[1].split()[0]) for l in run.stdout.splitlines()
                if l.startswith("Total CPU time")), None)
    return dict(status=status, wall_ns=wall, basis=len(lines), linear=linear, cpu_s=cpu)


def singular(stem, work):
    clock = time.perf_counter_ns()
    run = subprocess.run(["Singular", "-q", str(work / "in" / f"{stem}.sing")],
                         capture_output=True, text=True, timeout=900)
    wall = time.perf_counter_ns() - clock
    try:
        reply = json.loads(run.stdout.strip().splitlines()[-1])
    except (IndexError, ValueError):
        return dict(status="failed", wall_ns=wall, error=run.stdout[-300:] + run.stderr[-300:])
    status = "verified" if reply["vanishes"] else "WRONG"
    return dict(status=status, wall_ns=wall, std_ms=reply["ms"], basis=reply["basis"],
                linear=bool(reply["linear"]))


def main():
    binary, work = sys.argv[1], Path(sys.argv[2])
    (work / "in").mkdir(parents=True, exist_ok=True)
    rows = sys.argv[3].split(",") if len(sys.argv) > 3 else ROWS
    for rep in range(REPS):
        for row in rows:
            n = variables(row)
            for field in FIELDS:
                stem = f"{row}@{field}"
                zeebra = subprocess.run([binary, "--field", field, "--row", row, "--engine",
                                         ENGINES[field], "--emit", str(work / "in")],
                                        capture_output=True, text=True, check=True)
                for line in zeebra.stdout.splitlines():
                    print(json.dumps(dict(json.loads(line), repetition=rep)), flush=True)
                point = [int(v) for v in (work / "in" / f"{stem}.point").read_text().split()]
                base = dict(row=row, field=field, variables=n, repetition=rep)
                print(json.dumps(dict(base, engine="singular", **singular(stem, work))), flush=True)
                print(json.dumps(dict(base, engine="m4gb", **m4gb(stem, field, n, point, work))),
                      flush=True)


if __name__ == "__main__":
    main()
