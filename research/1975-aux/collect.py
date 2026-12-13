"""Measure each arity in its own process and check points in the input ring."""
import json
import subprocess
import sys
from pathlib import Path
from time import perf_counter_ns

from sweep import SOLVE, cases, evaluate, recover, write
from research_records import sha256_file


def attempt(binary, path, original, keep, lift, p):
    result = subprocess.run(["/usr/bin/time", "-l", binary, path], capture_output=True,
                            text=True, timeout=120, check=True)
    run = {"rss": next(int(line.split()[0]) for line in result.stderr.splitlines()
                       if "maximum resident set size" in line)}
    for line in result.stdout.splitlines():
        tag, raw = line.split(" ", 1)
        if tag == "point":
            start = perf_counter_ns()
            point = recover(original, keep, lift, json.loads(raw), p)
            run.update(verify=perf_counter_ns()-start, outcome="point",
                       point=[point[i] for i in range(len(point))])
        else:
            run[tag] = int(raw) if raw.isdigit() else raw
    assert ("stop" in run) != ("outcome" in run)
    return run


def collect(work):
    panel = []
    systems = {}
    records = []
    for rec, rows, original, keep, lift, p in cases(work):
        records.append(rec)
        if rec["name"] in SOLVE:
            binary = work / f"solve{len(keep)}"
            path = work / f'{len(keep)}-{rec["cap"]}-{rec["fill"]}.txt'
            write(path, rows, keep)
            rec.update(binary=sha256_file(binary), system=sha256_file(path), runs=[])
            systems[path] = rows
            panel.append((rec, (binary, path, original, keep, lift, p)))
    for order in [panel, reversed(panel)]:
        for rec, args in order:
            print(rec["name"], rec["cap"], rec["fill"], file=sys.stderr, flush=True)
            run = attempt(*args)
            rec["runs"].append(run)
            print(json.dumps(run), file=sys.stderr, flush=True)
    # Check even a refused solve when another arm returned a witness.
    witnesses = {rec["name"]: run["point"] for rec, _ in panel
                 for run in rec["runs"] if "point" in run}
    for rec, (_, path, original, keep, lift, p) in panel:
        if rec["name"] in witnesses:
            full = witnesses[rec["name"]]
            assert all(evaluate(row, full, p) == 0 for row in systems[path])
            lifted = recover(original, keep, lift, [full[v] for v in keep], p)
            assert lifted == dict(enumerate(full))
            rec["roundtrip"] = True
    for rec in records:
        print(json.dumps(rec))


if __name__ == "__main__":
    collect(Path(sys.argv[1]).resolve())
