#!/usr/bin/env python3
"""Derive stage thread-time columns and check every team_idle JSONL reply (#1953)."""
import argparse
import json
import sys

SPINS = ("announcement", "final", "helpers")


def count(obj, key):
    value = obj[key]
    if type(value) is not int or value < 0:
        raise ValueError(f"expected nonnegative integer {key}")
    return value


def columns(stage, workers):
    if not isinstance(stage["stage"], str) or not stage["stage"]:
        raise ValueError("expected a stage name")
    wall = count(stage, "wall_ns")
    seats = wall * workers
    # A caller joining a full team overlaps the last worker's seat.
    spare = seats - wall - count(stage, "seated_ns")
    join = count(stage, "join_wait_ns")
    if join > wall:
        raise ValueError("caller join exceeds stage wall")
    join += min(spare, 0)
    if join < 0:
        raise ValueError("seated time exceeds capacity even after netting join")
    empty = max(spare, 0)
    spin = sum(count(stage, k + "_wait_ns") for k in SPINS)
    waiting = spin + join + count(stage, "work_wait_ns") + count(stage, "barrier_wait_ns")
    busy = count(stage, "busy_ns")
    if waiting + empty != count(stage, "idle_ns") or busy + waiting + empty != seats:
        raise ValueError(f"inconsistent thread time in {stage['stage']}")
    return dict(stage=stage["stage"], wall_ns=wall, seats_ns=seats, busy_ns=busy,
                waiting_ns=waiting, empty_ns=empty, spinning_ns=spin)


def team_size(row):
    # A forced conventional solve has no dispatch decision and emits team: null.
    if "team" not in row or (row["team"] is None and row["engine"] in ("f4", "cap16")):
        return count(row, "workers")
    return count(row, "team")


def account(row):
    idle = row["team_idle"]
    workers = count(idle, "workers")
    if not workers or workers != team_size(row):
        raise ValueError("inconsistent team size")
    stages = [columns(s, workers) for s in idle["stages"]]
    if not stages or len({s["stage"] for s in stages}) != len(stages):
        raise ValueError("missing or duplicate stages")
    totals = {k: sum(s[k] for s in stages) for k in stages[0] if k != "stage"}
    for key in ("wall_ns", "busy_ns", "spinning_ns"):
        if totals[key] != count(idle, key):
            raise ValueError(f"stage sum disagrees with {key}")
    if totals["waiting_ns"] + totals["empty_ns"] != count(idle, "idle_ns"):
        raise ValueError("stage sum disagrees with idle_ns")
    cpu = row["call_cpu_ns"]
    if cpu is not None:
        count(row, "call_cpu_ns")
    charged = totals["busy_ns"] + totals["spinning_ns"]
    identity = {k: row[k] for k in ("job", "arm", "rep", "commit", "basis_sha256") if k in row}
    return dict(id=row["id"], engine=row["engine"], team=workers, **identity,
                call_cpu_ns=cpu, cpu_ratio=charged / cpu if cpu else None,
                cpu_ok=100 * abs(charged - cpu) <= 2 * cpu if cpu else None,
                totals=totals, stages=stages)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=argparse.FileType("r"))
    parser.add_argument("--check", action="store_true",
                        help="fail for unavailable CPU or a deviation above 2%%")
    args = parser.parse_args()
    failed = False
    for stream in args.files:
        seen = False
        for line, text in enumerate(stream, 1):
            if not text.strip():
                continue
            seen = True
            where = f"{stream.name}:{line}"
            try:
                result = account(json.loads(text))
            except (ValueError, TypeError, KeyError) as error:
                parser.error(f"{where}: {error}")
            print(json.dumps(dict(source=where, **result)))
            if args.check and not result["cpu_ok"]:
                print(f"{where}: {result['id']} CPU ratio {result['cpu_ratio']}", file=sys.stderr)
                failed = True
        if not seen:
            parser.error(f"{stream.name}: no attempts")
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
