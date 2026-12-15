#!/usr/bin/env python3
"""Compare team occupancy with M42 and optionally price paired counter overhead (#1953)."""
import argparse
import json
import re
import sys
from fractions import Fraction
from statistics import median

from bench_team import account, count, team_size


def cells(stream, *, enabled=True, workers=None):
    groups = {}
    for n, line in enumerate(stream, 1):
        if not line.strip():
            continue
        try:
            row = json.loads(line)
            size = count(row, "workers")
            if workers is not None and size != workers:
                continue
            for field in ("id", "job", "arm", "commit", "engine", "binary_sha256"):
                if not isinstance(row[field], str) or not row[field]:
                    raise ValueError(f"missing {field}")
            key = (row["id"], size)
            rep = count(row, "rep")
            if not size or team_size(row) != size or not count(row, "call_ns"):
                raise ValueError("invalid team or call duration")
            if row["status"] != "complete" or row["flagged"] is not False:
                raise ValueError("incomplete or contaminated attempt")
            if not re.fullmatch("[0-9a-f]{64}", row["basis_sha256"]):
                raise ValueError("invalid basis digest")
            if enabled:
                result = account(row)
                if not result["totals"]["seats_ns"]:
                    raise ValueError("zero measured capacity")
                row["account"] = result
            elif row.get("team_idle") is not None:
                raise ValueError("off attempt contains counters")
            group = groups.setdefault(key, {})
            if rep in group:
                raise ValueError(f"duplicate {key} repetition {rep}")
            group[rep] = row
        except (ValueError, TypeError, KeyError) as exc:
            raise ValueError(f"{stream.name}:{n}: {exc}") from exc
    if not groups:
        raise ValueError(f"{stream.name}: no matching attempts")
    return groups


def shares(group):
    # Match research/1798-team-idle/table.py, including the lower median for two runs.
    row = sorted(group.values(), key=lambda r: r["call_ns"])[(len(group) - 1) // 2]
    totals = row["account"]["totals"]
    return row["rep"], {k: Fraction(totals[k + "_ns"], totals["seats_ns"])
                        for k in ("busy", "waiting", "empty")}


def overhead(on, off):
    if on.keys() != off.keys():
        raise ValueError("unpaired repetitions")
    ratios = []
    for rep, row in sorted(on.items()):
        other = off[rep]
        if row["arm"] == other["arm"]:
            raise ValueError(f"repetition {rep}: expected distinct on and off arms")
        for key in ("job", "lane", "binary_sha256", "commit", "engine", "route", "mode"):
            if not row[key] or row[key] != other[key]:
                raise ValueError(f"repetition {rep}: unmatched {key}")
        ratios.append(Fraction(row["call_ns"], other["call_ns"]))
    ratio = median(ratios)
    return dict(overhead_pct=float(100 * (ratio - 1)), overhead_ok=ratio < Fraction(201, 200),
                paired_ratios=list(map(float, ratios)))


def compare(reference, on, off=None):
    for group in (on, off):
        if group is not None and group.keys() != reference.keys():
            raise ValueError(f"unmatched cells: {sorted(group.keys() ^ reference.keys())}")
    for key, group in sorted(on.items()):
        base = reference[key]
        arms = [base, group] + ([] if off is None else [off[key]])
        if len({r["basis_sha256"] for arm in arms for r in arm.values()}) != 1:
            raise ValueError(f"{key}: basis digest mismatch")
        for arm in arms:
            if len({(r["engine"], r["arm"], r["job"], r["binary_sha256"]) for r in arm.values()}) != 1:
                raise ValueError(f"{key}: mixed jobs, arms or binaries")
        ref_rep, before = shares(base)
        rep, after = shares(group)
        delta = {k: 100 * (after[k] - before[k]) for k in before}
        bad_cpu = sorted(i for i, r in group.items() if not r["account"]["cpu_ok"])
        out = dict(id=key[0], workers=key[1], reference_rep=ref_rep, rep=rep,
                   job=group[rep]["job"], arm=group[rep]["arm"], commit=group[rep]["commit"],
                   basis_sha256=group[rep]["basis_sha256"], repetitions=sorted(group),
                   shares={k: float(v) for k, v in after.items()},
                   delta_pp={k: float(v) for k, v in delta.items()},
                   shares_ok=all(abs(v) <= 2 for v in delta.values()), cpu_failures=bad_cpu)
        if off is not None:
            out.update(overhead(group, off[key]))
        yield out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("reference", type=argparse.FileType("r"))
    p.add_argument("on", type=argparse.FileType("r"))
    p.add_argument("--off", type=argparse.FileType("r"))
    p.add_argument("--workers", type=int, help="restrict all inputs to one worker count")
    args = p.parse_args()
    try:
        ref = cells(args.reference, workers=args.workers)
        on = cells(args.on, workers=args.workers)
        off = cells(args.off, enabled=False, workers=args.workers) if args.off else None
        results = list(compare(ref, on, off))
    except (ValueError, KeyError, TypeError) as exc:
        p.error(str(exc))
    for row in results:
        print(json.dumps(row))
    return int(any(not row["shares_ok"] or row["cpu_failures"] or
                   not row.get("overhead_ok", True) for row in results))


if __name__ == "__main__":
    sys.exit(main())
