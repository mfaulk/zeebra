#!/usr/bin/env python3
"""Score a fixed-budget point panel. See docs/research/point-attempts.md (#1995)."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
import json
import math
from pathlib import Path
import statistics
import sys

from research_records import iter_jsonl


@dataclass(frozen=True)
class Attempt:
    result: str
    wall: float | None
    check: float | None
    retries: int | None


def number(x):
    if type(x) not in (float, int) or not math.isfinite(x) or x < 0:
        raise ValueError(f"invalid time {x!r}")
    return x


def attempt(r, budget):
    if r["status"] == "not-run":
        return Attempt("not-run", None, None, None)
    wall = number(r["wall_ms"])
    check = r.get("charged_ms", {}).get("verification")
    if check is not None and number(check) > wall:
        raise ValueError("verification exceeds wall")
    retries = r.get("retries")
    if retries is not None and (type(retries) is not int or retries < 0):
        raise ValueError("invalid retries")
    status = r["status"]
    if status in ("completed-verified", "completed-unverified"):
        if wall > budget:
            result = "timeout"
        elif r.get("outcome") == "no-base-field-point":
            result = "none" if status == "completed-verified" and r.get("certified") is True else "uncertified"
        elif r.get("accepted") is False:
            result = "rejected"
        elif (status == "completed-verified" and r.get("outcome") == "verified-point"
              and r.get("accepted") is True):
            result = "found"
        else:
            result = "unverified"
    elif status in ("timeout", "memory-refusal", "rss-limit", "unsupported", "process-failure",
                    "incorrect-output", "not-run", "bound"):
        result = status
    else:
        raise ValueError(f"unknown status {status!r}")
    return Attempt(result, wall, check, retries)


def add(a, b):
    return None if a is None or b is None else a + b


def policy(r, budget):
    first = attempt(r, budget)
    if first.result in ("found", "none", "not-run") or first.wall >= budget:
        return first
    if "fallback" not in r:
        raise ValueError("missing measured fallback")
    second = attempt(r["fallback"], budget - first.wall)
    return Attempt(second.result, add(first.wall, second.wall), add(first.check, second.check),
                   add(first.retries, add(1, second.retries)))


def wilson(k, n):
    z = 1.959963984540054
    p = k / n
    center = k + z*z/2
    delta = z * math.sqrt(k*(1-p) + z*z/4)
    lo, hi = (max(0, center-delta)/(n+z*z), min(1, (center+delta)/(n+z*z)))
    return f"{p:.3f} [{lo:.3f},{hi:.3f}]"


COLUMNS = ["N", "found", "none", "unknown", "p [95%]", "found ms", "PAR-2", "PAR-10",
           "restart ms", "none ms", "check ms", "retries"]


def metrics(rows, budget, independent=False):
    found = [a.wall for a in rows if a.result == "found"]
    none = [a.wall for a in rows if a.result == "none"]
    stops = Counter(a.result for a in rows if a.result not in ("found", "none"))
    n, k = len(rows), len(found)

    def median(values):
        return f"{statistics.median(values):.6g}" if values and None not in values else "-"

    def par(factor):
        return f"{(sum(found) + (n-k)*factor*budget)/n:.6g}"

    retries = [a.retries for a in rows]
    return [n, k, len(none), ", ".join(f"{s}={stops[s]}" for s in sorted(stops)) or "-",
            wilson(k, n), median(found), par(2), par(10),
            f"{sum(a.wall for a in rows)/k:.6g}" if independent and k and "not-run" not in stops else "-",
            median(none), median([a.check for a in rows]), sum(retries) if None not in retries else "-"]


def table(columns, rows):
    def line(fields):
        return "| " + " | ".join(str(v).replace("|", r"\|") for v in fields) + " |"
    return "\n".join(line(row) for row in [columns, ["---"] * len(columns), *rows])


def records(path):
    if path.suffix == ".json":
        doc = json.loads(path.read_text(encoding="utf-8"))
        return doc["selection"] if isinstance(doc, dict) else doc
    return iter_jsonl(path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("path", type=Path, help="bench-job report.json or selection JSONL[.gz]")
    parser.add_argument("--budget-ms", type=float, required=True)
    parser.add_argument("--independent", action="store_true", help="assert fresh independent draws")
    parser.add_argument("--fallback", action="store_true", help="also score measured fallback")
    args = parser.parse_args()
    try:
        budget = number(args.budget_ms)
        if not budget:
            raise ValueError("zero budget")
        groups = defaultdict(list)
        for r in records(args.path):
            key = (r["instance"], r["arm"], r["workers"])
            groups[key + ("direct",)].append(attempt(r, budget))
            if args.fallback:
                groups[key + ("fallback",)].append(policy(r, budget))
        if not groups:
            raise ValueError("empty panel")
        rows = [list(key) + metrics(group, budget, args.independent)
                for key, group in sorted(groups.items())]
        print(table(["instance", "arm", "workers", "policy"] + COLUMNS, rows))
        return int(any(a.result not in ("found", "none") for g in groups.values() for a in g))
    except (ValueError, KeyError, TypeError, AttributeError, OSError, EOFError, OverflowError) as exc:
        print(f"point_score: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
