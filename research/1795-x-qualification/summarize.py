#!/usr/bin/env python3
"""Records and tables of the 56-worker arm's qualification (#1795).

`extract JOB_DIR...` reads each job's journal and prints one JSON line per attempt.
`tables RECORDS` prints the note's tables from `runs.jsonl.gz`.
"""

import argparse
import gzip
import json
import statistics
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = next(parent for parent in HERE.parents if (parent / "tools" / "research_records").is_dir())
sys.path.insert(0, str(ROOT / "tools"))
from research_records import iter_jsonl, sha256_file  # noqa: E402

OUTSIDE = ("compiler", "Runner.Worker", "benchlock owner", "rest load", "bench foreign", "sibling")


def blob(journal, digest):
    with gzip.open(journal / "blobs" / f"{digest}.gz", "rt") as f:
        return json.load(f)


def extract(job_dir):
    journal = job_dir / "journal"
    verdicts, exits = {}, {}
    for line in (journal / "journal.jsonl").read_text().splitlines():
        r = json.loads(line)
        if r.get("kind") == "verdict":
            verdicts[r["index"]] = r["status"]
        elif r.get("kind") == "exit":
            exits[r["index"]] = r
    for index in sorted(exits):
        r = exits[index]
        m, cell = r["metadata"], r["cell"]
        c = m["contamination"]
        metrics, verdict = c["metrics"], c["verdict"]
        try:
            reply = blob(journal, r["stdout"])
        except (OSError, ValueError):
            reply = {}
        yield dict(
            job=job_dir.name, attempt=m["attempt_id"], rep=cell["rep"], workers=cell["workers"],
            status=verdicts.get(index), mask=m["cpus"], session=m.get("session"),
            process_wall_s=m["process_wall_ns"] / 1e9, call_s=(reply.get("call_ns") or 0) / 1e9 or None,
            route=reply.get("route"), team=reply.get("team"), affinity=reply.get("affinity"),
            basis_sha256=reply.get("basis_sha256"),
            solver_peak_rss_bytes=m.get("solver_peak_rss_bytes"),
            cgroup_peak_bytes=(m.get("cgroup") or {}).get("memory_peak_bytes"),
            cpu_seconds=m.get("cpu_seconds"), harness_cpu_seconds=m.get("harness_cpu_seconds"),
            effective_khz=(m.get("perf") or {}).get("effective_khz"), clock_source=c.get("clock_source"),
            mode_wait=m.get("mode_wait"), load_start=m.get("load_start"),
            contaminated=None if verdict is None else verdict["contaminated"],
            reasons=None if verdict is None else verdict["reasons"],
            notes=None if verdict is None else verdict["notes"],
            rest_load=metrics.get("rest_load"), load1=metrics.get("load1"),
            bench_foreign=metrics.get("bench_foreign"),
            sibling_busy_max=max(metrics.get("sibling_busy", {}).values(), default=None),
            compilers=metrics.get("compilers"), runner_workers=metrics.get("runner_workers"),
            benchlock_owners=metrics.get("benchlock_owners"), ccd_load=metrics.get("ccd_load"))


def flagged(row):
    """The note's §1.2: contaminated, unjudged, or not a completed attempt with a digest."""
    return row["contaminated"] is not False or row["status"] != "ok" or not row["basis_sha256"]


def spread(values):
    return (max(values) - min(values)) / statistics.median(values)


def gib(n):
    return "–" if n is None else f"{n / 2**30:.2f}"


def clock(row):
    """perf's cycle clock in MHz, or the source that stood in for it."""
    khz = row["effective_khz"]
    return f"{khz / 1000:.0f}" if khz else str(row["clock_source"])


def tables(path):
    rows = list(iter_jsonl(path))
    print(f"Records: `{path.name}`, {len(rows)} attempts, SHA-256 `{sha256_file(path)}`.\n")
    print("| Attempt | Workers | Status | Flagged | Process wall, s | Call, s | Solver peak, GiB | Cgroup peak, GiB "
          "| `rest_load` | `load1` | Bench foreign | Worst sibling | Mode wait, s | Clock, MHz |")
    print("|---|--:|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|")
    for r in rows:
        why = "; ".join(r["reasons"] or []) if flagged(r) else ""
        print(f"| `{r['attempt']}` | {r['workers']} | {r['status']} | {'**yes**: ' + why if flagged(r) else 'no'} "
              f"| {r['process_wall_s']:.2f} | {r['call_s']:.2f} | {gib(r['solver_peak_rss_bytes'])} "
              f"| {gib(r['cgroup_peak_bytes'])} | {r['rest_load']:.2f} | {r['load1']:.2f} "
              f"| {100 * r['bench_foreign']:.2f}% | {100 * r['sibling_busy_max']:.2f}% "
              f"| {r['mode_wait']['waited_seconds']:.0f} | {clock(r)} |")
    print()
    print("| Job | Workers | Unflagged of | Median wall, s | Min–max, s | Spread | Median call, s | Call spread "
          "| Largest solver peak, GiB | Digests |")
    print("|---|--:|--:|--:|--:|--:|--:|--:|--:|---|")
    for job in sorted({r["job"] for r in rows}):
        for workers in sorted({r["workers"] for r in rows}):
            cell = [r for r in rows if r["job"] == job and r["workers"] == workers]
            clean = [r for r in cell if not flagged(r)]
            if not clean:
                print(f"| `{job}` | {workers} | 0 of {len(cell)} | – | – | – | – | – | – | – |")
                continue
            walls = [r["process_wall_s"] for r in clean]
            calls = [r["call_s"] for r in clean]
            digests = sorted({r["basis_sha256"][:12] for r in cell if r["basis_sha256"]})
            print(f"| `{job}` | {workers} | {len(clean)} of {len(cell)} | {statistics.median(walls):.2f} "
                  f"| {min(walls):.2f}–{max(walls):.2f} | {100 * spread(walls):.2f}% | {statistics.median(calls):.2f} "
                  f"| {100 * spread(calls):.2f}% | {gib(max(r['solver_peak_rss_bytes'] for r in clean))} "
                  f"| {', '.join(f'`{d}`' for d in digests)} |")
    print()
    print("| Job | Repetition | 56 ÷ 32 process wall | 56 ÷ 32 call | 56 ÷ 32 solver peak |")
    print("|---|--:|--:|--:|--:|")
    for job in sorted({r["job"] for r in rows}):
        pairs = []
        for rep in sorted({r["rep"] for r in rows if r["job"] == job}):
            by = {r["workers"]: r for r in rows if r["job"] == job and r["rep"] == rep and not flagged(r)}
            if 32 in by and 56 in by:
                pair = tuple(by[56][k] / by[32][k] for k in ("process_wall_s", "call_s", "solver_peak_rss_bytes"))
                pairs.append(pair)
                print(f"| `{job}` | {rep} | {pair[0]:.3f} | {pair[1]:.3f} | {pair[2]:.3f} |")
        if pairs:
            med = [statistics.median(p[i] for p in pairs) for i in range(3)]
            print(f"| `{job}` | median of {len(pairs)} | {med[0]:.3f} | {med[1]:.3f} | {med[2]:.3f} |")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("extract").add_argument("jobs", nargs="+", type=Path)
    sub.add_parser("tables").add_argument("record", nargs="?", type=Path, default=HERE / "runs.jsonl.gz")
    args = parser.parse_args()
    if args.command == "extract":
        for job in args.jobs:
            for row in extract(job):
                print(json.dumps(row, sort_keys=True))
    else:
        tables(args.record)


if __name__ == "__main__":
    main()
