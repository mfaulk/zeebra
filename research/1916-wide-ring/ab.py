#!/usr/bin/env python3
"""The #1916 and #2339 development A/B records, and the tables the notes quote.

    ab.py extract JOB_DIRECTORY...          one JSON line per attempt of each bench-job journal
    ab.py table RECORDS JOB BASE ARM        the paired table of ARM against BASE in one job

The time is the Groebner call the driver reports (`call_ns`). A ratio is the median over the
repetitions of BASE's time over ARM's in that repetition; an attempt the job flagged as
contaminated is left out of both.
"""
import gzip
import json
import statistics
import sys


def find(node, key):
    if isinstance(node, dict):
        if key in node:
            return node[key]
        for value in node.values():
            found = find(value, key)
            if found is not None:
                return found
    return None


def extract(directories):
    for directory in directories:
        journal = directory.rstrip("/") + "/journal/"
        manifest = json.load(open(directory.rstrip("/") + "/manifest.json"))
        commits = {arm["name"]: arm["commit"] for arm in manifest["arms"]}
        binaries = {arm["name"]: arm["sha256"] for arm in manifest["arms"]}
        job = directory.rstrip("/").rsplit("/", 1)[-1]
        for line in open(journal + "journal.jsonl"):
            record = json.loads(line)
            if record["kind"] != "exit":
                continue
            cell, metadata = record["cell"], record["metadata"]
            with gzip.open(journal + "blobs/" + record["stdout"] + ".gz", "rt") as blob:
                lines = blob.read().strip().splitlines()
            out = json.loads(lines[-1]) if lines else {}
            verdict = metadata["contamination"]["verdict"]
            print(json.dumps({
                "job": job, "mode": manifest["mode"], "index": record["index"],
                "instance": cell["instance"], "arm": cell["arm"], "rep": cell["rep"],
                "workers": cell["workers"], "commit": commits[cell["arm"]],
                "binary_sha256": binaries[cell["arm"]],
                "task": find(out, "task"), "status": find(out, "status"),
                "call_ns": find(out, "call_ns"), "basis_sha256": find(out, "basis_sha256"),
                "point_sha256": find(out, "point_sha256"),
                "contaminated": bool(verdict["contaminated"]), "reasons": verdict["reasons"],
            }, sort_keys=True))


def table(records, job, base, arm):
    rows, digests, commits = {}, {}, {}
    opener = gzip.open if records.endswith(".gz") else open
    for line in opener(records, "rt"):
        r = json.loads(line)
        if r["job"] != job or r["call_ns"] is None:
            continue
        rows.setdefault(r["instance"], {}).setdefault(r["rep"], {})[r["arm"]] = (r["call_ns"] / 1e6, r["contaminated"])
        digests.setdefault(r["instance"], set()).add(r["basis_sha256"] or r["point_sha256"])
        commits[r["arm"]] = r["commit"][:8]

    def ms(x):
        return f"{x:,.0f}" if x >= 100 else f"{x:.2f}"

    print(f"| Row | `{commits[base]}` ms | `{commits[arm]}` ms | ratio | range | pairs | one digest |")
    print("|---|---:|---:|---:|---|---:|---|")
    for instance, reps in rows.items():
        clean = [r for r in reps.values() if base in r and arm in r and not r[base][1] and not r[arm][1]]
        if not clean:
            continue
        pairs = [r[base][0] / r[arm][0] for r in clean]
        print(f"| `{instance}` | {ms(statistics.median(r[base][0] for r in clean))} "
              f"| {ms(statistics.median(r[arm][0] for r in clean))} | {statistics.median(pairs):.3f} "
              f"| {min(pairs):.3f} to {max(pairs):.3f} | {len(pairs)} | {'yes' if len(digests[instance]) == 1 else 'NO'} |")


if __name__ == "__main__":
    if len(sys.argv) >= 3 and sys.argv[1] == "extract":
        extract(sys.argv[2:])
    elif len(sys.argv) == 6 and sys.argv[1] == "table":
        table(*sys.argv[2:])
    else:
        sys.exit(__doc__)
