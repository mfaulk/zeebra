#!/usr/bin/env python3
"""#2522's A/B records and the table its note quotes.

    ab.py extract JOB_DIRECTORY > ab.jsonl     one JSON line per attempt of the job's journal
    ab.py table ab.jsonl.gz JOB BASE ARM       the paired table of ARM against BASE in one job

The time is the Groebner call `m34_matrix` reports (`call_ns`). A ratio is the median, over the
repetitions, of BASE's time divided by ARM's in the same repetition. An attempt flagged by the
session verdict is left out of both arms.
"""
import gzip
import json
import statistics
import sys


def extract(directory):
    directory = directory.rstrip("/")
    manifest = json.load(open(directory + "/manifest.json"))
    commits = {arm["name"]: arm["commit"] for arm in manifest["arms"]}
    binaries = {arm["name"]: arm["sha256"] for arm in manifest["arms"]}
    job = directory.rsplit("/", 1)[-1]
    records = [json.loads(line) for line in open(directory + "/journal/journal.jsonl")]
    flagged = next(r["values"]["contamination"]["flagged"] for r in records if r["kind"] == "stop")
    for record in records:
        if record["kind"] != "exit":
            continue
        cell = record["cell"]
        with gzip.open(directory + "/journal/blobs/" + record["stdout"] + ".gz", "rt") as blob:
            lines = blob.read().strip().splitlines()
        out = json.loads(lines[-1]) if lines else {}
        attempt = f'{job}:{record["index"]}:0'
        print(json.dumps({
            "job": job, "index": record["index"], "instance": cell["instance"], "arm": cell["arm"],
            "rep": cell["rep"], "workers": cell["workers"], "commit": commits[cell["arm"]],
            "binary_sha256": binaries[cell["arm"]], "status": out.get("status"),
            "call_ns": out.get("call_ns"), "peak_rss_bytes": out.get("peak_rss_bytes"),
            "call_peak_rss_bytes": out.get("call_peak_rss_bytes"),
            "basis_sha256": out.get("basis_sha256"), "contaminated": attempt in flagged,
            "reasons": flagged.get(attempt, []),
        }, sort_keys=True))


def table(path, job, base, arm):
    rows, digests, commits, rss = {}, {}, {}, {}
    for line in gzip.open(path, "rt"):
        r = json.loads(line)
        if r["job"] != job or r["call_ns"] is None:
            continue
        rows.setdefault(r["instance"], {}).setdefault(r["rep"], {})[r["arm"]] = (r["call_ns"] / 1e6, r["contaminated"])
        digests.setdefault(r["instance"], set()).add(r["basis_sha256"])
        commits[r["arm"]] = r["commit"][:8]
        rss.setdefault((r["instance"], r["arm"]), []).append(r["call_peak_rss_bytes"] / 2**30)

    def ms(x):
        return f"{x:,.0f}" if x >= 100 else f"{x:.2f}"

    print(f"| Row | `{commits[base]}` ms | `{commits[arm]}` ms | ratio | range | pairs | peak GiB, base → arm | one digest |")
    print("|---|---:|---:|---:|---|---:|---|---|")
    for instance, reps in rows.items():
        clean = [r for r in reps.values() if base in r and arm in r and not r[base][1] and not r[arm][1]]
        if not clean:
            continue
        pairs = [r[base][0] / r[arm][0] for r in clean]
        peak = f"{statistics.median(rss[(instance, base)]):.2f} → {statistics.median(rss[(instance, arm)]):.2f}"
        print(f"| `{instance}` | {ms(statistics.median(r[base][0] for r in clean))} "
              f"| {ms(statistics.median(r[arm][0] for r in clean))} | {statistics.median(pairs):.3f} "
              f"| {min(pairs):.3f} to {max(pairs):.3f} | {len(pairs)} | {peak} | {'yes' if len(digests[instance]) == 1 else 'NO'} |")


if __name__ == "__main__":
    if sys.argv[1] == "extract":
        extract(sys.argv[2])
    else:
        table(sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5])
