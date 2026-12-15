"""Median call_ns per (id, workers, arm) in runs.jsonl.gz, and whether every call agrees on the basis."""
import gzip
import json
import os
import statistics
from collections import defaultdict

root = os.path.dirname(os.path.abspath(__file__))
calls = defaultdict(list)
digests = defaultdict(set)
with gzip.open(os.path.join(root, "runs.jsonl.gz"), "rt") as records:
    for line in records:
        row = json.loads(line)
        if row.get("status") != "complete":
            continue
        key = (row["id"], row["workers"])
        arm = "on" if "-on-" in row["run"] else "off"
        calls[key + (arm,)].append(row["call_ns"] / 1e9)
        digests[key].add(row["basis_sha256"])

print("| id | w | off s (n) | on s (n) | on/off | digests equal |")
print("|---|--:|--:|--:|--:|---|")
for key in sorted(digests):
    off, on = calls.get(key + ("off",)), calls.get(key + ("on",))
    if not off or not on:
        continue
    a, b = statistics.median(off), statistics.median(on)
    print(
        f"| {key[0]} | {key[1]} | {a:.3f} ({len(off)}) | {b:.3f} ({len(on)}) | "
        f"{b / a:.3f} | {len(digests[key]) == 1} |"
    )
