#!/usr/bin/env python3
"""Tables from `ab.sh` records: `summarize.py <baseline-arm> <records.jsonl[.gz]>...`.

Per row and arm: median `call_ns`, its min-max spread, and the paired ratio against the baseline
arm (median over repetitions of candidate / baseline within one repetition, with the range of
those per-repetition ratios). Fails if any two arms of a row disagree on `basis_sha256`."""
import collections
import gzip
import json
import statistics
import sys

baseline = sys.argv[1]
for path in sys.argv[2:]:
    opener = gzip.open if path.endswith(".gz") else open
    rows = collections.defaultdict(lambda: collections.defaultdict(dict))
    digests = collections.defaultdict(set)
    loads = []
    for line in opener(path, "rt"):
        d = json.loads(line)
        assert d["status"] == "complete", d
        key = (d["id"], d["workers"])
        rows[key][d["arm"]][d["rep"]] = d["call_ns"] / 1e9
        digests[key].add(d["basis_sha256"])
        loads.append(d["load"])
    print(f"\n### {path.split('/')[-1]} (load average at start: {min(loads):.1f}-{max(loads):.1f})\n")
    print("| Row | Workers | Arm | Median s | Min-max s | Ratio to baseline | Ratio range |")
    print("|---|---:|---|---:|---|---:|---|")
    for (row, workers), arms in rows.items():
        assert len(digests[(row, workers)]) == 1, f"digest mismatch on {row}"
        for arm, times in arms.items():
            values = sorted(times.values())
            ratios = sorted(times[r] / arms[baseline][r] for r in times if r in arms[baseline])
            print(
                f"| `{row}` | {workers} | {arm} | {statistics.median(values):.3f} "
                f"| {values[0]:.3f}-{values[-1]:.3f} | {statistics.median(ratios):.3f} "
                f"| {ratios[0]:.3f}-{ratios[-1]:.3f} |"
            )
