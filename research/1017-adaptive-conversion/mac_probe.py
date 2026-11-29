#!/usr/bin/env python3
"""#1017 laptop probe: every conversion arm on the zero-dimensional ladders, n repetitions.

Development figures only (macOS, unpinned, one worker). Usage:
    mac_probe.py BINARY COMMIT OUT.jsonl [REPS [ARM,ARM...]]
Arms rotate within each repetition so drift spreads across them.
"""
import json
import subprocess
import sys

ROWS = [
    "katsura-6", "katsura-7", "katsura-9", "katsura-10", "katsura-11", "katsura-12",
    "cyclic-6", "cyclic-7",
    "pquad-9-1", "pquad-10-1", "pquad-11-1",
    "wd-4-6", "wd-4-8", "wdsq-4-6", "wdcu-3-8", "wdns-4-6", "wdnr-4-6",
]
ARMS = ["probe", "adaptive", "wiedemann", "classical", "shape"]


def main():
    binary, commit, out = sys.argv[1:4]
    reps = int(sys.argv[4]) if len(sys.argv) > 4 else 3
    wanted = sys.argv[5].split(",") if len(sys.argv) > 5 else ARMS
    with open(out, "a") as sink:
        for row in ROWS:
            for rep in range(reps):
                arms = ARMS[rep % len(ARMS):] + ARMS[:rep % len(ARMS)]
                arms = [a for a in arms if a in wanted]
                for arm in arms:
                    if arm == "probe" and rep > 0:
                        continue  # the probe's counts are deterministic
                    run = subprocess.run(
                        [binary, "--family", row, "--arm", arm, "--budget", "lifted"],
                        capture_output=True, text=True,
                    )
                    record = {"row": row, "arm": arm, "rep": rep, "commit": commit,
                              "machine": "m4pro-macos-unpinned", "rc": run.returncode}
                    try:
                        record["report"] = json.loads(run.stdout)
                    except json.JSONDecodeError:
                        record["stderr"] = run.stderr[-2000:]
                    sink.write(json.dumps(record, sort_keys=True) + "\n")
                    sink.flush()
                    print(row, rep, arm, record.get("report", {}).get("status"),
                          record.get("report", {}).get("conversion_ns"), flush=True)


if __name__ == "__main__":
    main()
