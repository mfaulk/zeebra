#!/usr/bin/env python3
"""#1264 laptop A/B: baseline vs certified-closure lex_pipeline, interleaved per repetition.

Usage: ab.py BASE_BIN BASE_COMMIT NEW_BIN NEW_COMMIT OUT.jsonl [REPS]
"""
import json
import subprocess
import sys

ROWS = [
    # derogatory last operator: the rows #1264 targets
    "cyclic-6", "cyclic-7", "wdns-4-6", "wdnr-4-6",
    # shape controls: must be unchanged
    "wd-4-6", "wd-4-8", "wdsq-4-6", "wdcu-3-8", "katsura-9", "katsura-10",
]
ARMS = ["adaptive", "wiedemann"]


def main():
    base, base_commit, new, new_commit, out = sys.argv[1:6]
    reps = int(sys.argv[6]) if len(sys.argv) > 6 else 3
    builds = [("base", base, base_commit), ("new", new, new_commit)]
    with open(out, "a") as sink:
        for row in ROWS:
            for rep in range(reps):
                order = builds if rep % 2 == 0 else builds[::-1]
                for arm in ARMS:
                    for label, binary, commit in order:
                        run = subprocess.run(
                            [binary, "--family", row, "--arm", arm, "--budget", "lifted"],
                            capture_output=True, text=True,
                        )
                        record = {"row": row, "arm": arm, "rep": rep, "build": label,
                                  "commit": commit, "machine": "m4pro-macos-unpinned",
                                  "profile": "release lto=thin cgu=16", "rc": run.returncode}
                        try:
                            record["report"] = json.loads(run.stdout)
                        except json.JSONDecodeError:
                            record["stderr"] = run.stderr[-2000:]
                        sink.write(json.dumps(record, sort_keys=True) + "\n")
                        sink.flush()
                        r = record.get("report", {})
                        print(row, rep, arm, label, r.get("status"), r.get("attempts"),
                              r.get("conversion_ns"), flush=True)


if __name__ == "__main__":
    main()
