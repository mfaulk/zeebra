#!/usr/bin/env python3
"""Write the bench-job manifest for M37 package K's pinned read (#1407, #1408).

    k_manifest.py --binary B --commit C --catalog CATALOG --agent ID > manifest.json

Three arms of one binary on the signature engine at one worker: `touched` (neither change),
`scan` (#1407's column scan) and `scan-lane64` (the scan plus #1408's 64-bit lane). Rows are
development rows of the M36 panel only.
"""
import argparse
import hashlib
import json

ROWS = (
    [f"{s}@w59" for s in (
        "gen-chandrasekhar-h-11", "gen-chandrasekhar-h-12", "gen-chandrasekhar-h-13", "katsura-12",
        "eco-12", "eco-13", "mq-full-11-s0", "mq-full-12-s0", "noon-9", "noon-10")]
    + [f"{s}@goldilocks" for s in (
        "gen-chandrasekhar-h-12", "katsura-12", "katsura-13", "eco-13", "mq-full-11-s0", "noon-9")]
    + [f"{s}@m31" for s in ("katsura-12", "eco-12", "noon-9")]
)
ARMS = {
    "touched": ["--no-column-scan", "--no-lane64"],
    "scan": ["--no-lane64"],
    "scan-lane64": ["--lane64"],
}


def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()


def main():
    p = argparse.ArgumentParser()
    for name in ("binary", "commit", "catalog", "agent"):
        p.add_argument(f"--{name}", required=True)
    p.add_argument("--reps", type=int, default=9)
    p.add_argument("--mode", default="publication")
    a = p.parse_args()
    recipe = (f"git archive {a.commit} | tar -x; cargo build --release "
              "--features research-sigf4 --example m34_matrix")
    base = ["--catalog", "{input}", "--id", "{id}", "--engine", "sig", "--workers", "{workers}",
            "--wall-s", "600"]
    arms = [{"name": n, "commit": a.commit, "binary": a.binary, "sha256": sha(a.binary),
             "build": {"profile": "release", "flags": "--features research-sigf4",
                       "recipe": recipe},
             "argv": base + extra} for n, extra in ARMS.items()]
    cat = sha(a.catalog)
    instances = [{"name": "/".join(reversed(r.split("@"))), "params": {"id": r}, "path": a.catalog, "sha256": cat} for r in ROWS]
    print(json.dumps({
        "schema": "bench-job-manifest-v1", "mode": a.mode,
        "context": {"issue": 1407, "agent": a.agent},
        "arms": arms, "instances": instances,
        "run": {"workers": [1], "cpus": "8-23", "repetitions": a.reps, "interleave": "rotate",
                "seeds": [0], "retries": 0, "mode_wait_seconds": 5400,
                "limits": {"wall_seconds": 660, "kill_after_seconds": 60,
                           "rss_bytes": 34359738368, "live_bytes": None}}}, indent=1))


if __name__ == "__main__":
    main()
