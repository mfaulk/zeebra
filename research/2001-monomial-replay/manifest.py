#!/usr/bin/env python3
"""Write the bench-job manifest of the pinned replay (#2009) for binaries and traces already staged.

    python3 manifest.py --commit SHA --agent "$(scripts/agent/zb-claim.sh id)" \\
        --trace-bin /abs/monomial_trace --replay-dir /abs/replay --traces /abs/traces \\
        [--issue 2009] [--mode publication] [--cpus 8-15] [--repetitions 9] > manifest.json

`--replay-dir` is build.sh's output and `--traces` holds the `.zbmt` files run.sh wrote (a trace is
a function of the commit and the row, and its SHA-256 is in this study's record). Each trace is
an instance and each tool an arm on one worker, so one job reads the three replays of one trace
in rotation. Exit 0 with the manifest on stdout, 2 if a file is missing.
"""

import argparse
import hashlib
import json
import sys
from pathlib import Path

MATHIC = "Macaulay2/mathic 62fe3187b25d3d9bfcf54530c74797db8d2c238a (LGPL-2.0-or-later) with broune/memtailor 722a30ce258eb38bee0a834406aed60a06f32d1d (BSD-3-Clause)"


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def manifest(args):
    replay = Path(args.replay_dir)
    versions = (replay / "versions.txt").read_text().split("\n")
    flint = next(line.split()[1] for line in versions if line.startswith("flint "))
    built = f"research/2001-monomial-replay/build.sh at {args.commit}"

    def arm(name, library, binary, argv, build):
        return {"name": name, "library": library, "configuration": name, "workers": [1],
                "binary": str(binary), "sha256": sha256(binary), "commit": args.commit, "argv": argv,
                "build": build}

    passes = str(args.passes)
    arms = [
        arm("zeebra-replay", "zeebra", Path(args.trace_bin), ["replay", "{inputs[trace]}", "--passes", passes],
            {"profile": "release", "flags": "thin LTO, codegen-units 16 (Cargo.toml)",
             "recipe": f'git archive {args.commit} | tar -x; RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 '
                       "cargo build --release --locked --example monomial_trace"}),
        arm("mathic-replay", "mathic", replay / "mathic_replay", ["{inputs[trace]}", passes],
            {"profile": "release", "flags": "-std=c++17 -O3 -DNDEBUG", "recipe": built, "comparand": MATHIC}),
        arm("flint-replay", "flint", replay / "flint_replay", ["{inputs[trace]}", passes],
            {"profile": "release", "flags": "-std=c11 -O3 -DNDEBUG", "recipe": built,
             "comparand": f"FLINT {flint} (LGPL-3.0-or-later), found by pkg-config"}),
    ]
    traces = sorted(Path(args.traces).glob("*.zbmt"))
    if not traces:
        raise FileNotFoundError(f"no .zbmt trace under {args.traces}")
    instances = [{"name": trace.stem, "inputs": {"trace": {"path": str(trace), "sha256": sha256(trace)}},
                  "params": {}} for trace in traces]
    wall = args.wall_seconds
    cells = len(arms) * len(instances) * args.repetitions
    return {
        "schema": "bench-job-manifest-v1",
        "mode": args.mode,
        "context": {"issue": args.issue, "agent": args.agent, "job": "2001-monomial-replay"},
        "arms": arms,
        "instances": instances,
        "run": {"cpus": args.cpus, "interleave": "rotate", "placement": "whole-ccd",
                "workers": [1], "repetitions": args.repetitions, "retries": 0, "seeds": [0],
                "mode_wait_seconds": 600,
                "limits": {"wall_seconds": wall, "kill_after_seconds": 60,
                           "aggregate_wall_seconds": cells * (wall + 60), "rss_bytes": 68719476736,
                           "memory_max_bytes": 73014444032, "live_bytes": None,
                           "output_bytes": 1073741824}},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--commit", required=True)
    parser.add_argument("--agent", required=True)
    parser.add_argument("--trace-bin", required=True)
    parser.add_argument("--replay-dir", required=True)
    parser.add_argument("--traces", required=True)
    parser.add_argument("--issue", type=int, default=2009)
    parser.add_argument("--mode", default="publication", choices=("dev", "publication"))
    parser.add_argument("--cpus", default="8-15")
    parser.add_argument("--repetitions", type=int, default=9)
    parser.add_argument("--passes", type=int, default=5)
    parser.add_argument("--wall-seconds", type=int, default=3600)
    args = parser.parse_args()
    try:
        json.dump(manifest(args), sys.stdout, indent=1)
    except (OSError, StopIteration) as error:
        print(f"manifest: {error}", file=sys.stderr)
        return 2
    print()
    return 0


if __name__ == "__main__":
    sys.exit(main())
