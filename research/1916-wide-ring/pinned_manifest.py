#!/usr/bin/env python3
"""The pinned read #1916 still owes: Z0 against a new build on the AIR chain at 8 workers.

    pinned_manifest.py NEW_BINARY NEW_COMMIT > manifest.json
    tools/bench-job submit --unattended manifest.json
    tools/bench-job report <job-id> --baseline z0 --bound 1.02

NEW_BINARY is `m34_matrix` built `--release --locked` from a `git archive` of NEW_COMMIT in an
empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Z0 is v0.11.0's pinned
binary. The rows, the argument list and the limits are the panel's
(`research/2279-panel/jobs/air-*.json`).
"""
import hashlib
import json
import sys

PINNED = "/buildcache/bench-jobs/pinned/sha256/"
Z0 = ("4d6333aef628e448ea94102e3d7349cbfdd85b01",
      "13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b")
RECORDS = {
    1: "eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c/babybear__poseidon2-air-chain-1.record.json",
    2: "33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b/babybear__poseidon2-air-chain-2.record.json",
    3: "a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4/babybear__poseidon2-air-chain-3.record.record.json",
    4: "ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011/babybear__poseidon2-air-chain-4.record.record.json",
}
ARGV = ["--catalog", "{inputs[record]}", "--id", "{id}", "--workers", "{workers}", "--task", "gb",
        "--engine", "adaptive", "--wall-s", "1740", "--live-budget-mb", "68720", "--matrix-side",
        "100000000", "--conversion-mb", "68720", "--conversion-dimension", "40000",
        "--memory-ceiling", "{rss_bytes}"]


def sha256(path):
    digest = hashlib.sha256()
    with open(path, "rb") as file:
        for block in iter(lambda: file.read(1 << 20), b""):
            digest.update(block)
    return digest.hexdigest()


def arm(name, commit, binary, digest):
    return {
        "name": name, "commit": commit, "binary": binary, "sha256": digest, "library": "zeebra",
        "configuration": "dispatcher", "contract": "T-GB", "argv": ARGV,
        "build": {"profile": "release", "flags": "thin LTO, codegen-units 16 (Cargo.toml)",
                  "recipe": f"git archive {commit} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
                            "cargo build --release --locked --example m34_matrix"},
    }


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    binary, commit = sys.argv[1:]
    manifest = {
        "schema": "bench-job-manifest-v1", "mode": "publication",
        "context": {"issue": 1916, "agent": "pinned-read", "job": "m46-w-air-chain-pinned"},
        "instances": [
            {"name": f"babybear/poseidon2-air-chain-{height}",
             "params": {"id": f"poseidon2-air-chain-{height}@babybear"},
             "inputs": {"record": {"path": PINNED + path, "sha256": path.split("/")[0]}}}
            for height, path in RECORDS.items()
        ],
        "arms": [arm("z0", Z0[0], PINNED + Z0[1] + "/m34_matrix", Z0[1]),
                 arm("new", commit, binary, sha256(binary))],
        "run": {"workers": [8], "cpus": "8-39", "placement": "whole-ccd", "repetitions": 9,
                "interleave": "rotate", "seeds": [0], "retries": 0, "mode_wait_seconds": 3600,
                "limits": {"wall_seconds": 2070, "rss_bytes": 68719476736,
                           "memory_max_bytes": 73014444032, "kill_after_seconds": 60,
                           "live_bytes": None, "output_bytes": 1073741824}},
    }
    json.dump(manifest, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
