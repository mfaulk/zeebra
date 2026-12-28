#!/usr/bin/env python3
"""The publication jobs of #2555, each arm paired with Z0 (v0.11.0's pinned binary).

    manifests.py bisect COMMIT SHA256 > jobs/bisect.json     # the first final tree less the census
    manifests.py verify COMMIT SHA256 > jobs/air.json        # the new tree
    manifests.py katsura COMMIT SHA256 > jobs/katsura.json
    manifests.py guards COMMIT SHA256 > jobs/guards.json
    tools/bench-job submit --unattended jobs/<job>.json

`bisect` reads `katsura-12@babybear` on the pinned binaries of `main` between Z0 and M46's first
final tree, nine pairs an arm. On a new tree, `verify` reads the AIR chain's basis at heights 1-4
(clock and peak, nine pairs), `katsura` reads `katsura-12@babybear` beside the first final tree
(27 pairs) and `guards` the other 23 guard rows (three pairs): a job has one repetition count.
Every job runs 8 workers on CCDs 1-2. Every binary is `m34_matrix` built `--release --locked -j24`
from a `git archive` of its commit in an empty target directory, `RUSTC_WRAPPER=""
CARGO_INCREMENTAL=0`, and is named by its digest in the pinned store.
"""
import json
import subprocess
import sys

PINNED = "/buildcache/bench-jobs/pinned/sha256/"
Z0 = ("z0", "4d6333aef628e448ea94102e3d7349cbfdd85b01",
      "13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b")
FINAL = ("final", "7dcccdebefd01479da403b18bd819ea952634f3f",
         "ea81fd7931e8f0c6621ae55f611820ddc7c6ab1c67509f6aa540fb013e4f59b7")
# `main` between the two, oldest first, and what each adds over the arm before it.
LADDER = [
    # #2476: R's shape rules, off by default.
    ("rules-off", "228a1463a001", "bf25c4a62b43"),
    # #2466 (the cascade census and its marks), #2472 and #2508 (W's first two builds).
    ("census", "0c7f205a158cb8a3ec5da0d219c94acc7709ee35", "fe472a7f0691"),
    # #2518 alone, on its branch over the arm before: the second lane.
    ("lane", "17ea5556d9699f9131b606e39ff8b1a7c6189f3a", "4f813a5badea"),
    # #2475, #2513, #2514, #2515: W's other four builds.
    ("builds", "4110063b4b67f47ec54ebbfd27690141dda524e1", "2ae1ea3d2ffc"),
    # #2525: R's rules and switches become the defaults.
    ("defaults", "fe51d5a6e842d8e9964ea7961971e5c0b70b070b", "a9e8bfcdf88b"),
]
AIR = {
    1: "eb421da82beeb02b4dad399b06780084c0331201345abb2c8c3bfdbbca48426c/babybear__poseidon2-air-chain-1.record.json",
    2: "33fcca7ff98087a8a369819591fc8ff3ba0c900242d1b5299cae6448e461972b/babybear__poseidon2-air-chain-2.record.json",
    3: "a3a9e55538464dcd2464278b4d0d37d9b33a3e1b42adc095d48b9c9a593f62a4/babybear__poseidon2-air-chain-3.record.record.json",
    4: "ff281b7a3bb714459ae3f04062df6462d8a26b6de00ef750bed889bc8f721011/babybear__poseidon2-air-chain-4.record.record.json",
}
AIR_ARGV = ["--catalog", "{inputs[record]}", "--id", "{id}", "--workers", "{workers}", "--task",
            "gb", "--engine", "adaptive", "--wall-s", "1740", "--live-budget-mb", "68720",
            "--matrix-side", "100000000", "--conversion-mb", "68720", "--conversion-dimension",
            "40000", "--memory-ceiling", "{rss_bytes}"]
GUARD_ARGV = ["--catalog", "{inputs[record]}", "--id", "{id}", "--workers", "{workers}",
              "--wall-s", "300", "--engine", "adaptive"]
KATSURA_12 = "babybear/katsura-12"


def full(prefix, kind):
    """A full commit or pinned digest from the prefix this file names."""
    if kind == "commit":
        return subprocess.run(["git", "rev-parse", "--verify", prefix + "^{commit}"], check=True,
                              capture_output=True, text=True).stdout.strip()
    listing = subprocess.run([sys.executable, "tools/pinned_store.py", "list"], check=True,
                             capture_output=True, text=True).stdout
    found = [line.split()[0] for line in listing.splitlines() if line.startswith(prefix)]
    if len(found) != 1:
        sys.exit(f"manifests.py: {prefix} names {len(found)} pinned objects")
    return found[0]


def arm(name, commit, digest, argv, instances):
    commit, digest = full(commit, "commit"), full(digest, "sha256")
    return {
        "name": name, "commit": commit, "binary": PINNED + digest + "/m34_matrix",
        "sha256": digest, "library": "zeebra", "configuration": "dispatcher", "contract": "T-GB",
        "argv": argv, "workers": [8], "instances": instances,
        "build": {"profile": "release", "flags": "thin LTO, codegen-units 16 (Cargo.toml)",
                  "recipe": f"git archive {commit} | tar -x; RUSTC_WRAPPER=\"\" CARGO_INCREMENTAL=0 "
                            "cargo build --release --locked -j24 --example m34_matrix"},
    }


def guard_instances():
    """M40's guard rows as #2460's guard job named them: (name, id, pinned record)."""
    path = "research/2460-integration/jobs/guards-a0a76abae7b4.json"
    try:
        blob = open(path).read()
    except FileNotFoundError:  # until that read's branch is merged
        blob = subprocess.run(["git", "show", "origin/research/2460-integration:" + path],
                              check=True, capture_output=True, text=True).stdout
    return json.loads(blob)["instances"]


def manifest(job, instances, arms, repetitions, wall, aggregate):
    return {
        "schema": "bench-job-manifest-v1", "mode": "publication",
        "context": {"issue": 2555, "agent": "setup-peak", "job": job},
        "instances": instances, "arms": arms,
        "run": {"workers": [8], "cpus": "8-23", "placement": "whole-ccd",
                "repetitions": repetitions, "interleave": "rotate", "seeds": [0], "retries": 0,
                "mode_wait_seconds": 3600,
                "limits": {"wall_seconds": wall, "rss_bytes": 68719476736,
                           "memory_max_bytes": 73014444032, "kill_after_seconds": 30,
                           "live_bytes": None, "output_bytes": 1073741824,
                           "aggregate_wall_seconds": aggregate}},
    }


def main():
    guards = guard_instances()
    katsura = [row for row in guards if row["name"] == KATSURA_12]
    if sys.argv[1:2] == ["bisect"] and len(sys.argv) == 4:
        tip = ("final-nocensus", sys.argv[2], sys.argv[3])
        arms = [arm(*each, GUARD_ARGV, [KATSURA_12]) for each in [Z0, *LADDER, FINAL, tip]]
        out = manifest("m46-2555-katsura-12-bisect", katsura, arms, 9, 330, 960)
    elif sys.argv[1:2] == ["verify"] and len(sys.argv) == 4:
        new = ("new", sys.argv[2], sys.argv[3])
        air = [{"name": f"babybear/poseidon2-air-chain-{height}",
                "params": {"id": f"poseidon2-air-chain-{height}@babybear"},
                "inputs": {"record": {"path": PINNED + path, "sha256": path.split("/")[0]}}}
               for height, path in AIR.items()]
        arms = [arm(*each, AIR_ARGV, [row["name"] for row in air]) for each in (Z0, new)]
        out = manifest("m46-2555-air", air, arms, 9, 2070, 3600)
    elif sys.argv[1:2] == ["katsura"] and len(sys.argv) == 4:
        new = ("new", sys.argv[2], sys.argv[3])
        arms = [arm(*each, GUARD_ARGV, [KATSURA_12]) for each in (Z0, FINAL, new)]
        out = manifest("m46-2555-katsura-12", katsura, arms, 27, 330, 960)
    elif sys.argv[1:2] == ["guards"] and len(sys.argv) == 4:
        new = ("new", sys.argv[2], sys.argv[3])
        others = [row for row in guards if row["name"] != KATSURA_12]
        names = [row["name"] for row in others]
        arms = [arm(*each, GUARD_ARGV, names) for each in (Z0, new)]
        out = manifest("m46-2555-guards", others, arms, 3, 330, 1500)
    else:
        sys.exit(__doc__)
    json.dump(out, sys.stdout, indent=1)
    print()


if __name__ == "__main__":
    main()
