# Scoped team launch census (#1961)

**Measured at:** `210871a29184f3bdf7d8620fee489ba18da00c85`, 2026-12-13.
Apple M4 Pro, 14 logical CPUs, 48 GiB, macOS 15.7.3, rustc 1.95.0. Release
with LTO off, default features plus `research-sigf4`. Development, unpinned,
one fresh process per cell. [Findings](../../docs/research/signature-team-launches.md)
and [tables](tables.md).

Reproduce with this directory alongside the measured checkout. From the repository root run

```sh
set -e
scratch=$(mktemp -d)
study="$PWD/research/1961-launch"
python3 "$study/prepare.py" "$scratch/work"
(
    cd "$scratch/work"
    CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" \
        cargo build --release --locked --features research-sigf4 --example launch
    for workers in 8 1
    do
        python3 "$study/collect.py" "$workers" small bilinear mq eco
    done
) > "$scratch/runs"
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

Check the stored evidence from this directory with
`python3 summarize.py | diff - tables.md`. The input and output hashes cover
the ordered polynomial lists. Each polynomial is hashed after sorting its
exponent vectors and displayed coefficients. These are local equality checks.
The runner forces the signature engine in grevlex, with parallel cascade
above one worker, default pair tuning, a 9 GB live budget, 420 s engine wall
and 480 s subprocess timeout.

The overlay instruments the shared scoped spawn function. Each of six
signature launch sites starts a group. Only groups with actual spawns appear
in the record. One solve runs at a time and the caller launches every group.
Group indices are captured before spawning. Helpers record their entry time
locally and store the elapsed value after work, to avoid serializing starts.
The probe includes a mutex and allocations outside the individual spawn
clocks but inside the solve clock. No changes are needed to the shipped crate.

Each group records thread count, the caller's sum of elapsed times inside
`scope.spawn`, the sum of each helper's elapsed time from its own spawn
request to entry into the worker closure, and the largest such latency.
All durations in the JSON are nanoseconds. The latter two statistics include
scheduling. For symbolic helpers entry means entering the service loop,
which can precede the first scan. Neither clock includes joining the team.

For the bench-host follow-up, use worker counts 32 and 1 and pass 32 as
the second argument to `summarize.py` after the new record path. Keep the
bench-host measurements separate from these development records.
