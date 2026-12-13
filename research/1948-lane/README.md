# Small-prime lane traffic and reuse (#1948)

**Measured at:** `3ad0896aebd68cc48900196cf7a750460d88e79e`, 2026-12-13.
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0. Release with
LTO off and `research-sigf4`. Development calls, unpinned. [Finding](../../docs/research/small-lane-traffic.md)
and [per-batch tables](tables.md).

From the measured checkout with this directory added, run

```sh
set -e
scratch=$(mktemp -d)
study="$PWD/research/1948-lane"
curl -fsSL https://raw.githubusercontent.com/gblanco92/gamba/f18c2db3a288f20f63f752b44e0171cf1cb86163/examples/minrank_d_3_p_2_q_7_r_2-15.txt -o "$scratch/minrank"
python3 "$study/prepare.py" "$scratch/work"
(
    cd "$scratch/work"
    CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" \
        cargo build --release --locked --features research-sigf4 --example traffic
    python3 "$study/collect.py" > ../runs
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

Keep the GPL GamBa fixture outside the checkout. The runner verifies its
SHA-256 against [#1843](../1843-small-prime-lane-rule/run.py). Check the
stored results with `python3 summarize.py | diff - tables.md` here.

## Protocol

Each process runs one signature solve in grevlex, one or eight workers,
parallel cascade at eight. The engine has 300 seconds and a 9 GB live budget,
the outer process 360 seconds. All options except those and the small lane
use their defaults. Final interreduction uses the default field path.
The digest hashes the ordered polynomial list after sorting each polynomial's
terms by exponents and displayed coefficient. The summary checks both
digests across all arms and workers, and within each width compares matrix
shapes and credited products and replays every admission decision.

- `rep = -1` counts traffic with the lane forced (0) and the current rule (4).
  Counters accumulate across all threads during elimination. They are read
  and cleared only after all workers have joined.
- Repetitions 0 through 2 rotate field, forced, 2 and 4 one place per round.
  Counting is disabled for these clocks. The same private binary retains
  the flag checks and one diagnostic line per batch. The solve wall excludes
  generating the input and hashing the result. All clocks are nanoseconds.
- `pack` and `unpack` count nonleading coefficients converted by pivot
  construction and recovery. The monic lead is implicit. `load` and `drain`
  count field entries passed into a workspace and nonzero entries returned.
  `lane_products` counts pivot nonzeros applied in the lane, including work
  discarded on retries. `products` counts the engine's settled products.
  In timed records the five traffic fields are disabled and read zero.
- `ns` surrounds the call to `eliminate`, including setup and extraction.
  `setup_ns` times construction of reducer rows in the lane or the field
  representation. It includes allocation. Workspace conversion and pivot
  recovery occur within elimination, outside that setup subclock.
