# Elimination setup in signature F4 (#1958)

**Measured at:** `70e0647807aad1f8ccef9e962ff792fac32962a2`, 2026-12-13.
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0. Unpinned development
runs. [Finding](../../docs/research/1958-setup.md) and [attempts](tables.md).
The records carry the binary SHA-256, ordered basis digest and input digest
for each solve.

Reproduce on macOS from the measured checkout with this directory present.
Use fresh scratch space outside the checkout. The two overlays use separate
build directories. The allocator probe is for serial setup only.

```sh
set -eu
study="$PWD/research/1958-setup"
scratch=$(mktemp -d)
python3 "$study/prepare.py" "$scratch/probe"
python3 "$study/prepare.py" "$scratch/alloc" --allocator
for mode in probe alloc; do
    (cd "$scratch/$mode" && CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false \
        CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" cargo build --release --locked \
        --features research-sigf4 --example setup)
done
bash "$study/run.sh" "$scratch/probe/target/release/examples/setup" \
    "$scratch/alloc/target/release/examples/setup" > "$scratch/runs.jsonl"
gzip -nc "$scratch/runs.jsonl" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz"
```

The driver borrows #1961's digest and solve configuration, including a
420 s limit, 9 GB live budget and parallel cascade above one worker.
Use `SETUP=base`, `team` or `check` with the ordinary probe, or `SETUP=alloc`
with the allocator probe. Arguments are row (`k13`, `mq12`, `mq14`) and worker
count. Times in the raw records are nanoseconds and RSS is in bytes.
The tables show milliseconds for setup and its components, seconds for wall.
The allocator column overlaps the components. Job counts are batches that
use each parallel path. Check runs include the cost of duplicating inputs
and validating rows. Only base and team enter ratios.
