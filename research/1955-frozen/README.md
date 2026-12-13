# Conventional F4 pair dependencies (#1955)

**Measured at:** `0a01386ff78f8f482323c10ce9f3573ce59db2fa`, 2026-12-13,
Apple M4 Pro, 48 GiB, macOS 15.7.3 arm64, rustc 1.95.0. Release with LTO
off, default features plus `research-sigf4`. Development, unpinned.
[Finding](../../docs/research/frozen-pair-updates.md) · [Tables](tables.md)

## Reproduction

From the measured checkout with this directory added, set
`scratch=$(mktemp -d)` and create `"$scratch/data"`. Follow the
[AIR fixture instructions](../../tests/fixtures/air/README.md) at Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82`, passing the exporter
`"$scratch/data" --poseidon2`. The chain JSON and trace SHA-256 values
match [#1940](../1940-wide/README.md). From the repository root run

```sh
set -e
study="$PWD/research/1955-frozen"
python3 "$study/prepare.py" "$scratch/work"
(
    cd "$scratch/work"
    CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=7 RUSTC_WRAPPER="" \
        cargo build --release --locked --features research-sigf4 --example frozen
    python3 "$study/collect.py" > ../runs
)
gzip -nc "$scratch/runs" > "$scratch/runs.jsonl.gz"
python3 "$study/summarize.py" "$scratch/runs.jsonl.gz" > "$scratch/tables.md"
```

Check the committed archive here with `python3 summarize.py | diff - tables.md`.
The private example reuses the [#1943](../1943-forecast/README.md) driver
generator and fixture reader. The text SHA-256 of the Goldilocks RP3 fixture
matches that record. Both AIR inputs check the witness before solving.
Katsura-12 uses 13 variables, Cyclic-8 uses eight, both over the 64-bit
representation of the prime 2147483647.

Each fixture has three fresh processes. Only the first supplies timings,
with eight workers and tracing off. The other two trace at eight and one.
The driver forces conventional F4 in grevlex with recommended pair criteria,
the specified forward team and automatic symbolic parallelism up to that team
(serial at one). Matrix sides are capped at 100 million, live bytes at 25 GB,
with the live entry cap lifted. Engine wall is 1,200 s. The outer process
polls RSS via macOS ps at 250 ms intervals and stops above 30 GB or 1,300 s.

Clock fields are nanoseconds. Input and output digests hash ordered
polynomial lists with sorted terms. Each selection event hashes the ordered
index pairs before and after criteria. Each update hashes sorted live pending
pairs after insertion. Both indices are little-endian 64-bit words. The
summary compares all events at both widths, compares input and result
digests across all three runs, and reconciles candidate counts including
initial seeding against the engine's LCM counter.

For the separate bench-host measurement, set `FROZEN_WORKERS=32` for
`collect.py` and keep its output separate. The summarizer reads the requested
width from the first timing record and checks it throughout. Use the host's
normal scheduling and affinity controls for that run.
