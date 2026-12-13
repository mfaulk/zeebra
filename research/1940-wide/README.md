# Signature F4 on Poseidon2 AIR chain 1 (#1940)

**Measured at:** Zeebra `0ac54f2b0ce6cde49a60a7dfe102edcfba7d4c6b`, 2026-12-13.
Apple M4 Pro, 48 GiB, arm64 macOS 15.7.3, rustc 1.95.0, release with LTO off,
default features plus research-sigf4. One unpinned worker, development measurements.
[Findings](../../docs/research/wide-signature-stop.md) and [summary](tables.md).

Use the measured checkout with this record directory added. Create a scratch directory
outside it (`scratch=$(mktemp -d)`). Follow the [AIR export instructions](../../tests/fixtures/air/README.md)
at Plonky3 `0d803737b681774186cd283b1fd2d8e493655c82` with arguments
`"$scratch/data" --poseidon2`. Verify SHA-256 before running.

```text
eaf18443b7fbbc1a1bfc3e2e5b68bb4ddc347cd1ec35742df9b458764590ff75  poseidon2_chain.json
7afdbb8d74680f63523e11676580ecff1366d681fc68df30d5f9bc96b68012e9  poseidon2_chain.trace.txt
```

From the repository root, with Python 3 and macOS ps (RSS in KiB):

```sh
study="$PWD/research/1940-wide"
python3 "$study/prepare.py" "$scratch/work"
cd "$scratch/work"
CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false CARGO_BUILD_JOBS=8 \
    cargo build --release --locked --features research-sigf4 --example wide
python3 "$study/collect.py" > ../runs.jsonl
gzip -nc ../runs.jsonl > ../runs.jsonl.gz
python3 "$study/summarize.py" ../runs.jsonl.gz
```

The scratch example reuses the chain builder in examples/air_chain.rs. Only the
private copy has the counters. Time fields are nanoseconds and sizes are bytes.
The first process counts support beyond variable 64. The other three omit that
scan, so their high and blind fields are placeholders. Each process starts fresh.
