# Conversion route replay (#1968)

[Findings and column definitions](../../docs/research/conversion-route-replay.md).
Measured at `32d3e0fe3175b1c2c64ac631df485a42678fb30e` on an unpinned Apple M4 Pro
(macOS arm64, rustc 1.95.0). The build below limits monomorphization and records
the exact closure and routing inputs in a separate copy. No library edits are needed.

From the repository root, reproduce the analysis with
`python3 -B research/1968-routes/summarize.py research/1968-routes/runs.jsonl.gz`.
For a new run, use a clean checkout at the measured commit and a new output path.

```sh
scratch=$(mktemp -d)
export CARGO_TARGET_DIR="$scratch/build" CARGO_INCREMENTAL=0 RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=false CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 CARGO_BUILD_JOBS=5
python3 -B research/1968-routes/prepare.py "$scratch/work"
(cd "$scratch/work" && cargo build --locked --release --example lex_pipeline)
python3 -B research/1968-routes/collect.py "$scratch/build/release/examples/lex_pipeline" "$scratch/new.jsonl.gz"
```

Run the summary from the checkout containing this note with the new file as its
argument. The first block reads the existing V archive. The second checks the full
schedule, input and lex hashes, the historical pquad reference and stable route
counters before comparing timings.
