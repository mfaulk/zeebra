# Dense 31-bit replay (#1972)

[Decision and table](../../docs/research/1972-dense-band.md).
**Measured at:** `23c83ace8c252a7032d5e68fc65b3a4b3181d8cd`, 2026-12-16 UTC.
Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0, release with LTO off, one
worker, unpinned. The driver is at that commit. Use the scripts beside this
README with that checkout and the unchanged [#1952 pins](../1952-signature-matrix/pins.txt).

From the repository root, reproduce the table from the archived process
medians with `python3 -B research/1972-dense-band/measure.py`. To repeat the
experiment, set `CARGO_TARGET_DIR` outside the checkout and run

```sh
CARGO_PROFILE_RELEASE_LTO=false cargo build --locked --release --example signature_matrix
python3 -B research/1972-dense-band/measure.py \
  "$CARGO_TARGET_DIR/release/examples/signature_matrix" > "$CARGO_TARGET_DIR/fresh.jsonl"
bash research/1972-dense-band/loops.sh > "$CARGO_TARGET_DIR/loops.s"
```

The first five inputs are the pinned 31-bit cases. The last two are batch
4 of the same planted MQ-12 and MQ-14 recipes. Both fingerprints were
fixed before paired timing. The driver generates the files locally.
`measure.py` checks each file against its pin before decoding the reducer
mix, then runs ten pairs of fresh processes per input. Even-numbered pairs
(starting at zero) run single first. Each process checks one warmup and
five timed passes. The archive stores process medians in nanoseconds,
the input identity, original engine header and checked result digests.
Temporary matrix files are discarded. No archive is needed to generate
a new measurement.

`loops.sh` takes source ranges at the measured commit and prints optimized
assembly on Apple Silicon. Count instructions from the main loop label
through its backward branch, including pointer adjustments. Exclude setup,
tails and alignment directives. These are isolated loops, so compiler
inlining in the full solver can give different instruction counts.
