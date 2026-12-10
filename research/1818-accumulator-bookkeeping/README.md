# #1818: the accumulator kernel's per-product bookkeeping

The note is
[`docs/research/1818-accumulator-bookkeeping.md`](../../docs/research/1818-accumulator-bookkeeping.md).

**Measured at:** `cc1fb5dc` (the attribution, and the "before" binary) and `b0a9cd30` (the "after"
binary), tagged `measured/1818-attribution` and `measured/1818-gate`. Apple M4 Pro laptop
(10 performance and 4 efficiency cores), macOS, rustc 1.95.0, the crate's `release` profile with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. **Unpinned, with other
sessions building beside it (load 4 to 11): every duration is a development figure.** The counts
are exact.

| File | Commit | What |
|---|---|---|
| `attribution.jsonl.gz` | `cc1fb5dc` | One line per row and field: the library and the ten arms of `accumulator_bookkeeping`, rotating |
| `before-after.jsonl.gz` | `cc1fb5dc`, `b0a9cd30` | The same instrument built at both commits, run alternately in two rounds (before first, then after first); each line names its binary and round |

Rows are Katsura-9 (`katsura::<10, _>`) and `mq-dense-12`; fields are 2^31 − 1 (`Mersenne31`),
Goldilocks, BN254 Fr and BLS12-381 Fr. Durations are the sum over batches of the best of five
repetitions (three over the 4-limb fields).

## Reproducing

```sh
cargo test --example accumulator_bookkeeping
cargo build --release --example accumulator_bookkeeping
for field in m31 goldilocks bn254 bls12-381; do
  for system in mq-dense-12 katsura-9; do
    "$CARGO_TARGET_DIR"/release/examples/accumulator_bookkeeping "$system" "$field" --reps 3
  done
done
```

Read the ratios between arms of one process, and the library's ratio to the replica arm, which is
the same code in both binaries: the absolute durations moved by up to 20% between runs.
