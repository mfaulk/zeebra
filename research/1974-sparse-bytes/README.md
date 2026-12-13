# #1974 sparse lane operand counts

[Byte table and decision](../../docs/research/sparse-product-bytes.md). Measured at
`ac69789d35b0268a1ad3b3fda55788941ec66ffe`, Apple M4 Pro, macOS aarch64,
rustc 1.95.0, release with research-sigf4, LTO off, serial. No timings retained.

From the repository root, on that revision with this directory present, use a new temporary
directory. The probe compiles a private copy of the example and library. It imports the
H-system generator from sigf4's tests and dense MQ generator from accumulator_bookkeeping.
The overlay depends on source anchors, so use the recorded revision.

```sh
study="$PWD/research/1974-sparse-bytes"
work=$(mktemp -d)
python3 "$study/prepare.py" "$work/src"
(cd "$work/src" && CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false \
  CARGO_TARGET_DIR="$work/target" cargo build --release --locked --features research-sigf4 \
  --example sigf4_held_bytes)
python3 "$study/collect.py" "$work/target/release/examples/sigf4_held_bytes" > "$work/results"
diff -u "$study/records.jsonl" "$work/results"
```

The first two records replay [the archived samples](../1572-sparse-arm-screen/) with
Trace seed 1974. Width is the largest sampled column plus one. The remaining four records
pair complete BabyBear calls. The collector stops on disagreement in basis digest, batches,
targets, coefficient products or sparse work. `total` is the engine coefficient product
counter. `products` counts sparse tail terms at application time, split with sharing on into
owned, shared narrow and shared wide. `peak` gives the tracking allocator's bytes above
baseline, default then shared. Exact allocation sizes can vary across builds. The injected
counters sit in the serial loop and make this binary unsuitable for timing.
