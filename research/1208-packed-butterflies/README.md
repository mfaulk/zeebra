# #1208: packed NEON butterflies for the 31-bit fields, laptop stage

Records for [`docs/research/1208-packed-butterflies.md`](../../docs/research/1208-packed-butterflies.md).
Measured at Zeebra `7ef2907b`, Apple M4 Pro, macOS 15.6, rustc 1.95.0, one process at a time, no
pinning: **development figures**.

| File | What |
|---|---|
| `packed-vs-scalar.{1,2}.tsv` | The blocked transform with the packed row against the blocked transform with the scalar row, one worker, two processes |
| `packed-vs-reference.{1,2}.tsv` | The same packed arm against the reference kernel that `evaluate` runs, two processes |
| `packed-vs-scalar.w8.tsv` | Packed against scalar, both on a team of 8 |
| `bit_reverse.rs`, `bit-reverse.tsv` | The bit-reversal permutation on 32-bit words timed alone, and a tiled variant that is not in the library |

In every `.tsv` from `ntt_layout` the column `reference_us` is the *other* arm (the scalar blocked
transform, or the reference kernel), `blocked_us` is the packed arm, each the minimum over rounds,
and `median_round_ratio` is packed / other per round, median over 7 rounds. Each timed call
includes one copy of the input into the buffer (`copy_us` in `bit-reverse.tsv` sizes it).

## Replay

```bash
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --locked --example ntt_layout
B=$CARGO_TARGET_DIR/release/examples/ntt_layout
$B babybear koalabear min=10 max=22 rounds=7 kernel=packed against=blocked
$B babybear koalabear min=10 max=22 rounds=7 kernel=packed
$B babybear koalabear min=12 max=22 rounds=7 kernel=packed against=blocked workers=8
rustc -O research/1208-packed-butterflies/bit_reverse.rs -o bit_reverse && ./bit_reverse
```

The example asserts both arms equal to the reference kernel's output before it times either.
