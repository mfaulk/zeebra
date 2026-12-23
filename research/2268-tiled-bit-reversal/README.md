# #2268: a tiled bit reversal in the blocked transform

Records for [`docs/research/2268-tiled-bit-reversal.md`](../../docs/research/2268-tiled-bit-reversal.md).
Measured at Zeebra `9bae153c` (tag `measured/2268-tiled-bit-reversal`), Apple M4 Pro, macOS 15.6,
rustc 1.95.0, `--release` with thin LTO and 16 codegen units, one process at a time, no pinning:
**development figures**.

| File | What |
|---|---|
| `packed-31bit.w1.{1,2}.tsv` | BabyBear and KoalaBear, packed row, one worker, two processes |
| `packed-31bit.w8.tsv` | The same on a team of 8 |
| `scalar-narrow.w1.tsv` | KoalaBear and Goldilocks with the scalar row, one worker |
| `wide.w1.{1,2}.tsv`, `wide.w8.tsv` | BN254 Fr and BLS12-381 Fr, scalar row, 2^10–2^20, one worker (two processes) and 8 |
| `wide-large.w1.tsv` | BN254 Fr at 2^21 and 2^22, 5 rounds |

In every file both arms are the blocked transform with the same row. `reference_us` is the arm
with the pairwise bit reversal (`against-reversal=0`), `blocked_us` the arm with the default
plan's, each the minimum over rounds, and `median_round_ratio` is default / pairwise per round,
median over 7 rounds. Below 256 KiB of buffer the default plan is the pairwise loop too, so those
rows are two identical arms. Each timed call includes one copy of the input into the buffer.

## Replay

```bash
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --locked --example ntt_layout
B=$CARGO_TARGET_DIR/release/examples/ntt_layout
$B babybear koalabear min=12 max=22 rounds=7 kernel=packed against=packed against-reversal=0
$B babybear koalabear min=12 max=22 rounds=7 kernel=packed against=packed against-reversal=0 workers=8
$B koalabear goldilocks min=12 max=22 rounds=7 against=blocked against-reversal=0
$B bn254_fr bls12_381_fr min=10 max=20 rounds=7 against=blocked against-reversal=0
$B bn254_fr bls12_381_fr min=10 max=20 rounds=7 against=blocked against-reversal=0 workers=8
$B bn254_fr min=21 max=22 rounds=5 against=blocked against-reversal=0
```

The example asserts both arms equal to the reference kernel's output before it times either.
