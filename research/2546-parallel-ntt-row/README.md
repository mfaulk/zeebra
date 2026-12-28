# #2546: the parallel transform's row and team size

Records for [`docs/research/2546-parallel-ntt-row.md`](../../docs/research/2546-parallel-ntt-row.md).
`after` is Zeebra `73e88768` (tag `measured/2546-parallel-ntt-row`) and `before` its parent
`ee1507f5`, which adds only the instruments to `main` at `b2e14af1`; each built as its own
binary. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, `--release` (thin
LTO, 16 codegen units), one process at a time, unpinned and unreserved, no concurrent build
(`load.txt`): **development figures**.

| File | What |
|---|---|
| `workers.{before,after}-{1,2,3}.tsv` | `ntt_workers min=12 max=20 workers=2,4,8 rounds=5` (BabyBear, KoalaBear, Goldilocks), run in the order before-1, after-1, before-2, … |
| `crossover.packed-w{2,4,8}.tsv` | `ntt_layout babybear koalabear min=10 max=20 rounds=5 kernel=packed against=packed workers=K against-workers=1` |
| `crossover.gold-w{2,4,8}.tsv` | `ntt_layout goldilocks min=10 max=20 rounds=5 workers=K against=blocked against-workers=1` |
| `crossover.bn254-w{2,4,8}.tsv` | `ntt_layout bn254_fr min=9 max=15 rounds=5 workers=K against=blocked against-workers=1` |
| `summarize.py` | the note's table from the `workers.*` files |

The crossover runs were taken with the `ntt_layout` of `ee1507f5`; the kernels they time are
the same at both commits.

## Replay

```bash
cargo build --release --locked --example ntt_workers --example ntt_layout
$CARGO_TARGET_DIR/release/examples/ntt_workers min=12 max=20 workers=2,4,8 rounds=5
python3 research/2546-parallel-ntt-row/summarize.py research/2546-parallel-ntt-row
```
