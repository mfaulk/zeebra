# #1941: the indexed term sort across widths, and clocked alone

The finding is [`docs/research/1941-indexed-term-sort.md`](../../docs/research/1941-indexed-term-sort.md).

**Measured at:** Zeebra `34f3e936` (tag `measured/1941-indexed-term-sort`), on the bench host
(Threadripper PRO 5995WX) **without a reservation, beside other sessions' builds**: development
figures. One `m34_matrix` binary for both arms, `--release --locked --features research-sigf4`,
thin LTO, 16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.

- Arms: `off` and `indexed` (`--indexed-term-sort`, `F4Reduction::indexed_term_sort`).
- Inputs: the kept records `/buildcache/cargo-target/zeebra-1908/kept/poseidon2-air-chain-{1,2}@babybear.json`
  (read only), run `--engine adaptive`; the narrow controls Katsura-11, planted MQ-16
  (`mq-dense-16-s16`) and Eco-12 over M31, run `--engine f4`, with records from `records.py`.

## Files

| File | What |
|---|---|
| `crossover.rs.txt` | The removed `#[ignore]` crossover test, to paste back into `src/sorting.rs`'s tests |
| `crossover.jsonl` | Its output, release build, taskset to CPU 60: one line per width, order and term count |
| `records.py` | The control rows' catalog records: `python3 records.py <repo> <sig_f4_study> controls.json` |
| `read.sh` | The call read: two arms interleaved, unstaged and `--stages`, one worker, taskset to one CCD |
| `read.jsonl.gz`, `summary.md` | The AIR rows (five repetitions) and the controls (three) |
| `read-katsura.jsonl.gz`, `summary-katsura.md` | Katsura-11 again, five repetitions, at lower load |
| `summarize.py` | Call ratios, setup and setup-sort clocks, the sort ratio, and the basis digest check |

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1941 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build -j24 --locked --release --features research-sigf4 --example m34_matrix --example sig_f4_study
S=$CARGO_TARGET_DIR/read; mkdir -p $S
python3 research/1941-indexed-term-sort/records.py $PWD $CARGO_TARGET_DIR/release/examples/sig_f4_study $S/controls.json
K=/buildcache/cargo-target/zeebra-1908/kept
S=$S B=$CARGO_TARGET_DIR/release/examples/m34_matrix K=$K CPUS=56-63 REPS=5 \
  ROWS="$K/poseidon2-air-chain-1@babybear.json:poseidon2-air-chain-1@babybear:adaptive
$K/poseidon2-air-chain-2@babybear.json:poseidon2-air-chain-2@babybear:adaptive" \
  bash research/1941-indexed-term-sort/read.sh
S=$S B=$CARGO_TARGET_DIR/release/examples/m34_matrix K=$K CPUS=56-63 REPS=3 \
  ROWS="$S/controls.json:katsura-11@m31:f4
$S/controls.json:mq-dense-16-s16@m31:f4
$S/controls.json:eco-12@m31:f4" bash research/1941-indexed-term-sort/read.sh
python3 research/1941-indexed-term-sort/summarize.py $S/read.jsonl > summary.md
```

For the crossover, paste `crossover.rs.txt` into the `tests` module of `src/sorting.rs` and run
`cargo test --release --lib sorting::tests::crossover -- --ignored --nocapture --test-threads=1`.
