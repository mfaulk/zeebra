# #2177 / #1941: ordered row insert and the indexed setup sort, on against off

The finding is [`docs/research/2177-ordered-row-insert.md`](../../docs/research/2177-ordered-row-insert.md).

**Measured at:** Zeebra `f248a477` (branch `perf/2177-ordered-row-insert`), on the bench host
(Threadripper PRO 5995WX) **without a reservation, beside other sessions' builds**: development
figures. One `m34_matrix` binary for every arm, `--release --locked --features research-sigf4`,
thin LTO, 16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.

- Arms: `off` (today), `ordered` (`--ordered-row-insert`, `F4Reduction::ordered_row_insert`),
  `indexed` (`--indexed-term-sort`, `F4Reduction::indexed_term_sort`), `both`.
- Inputs: the kept records `/buildcache/cargo-target/zeebra-1908/kept/poseidon2-air-chain-{1,2}@babybear.json`
  (read only), run `--engine adaptive` (route `Shipping(SparseCubic)`); the narrow controls
  Katsura-11, planted MQ-16 (`mq-dense-16-s16`) and Cyclic-7 over M31, run `--engine f4`, with
  records from `records.py`.

## Files

| File | What |
|---|---|
| `records.py` | The control rows' catalog records: `python3 records.py <repo> <sig_f4_study> controls.json` |
| `read.sh` | The read: four arms interleaved with the order rotated per repetition, unstaged and `--stages`, at 1 and 8 workers, taskset to one CCD |
| `read-a.jsonl.gz`, `summary-a.md` | Read A, CPUs 56–63: the AIR rows (its control rows were abandoned under another session's load on that CCD) |
| `read-b.jsonl.gz`, `summary-b.md` | Read B, CPUs 8–15, load average 60–150: every row; the controls come from it |
| `summarize.py` | Medians, per-repetition ratios against `off`, stage and remainder clocks, and the basis digest check |

Each reply line is `{"row", "workers", "rep", "arm", "staged", "reply"}`.

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2177 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build -j16 --locked --release --features research-sigf4 --example m34_matrix --example sig_f4_study
S=$CARGO_TARGET_DIR/read; mkdir -p $S
python3 research/2177-ordered-row-insert/records.py $PWD $CARGO_TARGET_DIR/release/examples/sig_f4_study $S/controls.json
S=$S B=$CARGO_TARGET_DIR/release/examples/m34_matrix K=/buildcache/cargo-target/zeebra-1908/kept \
  REPS=3 bash research/2177-ordered-row-insert/read.sh
python3 research/2177-ordered-row-insert/summarize.py $S/read.jsonl > summary-b.md  # CPUS=56-63 for read A
```
