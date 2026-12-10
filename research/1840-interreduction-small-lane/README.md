# #1840: the final interreduction in the small lane, on the laptop

The finding is
[`docs/research/1840-interreduction-small-lane.md`](../../docs/research/1840-interreduction-small-lane.md).

**Measured at:** Zeebra `5d748140` (tag `measured/1840-interreduction-small-lane`, `main` at
`45626544` plus the change), Apple M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB,
macOS arm64), rustc 1.99.1 release builds (`CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`), 2026-12-10. Unpinned, with other agents building on the
machine: every time here is a development figure. The counts are machine-independent.

## Rows

#1787's inputs, read from its `run.py` output directory (`catalog.json` per row, and `census.json`
for the reduced-basis digest every attempt must return):

| Row | Field |
|---|---|
| `gamba-minrank_d_3_p_2_q_7_r_2-15`, `…q_8…` | GF(32003) |
| `mq-dense-18-s18@gf31` (planted dense MQ, the no-harm control: its reduced basis is linear) | GF(31) |

The gamba files are GPL-3.0 and are not committed. No record here holds an equation: a reply
carries digests, counters and clocks.

## Files

| File | What |
|---|---|
| `run.py` | the reads: arms `lane16` and `lane16-ilane` (`--interreduction-lane`), and `default` and `default-ilane` without `--lane16`, rotated by repetition |
| `summarize.py` | `tables.md` from the records: digests, the counter comparison, median clocks |
| `sig.jsonl.gz` | the forced signature route (`--engine sig --stages`, `research-sigf4` build), 1 and 8 workers, `lane16` against `lane16-ilane`: digests and all counters |
| `sig-default.jsonl.gz` | the same without `--lane16`, MinRank q = 7 and planted MQ-18 |
| `stages.jsonl.gz` | the scored command line (`--engine adaptive --memory-ceiling 24G`) with `--stages`, 1 and 8 workers, three repetitions a cell |
| `timing.jsonl.gz` | the same without `--stages`: the call timings |
| `timing-default.jsonl.gz` | MinRank q = 7 without `--lane16`, with `--stages`, three repetitions |
| `tables.md` | generated: `summarize.py *.jsonl.gz` |

## Reproduction

From the repository root at the measured commit, with #1787's census directory in `$CENSUS`
(`research/1787-small-field-gap/README.md`, `run.py … --gamba $GAMBA`):

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
CARGO_TARGET_DIR=$SCRATCH/plain cargo build --locked --release --example m34_matrix
CARGO_TARGET_DIR=$SCRATCH/sig cargo build --locked --release --example m34_matrix \
  --features research-sigf4
P=$SCRATCH/plain/release/examples/m34_matrix S=$SCRATCH/sig/release/examples/m34_matrix
D=research/1840-interreduction-small-lane
R="--row gamba-minrank_d_3_p_2_q_7_r_2-15 --row gamba-minrank_d_3_p_2_q_8_r_2-15 --row mq-dense-18-s18@gf31"
python3 $D/run.py $S $CENSUS out/sig.jsonl --engine sig --stages --workers 1,8 --repetitions 1 $R
python3 $D/run.py $S $CENSUS out/sig-default.jsonl --engine sig --stages --workers 1,8 \
  --repetitions 1 --row gamba-minrank_d_3_p_2_q_7_r_2-15 --row mq-dense-18-s18@gf31 \
  --arm default --arm default-ilane
python3 $D/run.py $P $CENSUS out/stages.jsonl --workers 1,8 --repetitions 3 --stages $R
python3 $D/run.py $P $CENSUS out/timing.jsonl --workers 1,8 --repetitions 3 $R
python3 $D/run.py $P $CENSUS out/timing-default.jsonl --workers 1,8 --repetitions 3 --stages \
  --row gamba-minrank_d_3_p_2_q_7_r_2-15 --arm default --arm default-ilane
python3 $D/summarize.py out/*.jsonl > $D/tables.md
```

The pinned read (`tools/bench-job`, publication mode, 1, 8 and 32 workers) is the bench host's.
