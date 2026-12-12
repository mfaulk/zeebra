# #1787: the small-field gap to grobx, counted and timed on the laptop

The finding is [`docs/research/1787-small-field-gap.md`](../../docs/research/1787-small-field-gap.md).

**Measured at:** Zeebra `610eb940653049ab18733665eb39364f039de07e` (`main`), grobx 0.202.1
`0ac297af` through `tools/external/grobx-driver`, Apple M4 Pro laptop (10 performance and 4
efficiency cores, 48 GiB, macOS arm64), rustc 1.99.1 release builds
(`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`), 2026-12-10. Unpinned,
with other agents building on the machine: every time here is a development figure. The counts
are machine-independent.

## Rows

| Row | Source | Field |
|---|---|---|
| `mq-dense-18-s18@gf31`, `mq-dense-20-s20@gf31` | `sig_f4_study --generate` (planted dense MQ, m = 2n, #1033) | GF(31) |
| `mq-dense-20-s20@m31` | the same generator, the control | 2³¹ − 1 |
| `gamba-minrank_d_3_p_2_q_7_r_2-15`, `…q_8…` | gamba fixtures at `f18c2db3`, SHA-256 checked (`docs/research/minrank-fixtures.md`) | GF(32003) |

The gamba files are GPL-3.0 and are not committed; `pack.py` drops every generator text, input
echo and basis text from the records, so only digests, counters, reports and clocks remain.

## Files

| File | What |
|---|---|
| `run.py` | the census: Zeebra's forced signature route at one worker with `--stages` and the split log, the same with `--lane16` (`--lane-check`), and grobx `exact_reduction` at one worker. Every arm must return one reduced-basis digest, and the lane arm the same work counters |
| `timing.py` | development timings of the scored command line (`m34_matrix --engine adaptive --memory-ceiling 24G`), the same with `--lane16`, and grobx, arm order rotated by repetition, peak RSS from `/usr/bin/time` (`-l` on macOS, `-v` on Linux). `--stages` adds the stage clocks (not a timing) |
| `summarize.py` | `tables.md` from the census and the timing files |
| `pack.py` | working files to the committed `.jsonl.gz` without input text |
| `census.jsonl.gz` | the census, five rows |
| `multi.jsonl.gz` | 8 and 10 workers, three repetitions a cell |
| `one.jsonl.gz` | one worker, one repetition a cell |
| `stages.jsonl.gz` | Zeebra with `--stages`, 1 and 8 workers, one repetition |
| `tables.md` | generated: `summarize.py census.jsonl.gz --timing one.jsonl.gz --timing multi.jsonl.gz` |

**The census build is not a timing build.** `research-work` replaces the field path's subtraction
loop with a density-tracing one and turns off the column scan (`sigf4/engine.rs`), so the census's
default-arm clocks are slower than the shipping path. Read times only from `timing.py`'s files.

## Reproduction

From the repository root, with Rust 1.99.1, the gamba checkout at `f18c2db3` in `$GAMBA`, and
scratch space outside the checkout:

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
CARGO_TARGET_DIR=$SCRATCH/census cargo +1.99.1 build --locked --release \
  --example m34_matrix --example sig_f4_study \
  --features research-stage-census,research-sigf4-split,research-work
CARGO_TARGET_DIR=$SCRATCH/plain cargo +1.99.1 build --locked --release --example m34_matrix
CARGO_TARGET_DIR=$SCRATCH/grobx cargo +1.99.1 build --locked --release \
  --manifest-path tools/external/grobx-driver/Cargo.toml
E=$SCRATCH/census/release/examples G=$SCRATCH/grobx/release/grobx-driver
python3 research/1787-small-field-gap/run.py $E/m34_matrix $G $E/sig_f4_study $SCRATCH/out \
  --gamba $GAMBA/examples --lane-check
P=$SCRATCH/plain/release/examples/m34_matrix
python3 research/1787-small-field-gap/timing.py $P $G $SCRATCH/out $SCRATCH/t/multi.jsonl \
  --workers 8,10 --repetitions 3
python3 research/1787-small-field-gap/timing.py $P $G $SCRATCH/out $SCRATCH/t/one.jsonl \
  --workers 1 --repetitions 1
python3 research/1787-small-field-gap/timing.py $P $G $SCRATCH/out $SCRATCH/t/stages.jsonl \
  --workers 1,8 --repetitions 1 --stages --arm zeebra-lane16 --arm zeebra
```

The bench-host stage of #1787 (products per second, paired ratios, pinned, at 1, 8 and 32
workers) is in [`bench-host/`](bench-host/README.md). It ran `timing.py`'s arms under
`tools/bench-reserve.sh run`, not as a `tools/bench-job` publication job.
