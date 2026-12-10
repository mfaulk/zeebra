# #1858: the dispatcher on sparse overdetermined bilinear systems, on the laptop

The finding is
[`docs/research/1858-sparse-bilinear-dispatch.md`](../../docs/research/1858-sparse-bilinear-dispatch.md).

**Measured at:** Zeebra `4bcf62e7` (set `fit`, tag `measured/1858-grid`) and `22865608` (set
`heldout`, the features-only pass whose decisions the tables print, and #1850's rows), tag
`measured/1858-fitted`, branch `perf/1858-sparse-bilinear` on `main` `f9061ebb`; each record carries
its `commit`. `rows.rs` copied into `examples/` as `sparse_bilinear_rows.rs`. Apple M4 Pro laptop (10
performance and 4 efficiency cores, 48 GiB, macOS arm64), release build with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, 2026-12-10. Unpinned,
with two other agents building on the machine: every time here is a development figure. The arms
of one row run interleaved in one process, repetition `i` rotating the arm order by `i`.

## Files

| File | What |
|---|---|
| `rows.rs` | #1850's instrument (`research/1850-minrank-dispatch/rows.rs`) with `DispatchFeatures::top_variables`, `sparse_bilinear()` and the decision under `sparse_bilinear_conventional` (`sparse`) in each `features` line |
| `run.py` | the row list (fitted and held-out sets, declared before either was timed) and the loop |
| `fit.py` | scores candidate (share, ratio) thresholds on a set |
| `summarize.py` | `tables.md` from `runs.jsonl.gz` |
| `runs.jsonl.gz` | the records: the fitted pass at `4bcf62e7` (its `features` lines carry placeholder constants), the held-out pass and a features-only pass over both sets at `22865608`, last, whose decisions replace the earlier ones |
| `rows1850-features.jsonl.gz` | #1850's rows (`research/1850-minrank-dispatch/run.py --features-only`, gamba's fixture aside) as decisions at `22865608`: `adaptive`, `rule` (#1850's switch) and `sparse` |
| `tables.md` | generated |

`bilinear-7x7-s3-d50` and `bilinear-7x7-s3-d150` (square) were stopped by hand after conventional
F4 at one worker passed 5 minutes on an attempt; what they recorded is kept and listed at the end
of `tables.md`.

## Reproduction

From the repository root:

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cp research/1858-sparse-bilinear/rows.rs examples/sparse_bilinear_rows.rs
CARGO_TARGET_DIR=$SCRATCH/t cargo build --release --features research-sigf4 \
  --example sparse_bilinear_rows
B=$SCRATCH/t/release/examples/sparse_bilinear_rows
python3 research/1858-sparse-bilinear/run.py $B --set fit > runs.jsonl
python3 research/1858-sparse-bilinear/run.py $B --set heldout >> runs.jsonl
python3 research/1858-sparse-bilinear/run.py $B --features-only >> runs.jsonl
gzip -9 -n runs.jsonl
python3 research/1858-sparse-bilinear/summarize.py runs.jsonl.gz > tables.md
python3 research/1858-sparse-bilinear/fit.py runs.jsonl.gz
```

## Scores

`fit.py` on the fitted set, every candidate (the constants chosen: share under 0.90, m/n at least
1.25):

| Share < | m/n ≥ | W | Cells within 1.10 | Geomean regret | Worst |
|--:|--:|--:|--:|--:|--:|
| off |  | 1 | 15/32 | 2.29 | 31.55 |
| off |  | 8 | 6/32 | 4.06 | 43.08 |
| 0.50 | 1.20 | 1 | 25/32 | 1.38 | 31.55 |
| 0.50 | 1.20 | 8 | 17/32 | 1.94 | 43.08 |
| 0.50 | 1.25 | 1 | 25/32 | 1.38 | 31.55 |
| 0.50 | 1.25 | 8 | 17/32 | 1.94 | 43.08 |
| 0.50 | 1.33 | 1 | 22/32 | 1.64 | 31.55 |
| 0.50 | 1.33 | 8 | 14/32 | 2.50 | 43.08 |
| 0.50 | 1.50 | 1 | 22/32 | 1.64 | 31.55 |
| 0.50 | 1.50 | 8 | 14/32 | 2.50 | 43.08 |
| 0.50 | 1.75 | 1 | 19/32 | 1.98 | 31.55 |
| 0.50 | 1.75 | 8 | 10/32 | 3.33 | 43.08 |
| 0.60 | 1.20 | 1 | 24/32 | 1.40 | 31.55 |
| 0.60 | 1.20 | 8 | 18/32 | 1.90 | 43.08 |
| 0.60 | 1.25 | 1 | 24/32 | 1.40 | 31.55 |
| 0.60 | 1.25 | 8 | 18/32 | 1.90 | 43.08 |
| 0.60 | 1.33 | 1 | 22/32 | 1.64 | 31.55 |
| 0.60 | 1.33 | 8 | 14/32 | 2.50 | 43.08 |
| 0.60 | 1.50 | 1 | 22/32 | 1.64 | 31.55 |
| 0.60 | 1.50 | 8 | 14/32 | 2.50 | 43.08 |
| 0.60 | 1.75 | 1 | 19/32 | 1.98 | 31.55 |
| 0.60 | 1.75 | 8 | 10/32 | 3.33 | 43.08 |
| 0.67 | 1.20 | 1 | 24/32 | 1.40 | 31.55 |
| 0.67 | 1.20 | 8 | 18/32 | 1.90 | 43.08 |
| 0.67 | 1.25 | 1 | 24/32 | 1.40 | 31.55 |
| 0.67 | 1.25 | 8 | 18/32 | 1.90 | 43.08 |
| 0.67 | 1.33 | 1 | 22/32 | 1.64 | 31.55 |
| 0.67 | 1.33 | 8 | 14/32 | 2.50 | 43.08 |
| 0.67 | 1.50 | 1 | 22/32 | 1.64 | 31.55 |
| 0.67 | 1.50 | 8 | 14/32 | 2.50 | 43.08 |
| 0.67 | 1.75 | 1 | 19/32 | 1.98 | 31.55 |
| 0.67 | 1.75 | 8 | 10/32 | 3.33 | 43.08 |
| 0.75 | 1.20 | 1 | 25/32 | 1.36 | 31.55 |
| 0.75 | 1.20 | 8 | 19/32 | 1.81 | 43.08 |
| 0.75 | 1.25 | 1 | 25/32 | 1.36 | 31.55 |
| 0.75 | 1.25 | 8 | 19/32 | 1.81 | 43.08 |
| 0.75 | 1.33 | 1 | 23/32 | 1.59 | 31.55 |
| 0.75 | 1.33 | 8 | 15/32 | 2.38 | 43.08 |
| 0.75 | 1.50 | 1 | 23/32 | 1.59 | 31.55 |
| 0.75 | 1.50 | 8 | 15/32 | 2.38 | 43.08 |
| 0.75 | 1.75 | 1 | 19/32 | 1.98 | 31.55 |
| 0.75 | 1.75 | 8 | 10/32 | 3.33 | 43.08 |
| 0.80 | 1.20 | 1 | 26/32 | 1.23 | 11.00 |
| 0.80 | 1.20 | 8 | 22/32 | 1.51 | 12.67 |
| 0.80 | 1.25 | 1 | 26/32 | 1.23 | 11.00 |
| 0.80 | 1.25 | 8 | 22/32 | 1.51 | 12.67 |
| 0.80 | 1.33 | 1 | 26/32 | 1.36 | 13.99 |
| 0.80 | 1.33 | 8 | 18/32 | 1.99 | 15.38 |
| 0.80 | 1.50 | 1 | 26/32 | 1.36 | 13.99 |
| 0.80 | 1.50 | 8 | 18/32 | 1.99 | 15.38 |
| 0.80 | 1.75 | 1 | 21/32 | 1.71 | 13.99 |
| 0.80 | 1.75 | 8 | 12/32 | 2.83 | 33.01 |
| 0.90 | 1.20 | 1 | 28/32 | 1.09 | 3.06 |
| 0.90 | 1.20 | 8 | 27/32 | 1.13 | 9.48 |
| 0.90 | 1.25 | 1 | 28/32 | 1.09 | 3.06 |
| 0.90 | 1.25 | 8 | 27/32 | 1.13 | 9.48 |
| 0.90 | 1.33 | 1 | 29/32 | 1.19 | 13.99 |
| 0.90 | 1.33 | 8 | 22/32 | 1.50 | 15.38 |
| 0.90 | 1.50 | 1 | 29/32 | 1.19 | 13.99 |
| 0.90 | 1.50 | 8 | 22/32 | 1.50 | 15.38 |
| 0.90 | 1.75 | 1 | 23/32 | 1.56 | 13.99 |
| 0.90 | 1.75 | 8 | 14/32 | 2.42 | 33.01 |
| 0.95 | 1.20 | 1 | 27/32 | 1.14 | 4.24 |
| 0.95 | 1.20 | 8 | 28/32 | 1.09 | 9.48 |
| 0.95 | 1.25 | 1 | 27/32 | 1.14 | 4.24 |
| 0.95 | 1.25 | 8 | 28/32 | 1.09 | 9.48 |
| 0.95 | 1.33 | 1 | 29/32 | 1.19 | 13.99 |
| 0.95 | 1.33 | 8 | 22/32 | 1.50 | 15.38 |
| 0.95 | 1.50 | 1 | 29/32 | 1.19 | 13.99 |
| 0.95 | 1.50 | 8 | 22/32 | 1.50 | 15.38 |
| 0.95 | 1.75 | 1 | 23/32 | 1.56 | 13.99 |
| 0.95 | 1.75 | 8 | 14/32 | 2.42 | 33.01 |

On the held-out set, as shipped and with the chosen constants (read after they were committed):

| Share < | m/n ≥ | W | Cells within 1.10 | Geomean regret | Worst |
|--:|--:|--:|--:|--:|--:|
| off |  | 1 | 14/30 | 2.38 | 221.85 |
| off |  | 8 | 7/31 | 2.63 | 195.02 |
| 0.90 | 1.25 | 1 | 24/30 | 1.13 | 3.63 |
| 0.90 | 1.25 | 8 | 25/31 | 1.13 | 5.55 |
