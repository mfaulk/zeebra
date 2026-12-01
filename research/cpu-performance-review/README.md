# CPU performance review: records and scripts

Raw material for [`docs/research/cpu-performance-review.md`](../../docs/research/cpu-performance-review.md).

**Measured at:** `3176a60e`, `examples/m34_matrix.rs`, `--release` with line-table debug info,
rustc 1.99.1. Experiment arms are that commit plus `experiment.patch`, built from a working tree.
Development mode on the Threadripper PRO 5995WX: no reservation, no exclusive lock.

| File | What it is |
|---|---|
| `experiment.patch` | the three experiments, selected at run time by `ZB_EXP` (0 baseline, 1 batched bitset, 2 128-bit cells, 3 both, 4 128-bit cells with a column scan, 5 scan only) and `ZB_LANE=1` (signed lane step). Not for merging: it adds hidden trait methods and reads the environment. |
| `profile.sh`, `top.py`, `threads.py` | flat `perf` cycle profile of one panel row, its top symbols, and the main thread's share |
| `profiles.txt` | their output for the rows in the review |
| `goldilocks-loop.annotated.txt` | `perf annotate` of the 64-bit reducer loop on `mq-full-12-s0@goldilocks` |
| `kernels.rs`, `codegen.sh` | standalone copies of the audited loops and their instruction mix per target |
| `ab.sh`, `session.sh` | the interleaved A/B runner and the session that produced the records |
| `*.jsonl.gz` | one record per solve: the runner's JSON plus `arm`, `rep` and load average |
| `summarize.py`, `tables.md` | the tables; `summarize.py` fails on any digest disagreement between arms |

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-cpu-review RUSTC_WRAPPER=""
export TMPDIR="$CARGO_TARGET_DIR/tmp"; mkdir -p "$TMPDIR"
git apply research/cpu-performance-review/experiment.patch
CARGO_PROFILE_RELEASE_DEBUG=line-tables-only cargo build --release -j24 \
  --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py build \
  --qualify "$CARGO_TARGET_DIR/release/examples/m33_qualify" --out "$CARGO_TARGET_DIR/catalog.json"
export BIN="$CARGO_TARGET_DIR/release/examples/m34_matrix" CATALOG="$CARGO_TARGET_DIR/catalog.json"
research/cpu-performance-review/session.sh "$CARGO_TARGET_DIR/session"
research/cpu-performance-review/summarize.py base "$CARGO_TARGET_DIR"/session/*.jsonl
```

`session.sh` covers the `wide-*` and `lane-*` records. The `scanonly-*` records came from the same
`ab.sh` with arms `base:ZB_EXP=0,scanonly:ZB_EXP=5,scan:ZB_EXP=4`, 5 repetitions, on the rows they
list. Do not set `RUSTFLAGS`: it replaces the `x86-64-v3` floor.

To check the committed tables against the committed records:

```sh
cd research/cpu-performance-review
python3 summarize.py base wide-w1.jsonl.gz wide-w16.jsonl.gz lane-w1.jsonl.gz lane-w16.jsonl.gz \
  scanonly-w1.jsonl.gz scanonly-w16.jsonl.gz | diff - tables.md
```

The profiles need `T` (the target directory) and `W` (a directory holding `catalog.json`):
`profile.sh <id> <workers> <cpus>`. Run them one at a time; concurrent `perf record` sessions fail
on the mlock budget.
