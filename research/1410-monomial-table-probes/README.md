# Monomial-table probes: records and scripts (#1410)

Raw material for [`docs/research/monomial-table-probes.md`](../../docs/research/monomial-table-probes.md).

**Measured at:** `88551677`, `examples/m34_matrix.rs`, `--release` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0. Prototype
arms are that commit plus a patch below, built from a working tree. Development mode on an Apple
M4 Pro laptop: unpinned, no reservation.

| File | What it is |
|---|---|
| `batch.patch` | prototype 1: products buffered 16 at a time, slots then entries prefetched, selected by `ZB_1410` (0 buffer only, 1 slots, 2 slots and entries; default 2). Also the `research-sigf4-probes` instrument. Not for merging: it reads the environment. |
| `rolling.patch` | prototype 2: a rolling prefetch `ZB_1410_D` terms ahead (default 8), `ZB_1410` 0 off, 1 slots (default), 2 slots and entries. The instrument, with `ZB_1410_ENTRY` (the entry size its caches see) and the largest exponent. Not for merging. |
| `ab.sh` | the interleaved A/B runner: arms are `NAME:BINARY:ENV=VALUE`, order rotates each repetition |
| `batch-w*.jsonl.gz`, `rolling-w*.jsonl.gz` | one record per solve: the runner's JSON plus `arm`, `rep`, `workers` and the load average |
| `probes/p64-*.line`, `probes/p32-*.line` | the instrument's line per row at one worker, with the caches seeing 64-byte and 32-byte entries |
| `summ.py`, `probes.py`, `tables.md` | the tables; `summ.py` fails on any digest disagreement between arms |
| `samples.txt` | top of macOS `sample`'s top-of-stack list for each row on the baseline binary, one worker |

## Reproduce

```sh
export CARGO_TARGET_DIR=<target> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py build \
  --qualify "$CARGO_TARGET_DIR/release/examples/m33_qualify" --out catalog.json
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" m34_base
git apply research/1410-monomial-table-probes/rolling.patch
cargo build --release --features research-sigf4 --example m34_matrix
cp "$CARGO_TARGET_DIR/release/examples/m34_matrix" m34_roll
CATALOG=catalog.json research/1410-monomial-table-probes/ab.sh roll-w1.jsonl 1 5 \
  "base:./m34_base:ZB_X=0,off:./m34_roll:ZB_1410=0,slot8:./m34_roll:ZB_1410=1,both8:./m34_roll:ZB_1410=2,slot16:./m34_roll:ZB_1410_D=16" \
  katsura-12@m31 mq-full-12-s0@m31 gen-chandrasekhar-h-12@m31
```

The study: build the patched tree with `--features research-sigf4-probes`, run one solve per row at
one worker with `ZB_1410_ENTRY` unset and with `ZB_1410_ENTRY=32`, and keep the stderr line that
starts `sigf4-probes ` as `probes/p64-<row>.line` and `probes/p32-<row>.line`. `ab.sh` reads the load
average with `sysctl vm.loadavg`, so it runs on macOS; on Linux, swap that for `/proc/loadavg` and
add `taskset`.

To check the committed tables against the committed records:

```sh
cd research/1410-monomial-table-probes
{ python3 summ.py base batch-w1.jsonl.gz batch-w14.jsonl.gz; echo
  python3 summ.py base rolling-w1.jsonl.gz rolling-w14.jsonl.gz; echo
  python3 probes.py probes; } | diff - tables.md
```
