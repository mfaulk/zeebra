# #2550: the transform product and Newton division at 1, 2, 4 and 8 workers

**Measured at:** `0e09e577` (tag `measured/2550-product-workers`) against `b9a2a7f6`, its base on
`main`. The two `univariate_primitives` binaries were built with `cargo build --release` (thin LTO,
16 codegen units) and run alternately. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3,
rustc 1.95.0, 2026-12-27. Homebrew FLINT 3.6.0 and NTL 11.6.0, drivers from
`tools/external/provision-univariate-primitives.sh` (contract 2). Unpinned and unreserved, no
concurrent build, other agents' sessions running (load average 3.6–5.4, `records/load.txt`), so
these are development figures. The write-up is
[`docs/research/2550-product-workers.md`](../../docs/research/2550-product-workers.md).

| File | What |
|---|---|
| `run.sh` | the two sets: base against head, and head against FLINT and NTL on the #1206 harness |
| `summarize.py` | `records/summary.md`, from `records/ab.txt` |
| `records/ab.txt` | one line per process: `field primitive n binary workers round time_ns`, 5 rounds of 5 calls |
| `records/summary.md` | `summarize.py`'s output |
| `records/harness.md` | the harness's table at `THREADS` = 1, 2, 4, 8 (Zeebra's path replaced by `<head>`) |
| `records/harness.jsonl.gz` | every number each harness arm printed |
| `records/load.txt` | load averages and running `rustc` count before and after |

## Reproduce

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
git checkout b9a2a7f6 && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <base>
git checkout 0e09e577 && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <head>
PATH="$HOME/.local/opt/zeebra-ext/bin:$PATH" research/2550-product-workers/run.sh <base> <head> <out-dir>
python3 research/2550-product-workers/summarize.py <out-dir>/ab.txt
```

On the bench host, put `tools/benchlock.sh <tag> taskset -c <cpus>` in front of `run.sh` and set
`THREADS_LIST="1 16 32 64"`.
