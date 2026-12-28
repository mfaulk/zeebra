# #2567: Newton division on cyclic products

**Measured at:** `a0bda3bc` (tag `measured/2567-middle-product-division`) against `0fa7db16`,
its base on `main` (the binary was built from `45667e80`, the same tree). The two
`univariate_primitives` binaries were built with `cargo build --release`, both with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, and run alternately.
Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-27. Homebrew FLINT
3.6.0 and NTL 11.6.0, drivers from `tools/external/provision-univariate-primitives.sh`
(contract 2). Unpinned and unreserved, no concurrent build, other agents' sessions running
(`records/load.txt`), so these are development figures. The write-up is
[`docs/research/2567-middle-product-division.md`](../../docs/research/2567-middle-product-division.md).

| File | What |
|---|---|
| `run.sh` | the two sets: base against head, and head against FLINT and NTL on the #1206 harness |
| `summarize.py` | the summaries, from an `ab.txt`-format file |
| `records/ab.txt` | one line per process: `field primitive n binary workers round time_ns`, 5 rounds of 5 calls, 2^10–2^18 |
| `records/summary.md` | `summarize.py records/ab.txt` |
| `records/small.txt` | 2^6–2^11 with BN254 `Fr` (20 calls a process), then BN254 at 32, 64 and 96 (11 rounds of 200) |
| `records/summary-small.md` | `summarize.py records/small.txt` |
| `records/layout-control.txt` | BN254 `mul` and `gcd`, code this change does not touch, in the same two binaries |
| `records/harness.md` | the harness's table at `THREADS` = 1 and 4 (Zeebra's path replaced by `<head>`) |
| `records/harness.jsonl.gz` | every number each harness arm printed |
| `records/load.txt` | load averages and running `rustc` count before and after the main set |

## Reproduce

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
git checkout 0fa7db16 && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <base>
git checkout a0bda3bc && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <head>
PATH="$HOME/.local/opt/zeebra-ext/bin:$PATH" SIZES="1024 4096 16384 32768 65536 131072 262144" \
  research/2567-middle-product-division/run.sh <base> <head> <out-dir>
HARNESS=0 REPS=20 FIELDS="goldilocks koalabear p64m59 bn254fr" SIZES="64 128 256 512 2048" \
  research/2567-middle-product-division/run.sh <base> <head> <out-small>
python3 research/2567-middle-product-division/summarize.py <out-dir>/ab.txt
```

On the bench host, put `tools/benchlock.sh <tag> taskset -c <cpus>` in front of `run.sh`.
