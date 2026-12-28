# #2570: the multi-modular product over five 31-bit primes

**Measured at:** `e4bf6b3e` (tag `measured/2570-multimodular-product`) against `6bdbc5ad`, its
base on `main`. The two `univariate_primitives` binaries were built with `cargo build --release`,
both with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, the base from
a `git archive` of `6bdbc5ad`, and run alternately with the order swapped each round. Apple M4 Pro
(aarch64, 14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-27. Homebrew FLINT 3.6.0 and NTL
11.6.0, drivers from `tools/external/provision-univariate-primitives.sh` (contract 2). Unpinned and
unreserved, no build of ours running, other agents' sessions running (`records/load.txt`), so
these are development figures. The write-up is
[`docs/research/2570-multimodular-product.md`](../../docs/research/2570-multimodular-product.md).

| File | What |
|---|---|
| `run.sh` | the two sets: base against head, and head against FLINT and NTL on the #1206 harness |
| `summarize.py` | the summary, from `ab.txt` |
| `records/ab.txt` | one line per process: `field primitive n binary workers round time_ns`, 5 rounds of 5 calls, 2^14–2^18 |
| `records/summary.md` | `summarize.py records/ab.txt` |
| `records/harness.md` | the harness's table at `THREADS` = 1 and 4 (Zeebra's path replaced by `<head>`) |
| `records/harness.jsonl.gz` | every number each harness arm printed |
| `records/profile.md` | the `sample` breakdown of the product at 2^16, before and after |
| `records/load.txt` | load averages and running `rustc` count before and after the sets |

## Reproduce

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
git checkout 6bdbc5ad && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <base>
git checkout e4bf6b3e && cargo build --release --example univariate_primitives
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <head>
PATH="$HOME/.local/opt/zeebra-ext/bin:$PATH" research/2570-multimodular-product/run.sh <base> <head> <out-dir>
python3 research/2570-multimodular-product/summarize.py <out-dir>/ab.txt
```
