# #2578: the multi-modular crossovers on the 31-bit primes

**Measured at:** `db4f1c55` (tag `measured/2578-multimodular-crossovers`) against `0ffe5031`, its
base on `main`. The base `univariate_primitives` and `multimodular_crossover` binaries were built
from #2577's head, whose `src/` and `examples/` are identical to `0ffe5031`. Every binary was built
with `cargo build --release` and `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS 15.7.3,
rustc 1.95.0, 2026-12-28. Homebrew FLINT 3.6.0 and NTL 11.6.0, drivers from
`tools/external/provision-univariate-primitives.sh` (contract 2). Unpinned and unreserved, another
agent's build running (`records/load.txt`), so these are development figures. The write-up is
[`docs/research/2578-multimodular-crossovers.md`](../../docs/research/2578-multimodular-crossovers.md).

| File | What |
|---|---|
| `ab.sh` | base against head (or any `ARMS`), alternately, every (field, primitive, n) cell: `field primitive n arm workers round time_ns` per line |
| `summarize.py` | each arm's median over the first arm's, per cell, from `ab.sh`'s lines |
| `records/sweep/sweep-{1,2,3}.md` | `multimodular_crossover min_log=8 max_log=14 fine` on the base binary, three runs |
| `records/sweep/edges.md` | the same binary at the lengths just past a power of two (`lens=`) |
| `records/ab.txt`, `summary.md` | `db4f1c55` against base, the main grid, 5 rounds of 5 calls |
| `records/edges.txt`, `edges-summary.md` | the same, at the sizes just past each power of two |
| `records/recheck.txt`, `recheck-summary.md` | five cells first above 1.02, again at 9 rounds of 20 calls |
| `records/harness.md`, `harness.jsonl.gz` | `db4f1c55` against FLINT and NTL on the #1206 harness, one thread, outputs compared byte for byte |
| `records/first-head/` | the first candidate, `e2c632f7` (1536 and 5120 for every consumer), against base: grid, edges, recheck |
| `records/cyclic-unchanged/` | the second, `17897b73` (1536 and 5120, cyclic products on 4096 and 32768), against base, and its harness |
| `records/arms/` | exploratory arms from one uncommitted build on `0ffe5031` that read the crossovers from environment variables: `B` 5120/1536, `C` the same with cyclic products from half of it, `D` 4096/1024 |
| `records/load.txt` | load averages and running `rustc` count around the final sets |

## Reproduce

```sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
git checkout 0ffe5031 && cargo build --release --example univariate_primitives --example multimodular_crossover
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <base>
git checkout db4f1c55 && cargo build --release --example univariate_primitives --example multimodular_crossover
cp $CARGO_TARGET_DIR/release/examples/univariate_primitives <head>
$CARGO_TARGET_DIR/release/examples/multimodular_crossover min_log=8 max_log=14 fine
research/2578-multimodular-crossovers/ab.sh <base> <head> <out>/ab.txt
python3 research/2578-multimodular-crossovers/summarize.py <out>/ab.txt
PATH="$HOME/.local/opt/zeebra-ext/bin:$PATH" THREADS=1 FIELDS="m31 p64m59" PRIMITIVES="divrem mulfft" \
  SIZES="4096 8192 16384 65536 262144" ROUNDS=3 tools/external/univariate-primitives-compare.sh <head> <work>
```

`ab.sh` takes `FIELDS`, `PRIMITIVES`, `SIZES`, `ROUNDS`, `REPS`, `THREADS_LIST` and `ARMS` from the
environment. The edge set is `SIZES="544 640 704 832 896 1032 1056 1088 1152 1216 1408 2112 2176
2432"` over `p64m59` and `SIZES="2080 2176 2560 2816 3328 3456 3584 4128 4224 4352 4608 4864 5632
8320 8704 9216"` over `m31`.
