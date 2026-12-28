# #2428: structure, worker and allocation axes on the univariate primitive map

**Measured at:** `31cc9753`. The example binary was built from `35b9adac`, whose tree differs only
in `run.sh`, and `ntt_layout` from `31cc9753`. Apple M4 Pro (aarch64, 14 cores, 48 GB), macOS
15.6, 2026-12-27, `--release` with `CARGO_PROFILE_RELEASE_LTO=thin
CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`. Homebrew FLINT 3.6.0 and NTL 11.6.0, drivers built by
`tools/external/provision-univariate-primitives.sh` (contract 2). Unpinned and unreserved, with
other agents' builds running (`records/load.txt`), so these are development figures. The
write-up is [`docs/research/2428-primitive-axes.md`](../../docs/research/2428-primitive-axes.md).

| File | What |
|---|---|
| `run.sh` | the sweep: five sets on `tools/external/univariate-primitives-compare.sh` |
| `summarize.py` | the tables in `records/summary.md`, from the JSONL records |
| `records/<set>.md` | the harness's table for each set, with the target directory replaced by `<target>` |
| `records/<set>.jsonl.gz` | one line per row and arm: every number the arm printed (times, first call, RSS growth, and Zeebra's allocation counts) |
| `records/summary.md` | `summarize.py`'s output |
| `records/ntt-layout-goldilocks.txt` | `examples/ntt_layout.rs goldilocks min=12 max=20 blocks=0 rounds=5`: the blocked driver against the reference kernel, one worker |
| `records/load.txt` | load averages before and after each set |

The sets are `workers` (1, 2, 4, 8 threads), `ntt` (Zeebra's transform at 1–8 workers and at
mixed-radix lengths), `cliff` (`mulfft` at n = 2^k − 1 and 2^k), `planted` (shared factors and a
small squarefree part) and `structure` (dense and sparse). The first, larger plan was stopped
after 7 minutes, and its rows are not committed.

## Reproduce

```sh
brew install flint ntl
tools/external/provision-univariate-primitives.sh
export CARGO_TARGET_DIR=<private target dir> RUSTC_WRAPPER=""
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --example univariate_primitives
PATH="$HOME/.local/opt/zeebra-ext/bin:$PATH" research/2428-primitive-axes/run.sh \
  $CARGO_TARGET_DIR/release/examples/univariate_primitives <out-dir> [workers ntt cliff planted structure]
gzip -9 <out-dir>/*.jsonl
python3 research/2428-primitive-axes/summarize.py <out-dir>
```

On the bench host, put `tools/benchlock.sh <tag> taskset -c <cpus>` in front of `run.sh`.
