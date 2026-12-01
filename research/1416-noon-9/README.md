# Noon-9 against Noon-10 (#1416)

The note is [`docs/research/m37-noon-9-attribution.md`](../../docs/research/m37-noon-9-attribution.md).

**Measured at:** Zeebra `41a6f456`, grobx `8005a2a1` (stock, and the #1332 gated build), bench
host, CPU 12, **unreserved**, 2026-12-01. The clocks are for ratios and shares only.

| File | What |
|---|---|
| `paired-noon-9.jsonl.gz` | 5 interleaved rounds: `f4_signature` (`entry`), the forced signature engine (`sigf4`), grobx default, grobx gated |
| `paired-noon-10.jsonl.gz` | The same, 2 rounds |
| `grobx-plain-noon-9.jsonl.gz` | grobx with `signatures: false`, stock and gated, once each, unpinned |
| `conventional.jsonl.gz` | Zeebra's conventional F4 (`--engine f4 --stages`) at default limits: both rungs stop on the column limit |
| `split.jsonl.gz` | The `research-sigf4-split` + `research-sigf4-usage` build of the signature engine, both rungs |
| `summarize.py` | Prints every figure the note states |
| `session.sh` | The reads, as one script |

Every grobx line keeps the engine's whole `report`; the basis and input texts are dropped.

## Reproducing

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1416 RUSTC_WRAPPER=""
cargo build -j24 --profile release-fat --features research-sigf4 --example sig_f4_study
CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1416-split \
  cargo build -j24 --release --features research-sigf4-split,research-sigf4-usage --example sig_f4_study

INPUTS=/buildcache/cargo-target/zeebra-1328/inputs CPU=12 \
  FAT=/buildcache/cargo-target/zeebra-1416/release-fat/examples/sig_f4_study \
  SPLIT=/buildcache/cargo-target/zeebra-1416-split/release/examples/sig_f4_study \
  GROBX=/buildcache/cargo-target/zeebra-1321-grobx/release-fat/grobx-driver \
  GATED=/buildcache/cargo-target/zeebra-1321-gated/build/release/grobx-driver \
  research/1416-noon-9/session.sh /buildcache/cargo-target/zeebra-1416/out

python3 research/1416-noon-9/summarize.py
```

`INPUTS` is the M36 panel's input tree (`research/m36-scoreboard/scoreboard.py inputs`); the two
records are `wide64/noon-9/record.json` (SHA-256 `102bed9c…`) and `wide64/noon-10/record.json`
(`5b2319c1…`). The grobx binaries are the ones M36's manifests name: stock `24eadbca…`, gated
`c4462646…`.

The committed archives were taken by the same commands run one step at a time. Their plain,
conventional and split lines lack `rep` and `load1`, and the last two lack `arm`.

## Reading the split build

Its symbolic stage runs above the timed build's, because it clocks every reducer lookup and
separates monomial products from interning. Its `materialize_ns` is 2.6 s on Noon-9, where the
timed build spends 0.05 s outside its four stages, so it measures the instrumentation. Use its
counts and its shares within the symbolic stage.
