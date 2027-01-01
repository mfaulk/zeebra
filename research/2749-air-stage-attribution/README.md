# #2749: the AIR chain's call by stage, against grobx, at heights 1–4

Reported in [`docs/research/2749-air-stage-attribution.md`](../../docs/research/2749-air-stage-attribution.md).

- **Commit:** Zeebra `b288d196`, tag `measured/2749-air-stage-attribution` (`main` at `1370c32f` plus this study's counters). `m34_matrix`
  and `air_chain` were built `cargo build --release --locked` (thin LTO, 16 codegen units),
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.95.0, from that tree before a rustfmt-only
  change. `m34_matrix` SHA-256 `03a9b64dd1c8f83a…`, `air_chain` `eb3b843b26e65aaf…`.
- **grobx:** 0.202.2 at `4062aef6` (the pinned comparand) through #1909's probe
  (`research/1909-air-chain-attribution/probe/`) with the rev changed, built with the driver's
  `Cargo.lock` and `rust-toolchain.toml` (1.99.1). SHA-256 `62f7440fbef3d053…`.
- **Inputs:** the Plonky3 export at `0d803737`, written by `tests/fixtures/air/export.rs
  --poseidon2 --chain-rows 8`. Heights 1–4 are prefixes of the pinned trace. The msolve-format
  inputs are `air_chain DIR h` (heights 1 and 2: `515bf972…` and `ea9bacfa…`, as in #1909). The
  catalog records come from `tools/air_chain_corpus.py` through `mkcat.py`: normalized input
  digests `04377913…`, `8db9b1d7…`, `1e7dd68f…` and `a41378d9…`.
- **Machine:** Apple M4 Pro (48 GiB), macOS 15.7.3, unpinned, 2027-01-01. Development figures.

## Files

| File | What |
|---|---|
| `run.sh` | The interleaved run: for each height, three repetitions of {1, 8} workers × {plain, staged, grobx plain, grobx default}, plus one `--route-only` run per height. Paths point at the session's scratch directory |
| `runs.jsonl.gz` | One line per attempt: `height`, `rep`, `workers`, `arm`, `/usr/bin/time` peak RSS and wall, and the `m34_matrix` reply or the probe's summary line |
| `grobx/h<h>-e<0\|1>.txt.gz` | grobx's full call report for one run per height: `e0` is plain F4 (echelon and signatures off), `e1` the default (both on); exact reduction on in both |
| `sample-h4-w1.txt.gz` | macOS `sample` (1 ms) of one height-4 call at one worker, whole process including the catalog parse |
| `analyze.py`, `percost.py` | The tables in the note: `python3 analyze.py <scratch>` and `python3 percost.py <scratch>` |
| `tree.py` | Direct children of a function in a `sample` call graph, summed by name |
| `mkcat.py` | Writes catalog records for any height 1–8 |
| `tables.md` | The two scripts' output |
