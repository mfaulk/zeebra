# #1909: work counts of conventional F4 and grobx on the coupled AIR chain

Reported in [`docs/research/1909-air-chain-attribution.md`](../../docs/research/1909-air-chain-attribution.md).

- **Commit:** Zeebra `d048561f`. `m34_matrix` and `air_chain` were built with
  `cargo build --release --features research-sigf4 --example air_chain --example m34_matrix`,
  `CARGO_PROFILE_RELEASE_LTO=thin`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, rustc 1.95.0.
  `m34_matrix` SHA-256 `ab4b9f68…5d0d`.
- **grobx:** 0.202.1 at `0ac297af`. `probe/` is a scratch binary over grobx's library that sets
  the switches `grobx-driver` does not expose (`echelon`, `signatures`). It was built with the
  driver's `Cargo.lock` and `rust-toolchain.toml` copied beside it, under the profile in its
  `Cargo.toml`. SHA-256 `71194738…fd2b`. It is not built by CI.
- **Inputs:** the Plonky3 export at `0d803737`, written by `tests/fixtures/air/export.rs`;
  `air_chain DIR 1` and `air_chain DIR 2` in msolve format (SHA-256 `515bf972…` and
  `ea9bacfa…`); `python3 tools/campaign_manifest.py catalog --bin … --air … --row <id>` for the
  catalog records.
- **Machine:** Apple M4 Pro, macOS 15.7.3, unpinned, on 2026-12-12. Development figures.

## Files

| File | What |
|---|---|
| `zeebra.jsonl.gz` | `m34_matrix --engine f4 --task gb --stages --live-budget-mb 68720 --matrix-side 100000000` replies. `label`: `chain1-w1`, `chain1-w8`, `chain2-w1`, and `chain1-w1-r1`..`r3` (the repetitions) |
| `grobx.jsonl.gz` | One record per probe run: `label` (`grobx[2]-e<echelon>-s<signatures>-x<exact>-w<workers>`, or the `-c1-r<n>` repetitions), `row`, the probe's summary line and grobx's full call report |
| `sample.txt.gz`, `sample2.txt.gz` | macOS `sample` of `m34_matrix` at one worker on chain 1 (1 ms interval) and chain 2 (2 ms) |
| `grobx_sum.py` | Sums the `round` lines of a grobx report: `python3 grobx_sum.py <report.txt>` |
| `probe/` | The grobx probe: `grobx-probe FILE workers echelon signatures exact`, each switch `0` or `1` |
