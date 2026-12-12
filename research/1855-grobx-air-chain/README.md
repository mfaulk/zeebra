# The coupled AIR chain under grobx, once its adapter accepts 314 variables (#1855)

Reported in [`docs/research/1855-grobx-air-chain.md`](../../docs/research/1855-grobx-air-chain.md).

`record.jsonl.gz` holds two `point-pipeline-v1` records of `poseidon2-air-chain-1@babybear`
(314 variables, 314 equations), one attempt each:

| Line | Arm | Binary | SHA-256 |
|---|---|---|---|
| 1 | `grobx` | `grobx-driver`, `cargo build --release --locked` in `tools/external/grobx-driver` | `7e0e18e5176bd4dcfa2f6649177e4cbf8f8c6e9a265380761d64ce426fe96e36` |
| 2 | `zeebra` | `m34_matrix`, `cargo build --release --locked --features research-sigf4 --example m34_matrix` | `74a1c885b247ebf97ac6f31c5a924970ee82f2de91b4d48539c4989a0e406690` |

- **Commit:** `28f72318` for both builds (`main` `5f5df7e0` plus the adapter change), with
  `RUSTC_WRAPPER=""` and `CARGO_INCREMENTAL=0`; rustc 1.99.1; grobx 0.202.1 at `0ac297af`.
- **Machine:** the bench host, 2026-12-12. `taskset -c 40-55`, which is outside the standing
  reservation of CCDs 1 to 4. Development reads beside other sessions: no reservation, no
  `bench-job`, no contamination record.
- **Input:** the record package A's job `41bee1485410` read (#1804), SHA-256 `57525f76…`.

```sh
taskset -c 40-55 python3 tools/external/point_pipeline.py run --arm <grobx|zeebra> \
    --row poseidon2-air-chain-1@babybear --catalog <record.json> --workers 16 --wall-s 1740 \
    --rss-mib 65536 --tier discovery --grobx <grobx-driver> --zeebra <m34_matrix> \
    --msolve <msolve> --roots <flint-primitives-driver> --scratch <dir>
```
