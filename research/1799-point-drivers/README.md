# #1799: comparand pipelines to a verified point, laptop smoke

Reported in [`docs/research/comparand-point-drivers.md`](../../docs/research/comparand-point-drivers.md).

- **What was run:** `smoke.sh`, which runs `tools/external/point_pipeline.py run` for the
  `zeebra`, `msolve` and `grobx` arms on seven small `T-PT1` rungs, one worker, one attempt a cell,
  300 s wall, 8 GiB RSS. Each verified point was also mutated one coordinate at a time and every
  mutation was rejected (`mutations_rejected`).
- **Commit:** `46b668115f06e2e491a8b5bc75955b73f0424f71`, named in every record.
- **Build:** `cargo build --release --example m34_matrix` and
  `cargo build --release --features research-sigf4 --example sig_f4_study`, `RUSTC_WRAPPER=""`,
  rustc 1.95.0. grobx 0.202.1 (`0ac297af`): `tools/external/grobx-driver` built with
  `cargo +1.99.1 build --release --locked` (thin LTO, not the provisioner's `x86-64-v3`
  `release-fat`). msolve 0.11.0 from Homebrew. FLINT 3.6.0 (Homebrew) behind
  `flint-primitives-driver`, built by `tools/external/provision-univariate-primitives.sh`.
- **Machine:** macOS 15.7.3 laptop, Apple M4 Pro, unpinned and shared. These are development
  figures: they show that each route runs and what its stages are, not how fast it is.

| File | What |
|---|---|
| `smoke.sh` | the run: `smoke.sh EXAMPLES GROBX_DRIVER MSOLVE FLINT_PRIMITIVES OUT.jsonl` |
| `records.jsonl.gz` | one `point-pipeline-v1` record per attempt (21) |
| `tables.md` | `point_pipeline.py table records.jsonl.gz`, generated |
