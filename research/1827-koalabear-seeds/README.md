# #1827: which KoalaBear Poseidon2 seeds have a base-field point

Reported in [`docs/research/koalabear-point-seeds.md`](../../docs/research/koalabear-point-seeds.md).
Existence only: the times in the records are not a read and are published nowhere.

- **What was run:** `survey.sh` (the Zeebra arm of `tools/external/point_pipeline.py`, 8 workers,
  1,200 s wall, 16 GiB RSS) on `pt-poseidon2-rf2-rp2-s0` to `-s7` and `pt-poseidon2-rf2-rp3-s0` to
  `-s5` at KoalaBear; `singular.sh` on R_P = 2 seeds 0–15 and on R_P = 3 seeds 0, 1 and 4.
- **Commit:** `577cd0e2ab1ee82e064eed40daf69427e925f586`, named in every record; its engine is
  `main` at `758f3a1e`.
- **Build:** `cargo build --release --example m34_matrix` with `RUSTC_WRAPPER=""`, thin LTO,
  16 codegen units. Singular from Homebrew.
- **Machine:** macOS laptop (Apple M4 Pro), unpinned and shared.

| File | What |
|---|---|
| `survey.sh` | the Zeebra run: `survey.sh EXAMPLES OUT.jsonl ROW...` |
| `records.jsonl.gz` | one `point-pipeline-v1` record per seed (14) |
| `singular.sh`, `singular_check.py` | the independent count: `singular.sh [--frobenius] NAME@FIELD...` |
