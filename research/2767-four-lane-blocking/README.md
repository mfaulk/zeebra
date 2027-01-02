# #2767: four-lane blocking test, laptop A/B stage clocks

Reported by [`docs/research/2767-four-lane-blocking.md`](../../docs/research/2767-four-lane-blocking.md).

- **Arms.** `main` is `a918c165` (origin/main when measured). `lane4` is `320629f3`: `main` plus #2767's
  `blocks_pair`, which is the only difference in `src/`.
- **Build.** `cargo build --release --locked --features m34-narrow-shapes --example m34_matrix`,
  `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 CARGO_BUILD_JOBS=6`, the `release` profile (thin LTO, 16
  codegen units), rustc stable on aarch64-apple-darwin. Both sides carry
  [`narrow-shapes.patch`](narrow-shapes.patch), applied identically and not committed, so the narrow
  build has 2³¹ − 1 at 5, 7, 11 and 20 variables. A full-shape `m34_matrix` build did not finish in
  2 h 20 min on the shared laptop. Binary SHA-256: `main` `2dab95b4…3c34`, `lane4` `e96302fe…ed24`.
- **Machine.** Apple M4 Pro laptop, 48 GB, macOS 15, unpinned, shared with other agents' builds.
- **Rows.** [`catalog.json.gz`](catalog.json.gz), written by [`rows.py`](rows.py) piped into
  `tools/campaign_record.py --tool sig_f4_study`: Cyclic-5, Cyclic-7, Katsura-7, Katsura-11 (as
  `benchmark_systems` builds them), and `pmqt-20-s1`, 60 planted dense quadratics in 20 variables.
  It also holds `zb-col-grid-4x5@p31`, copied from `research/m34-structural-corpus/catalog.json`.
  The generated Cyclic-7 has the same `normalized_input_digest` as the corpus's `zb-cyclic-7@p31`.
- **Runs.** [`ab.py`](ab.py): `m34_matrix --engine f4 --task gb --stages`, at 1 and 8 workers, with arm
  order alternating per repetition. `records-loaded.jsonl.gz` has 9 pairs a cell, taken
  2027-01-02 14:40–16:21Z while another agent's release builds ran (load average 12–17).
  `records-quiet.jsonl.gz` is a second pass in which each pair starts only while no `rustc` runs
  (`utc`, `load1` and `rustc` are recorded per attempt).
- **Tables.** [`summary.py`](summary.py) gives `tables-*.md`: median ms for each arm, then the median
  of the per-pair ratios lane4 ÷ main with a 95% bootstrap interval.
