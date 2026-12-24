### Removed

- `SignatureTuning::narrow_columns`, `packed_keys`, `row_reuse`, `table_prefetch` and
  `syzygy_levels` (#2277), with `sigf4::TablePrefetch`, the `sigf4::row_reuse` module,
  `SigF4Statistics::row_reuse` and `SyzygyStore::with_levels`. None was a default. Breaking: a
  caller that names one.
- `SignatureTuning::team_by_work`, `SIGNATURE_TEAM_WORK` and `SigF4Statistics::small_team_batches`
  (#2277); the signature team is the dispatcher's. Breaking: a caller that names one.
- `F4Reduction::tail_only_interreduction` (#2277); conventional F4's matrix interreduction is the
  full echelon form. Breaking: a caller that sets it.
- `linalg::lane::wide::FieldPivot::Narrow` (#2277), the two-byte column form of a field pivot.
  Breaking: a caller that builds or matches it.
