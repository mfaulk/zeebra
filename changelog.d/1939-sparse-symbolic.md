### Added

- `F4Reduction::sparse_symbolic` and `MonicBasis::index_sparse_terms` (#1939): above 32
  variables, the serial symbolic closure on support lists. Same rows, columns and basis; off by
  default. Breaking: a struct literal of `F4Reduction` without `..`.
