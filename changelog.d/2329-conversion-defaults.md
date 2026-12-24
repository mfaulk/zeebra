### Changed

- `FglmControl::unlimited()` (#2329) certifies a fresh scalar Wiedemann conversion from its
  transpose moments and parks one product team at `PARKED_CELLS_PER_WORKER` (25,000) cells a
  member. Breaking: none; `without_moment_certificate()` and `without_parked_products()`
  restore the earlier behaviour.
- `FglmOptions::recommended().dependence_workers` is 16 (#2329): the classical walk's dependence
  stage runs on a team. Breaking: none; `with_dependence_workers(1)` is the serial walk. The
  basis and every counter are unchanged.

### Removed

- The fill-gated projection (#2329, #1978): `transform::fill_gate`, `eliminate_affine_gated`,
  `solve_one_projected`, `solve_one_eliminated`, `has_affine_generator`, `FillGate`,
  `GatedElimination`, `ProjectedSolve` and `first_point::Options::projection`. Breaking: a caller
  of any of them; `eliminate_affine` and `first_point::solve` remain.
