### Changed

- Every one-point entry point (`solve_one` and its forms, `solve_one_planned`,
  `first_point::solve`) opens with a propagation probe under a work limit (#2329), then runs the
  complete route. Breaking: see the next two entries; `SolveOptions::complete_only()` restores
  the complete route alone.
- A system that is not zero-dimensional and has one base-field point the probe reaches returns
  that point, where `solve_one` returned `Err(SolveError::PositiveDimensional)` (#2329).
  Breaking: a caller that relies on the error.
- `first_point::Options` holds the pipeline's `SolveOptions` as `solve` (#2329) in place of its
  own `max_forks`, `strategy`, `f4` and `fglm`, and `Report` gains `error` and `statistics`.
  Breaking: a caller that sets those fields or builds a `Report`.

### Added

- `SolveOptions::probe`, `PointProbe`, `ProbeRecord`, `SolveStatistics::probe`,
  `SolveStages::probe`, `SolvePlan::opening`, `Opening` and `ExperimentRecord::probe` (#2329): the
  probe's limit and what it did. Breaking: a struct literal of `SolveOptions`, `SolveStatistics`,
  `SolveStages`, `SolvePlan` or `ExperimentRecord` that names every field.
- `solve_one_controlled` and `first_point::solve_with_control` (#2329): the one-point pipeline
  under a caller's `FglmControl`, with `SolveError::StoppedByControl` for a stop in the search.
  Breaking: an exhaustive match on `SolveError`.
