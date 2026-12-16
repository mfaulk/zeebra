### Changed

- `grobner::first_point::solve` (#1981) passes each route's wall into F4 as a cancel, and a
  cancelled conventional F4 (`f4_observed`, an observer's `should_stop`) now stops during input
  normalisation and pair seeding, not only once batches start. Breaking: none.
