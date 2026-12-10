### Added

- `FglmOptions::dependence_workers` and `with_dependence_workers` (#1779): a team for the classical
  walk's dependence stage, with the lex basis and every counter unchanged at every count. Off (1)
  in every preset; `m34_matrix --dependence-workers N` sets it. Breaking: only a struct literal
  that names every field.
