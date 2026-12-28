### Added

- `SignatureTuning::keep_unreached` (#1918), off by default: a batch the parallel cascade gives
  up at a promotion keeps the rows no promotion reaches and redoes only the others. Bases are
  unchanged. `SigF4Statistics::claim_unreached_kept` and `claim_unreached_redone` count the
  targets kept and redone. Breaking: none.
