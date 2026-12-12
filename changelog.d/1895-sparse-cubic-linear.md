### Added

- `SignatureTuning::sparse_cubic_linear` (#1895), off by default: at one worker, hold
  `sparse_cubic` to inputs with a linear generator (`DispatchFeatures::sparse_cubic_linear()`,
  `DispatchFeatures::linear_generators`), so Poseidon2 at KoalaBear keeps the signature engine
  there. Breaking: a `SignatureTuning` or `DispatchFeatures` literal without `..` needs the field.
