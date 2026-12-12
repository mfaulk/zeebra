### Added

- `SignatureTuning::sparse_cubic_linear` (#1895), off by default: at every worker count, send a
  sparse input of degree 3 or more that has a linear generator
  (`DispatchFeatures::sparse_cubic_linear()`, `ShippingReason::SparseCubicLinear`) to conventional
  F4. Breaking: a `SignatureTuning` or `DispatchFeatures` literal without `..` needs the new field.
