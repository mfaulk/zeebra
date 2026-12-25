### Added

- `SignatureTuning::ranked_on_bilinear` and `SignatureDispatch::ranked_on_bilinear` (#2277): a
  dispatch rule that sets the ranked cascade for a bilinear input kept on the signature route.
  Breaking: a struct literal naming every field of either type.

### Changed

- `SignatureTuning::ranked_on_bilinear` is on by default (#2254), off in `F4Options::baseline()`.
  Breaking: none; the basis is unchanged, and setting the field to `false` restores the kept
  cascade.
