### Added

- `SignatureTuning::ranked_on_bilinear` and `SignatureDispatch::ranked_on_bilinear` (#2277): an
  opt-in dispatch rule that sets the ranked cascade for a bilinear input kept on the signature
  route. Off by default. Breaking: a struct literal naming every field of either type.
