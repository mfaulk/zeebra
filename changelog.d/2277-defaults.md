### Changed

- `F4Reduction::support_term_sort` is on at `recommended` and `conventional` (#2277): conventional
  F4's setup sort on support keys, at 32 or more variables under a graded order. The basis is
  unchanged; set the field `false` for the earlier sort. Breaking: none.
- `SignatureTuning::bilinear_conventional` is on by default (#2277): under the adaptive engine an
  overdetermined partial bilinear input runs conventional F4 (`ShippingReason::Bilinear`). The
  basis is unchanged; set the field `false` for the signature route. Breaking: none.
