### Fixed

- CCS expansion now counts zero products for an empty matrix row in any factor position
  (#1368). Unrepresentable counts return a limit error even with `max_products` set to
  `usize::MAX`. No API changes.
