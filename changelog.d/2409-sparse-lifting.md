### Added

- `FactorizeBudget::with_sparse_lifting` (#2409): multivariate factors found by sparse
  interpolation from bivariate images, verified and falling back to the dense lift; the default.
  Up to 1,000 times faster where the dense lift filled the polynomial in. Breaking: none.
