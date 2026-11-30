//! Multilinear polynomials stored as their values on the Boolean hypercube, and the algebra of the
//! sumcheck protocol over them (#1370).
//!
//! A multilinear polynomial in `n` variables has degree at most one in each variable, and is
//! determined by its `2^n` values on `{0, 1}^n`. That table is the representation
//! ([`DenseMultilinearExtension`]); a sparse [`MultivariatePolynomial`](crate::MultivariatePolynomial)
//! of `2^20` terms is not a usable substitute.
//!
//! **Index convention.** Entry `b` of the table is the value at the point whose `i`-th coordinate
//! is bit `i` of `b`: `x_0` is the least significant bit. This is `ark-poly`'s convention, so tables
//! move between the two crates unchanged. Fixing "the first variable" fixes `x_0`, which pairs
//! adjacent entries `(2j, 2j + 1)`.

mod dense;
mod sumcheck;

pub use dense::{eq_evaluate, eq_table, DenseMultilinearExtension, MultilinearError};
pub use sumcheck::{hypercube_product_sum, sumcheck_fold, sumcheck_round};
