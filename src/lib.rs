//! Finite-field algebra with const-generic multivariate polynomial arity.

// Tried without each at `eb2c831d` (#1719; `cargo clippy --all-targets --all-features`). All three
// stay: 11 findings in 9 field files, each correct as written (a `Div` that multiplies by the
// inverse, or binary-field addition by XOR), so there is nothing to fix, only to suppress.
#![allow(clippy::suspicious_arithmetic_impl)]
// 35 findings in 21 files, index loops over limbs and several slices at once in arithmetic kernels.
#![allow(clippy::needless_range_loop)]
// 71 findings in 23 files, most from the operator-variant macros forwarding `&a op &b`.
#![allow(clippy::op_ref)]
// Macros for implementing Add/Sub/Mul/Div variants trigger these.
#![allow(non_local_definitions)]

// macros should be at the top in order for macros to be accessible in subsequent modules
#[macro_use]
pub mod macros;
pub mod acir;
pub mod air;
#[cfg(feature = "research-zdd")]
pub mod boolean;
pub mod ccs;
pub mod codes;
mod fft;
pub mod fields;
pub mod grobner;
pub mod halo2;
mod identities;
pub mod integers;
mod left_scalar_mul;
pub mod linalg;
mod lowering;
mod poly;
#[cfg(feature = "research-work")]
pub use poly::gcd_profile;
pub mod r1cs;
mod rings;
pub mod runtime_ring;
mod sorting;
pub mod uniqueness;

pub mod util;

#[cfg(test)]
pub(crate) mod test_support;

pub use fft::{
    bluestein_convolution_domain, bluestein_convolution_length, bluestein_transform, evaluate,
    evaluate_parallel, fft_multiplication_crossover, interpolate, interpolate_parallel,
    multimodular_multiplication_crossover, multiply, multiply_above, multiply_over_domain,
    multiply_over_domain_with, multiply_with, negacyclic_schoolbook, powers_of, try_interpolate,
    try_interpolate_parallel, try_multiply_multimodular, try_multiply_multimodular_with,
    try_multiply_via_fft, with_bluestein, DomainError, FFTDomain, InterpolateError,
    MultimodularError, NegacyclicDomain, NegacyclicError, NegacyclicPolynomial, ProductOptions,
    AUXILIARY_PRIMES,
};
pub use fields::{FiniteField, KnownOrder, ParseFieldElementError};
pub use identities::{One, Zero};
pub use poly::{
    berlekamp_massey, compose_mod, compose_mod_horner, div_with_remainder_with, eq_evaluate,
    eq_table, factorize, gcd, graeffe_2, graeffe_2_over_domain, graeffe_all_roots, graeffe_l,
    graeffe_root, graeffe_root_with_stats, hypercube_product_sum, inverse_exponent, is_irreducible,
    is_permutation_exponent, is_permutation_polynomial, kronecker_selected, lagrange_interpolate,
    lcm, multiply_bivariate, multipoint_evaluate, partial_bezout, permutation_exponents, pow_mod,
    resultant, resultant_at_formal_degrees, resultant_from_coefficients, roots, sumcheck_fold,
    sumcheck_round, try_multiply_kronecker, xgcd, BlockOrder, BlockOrderError, BlockOrderKind,
    BuildMonomialHasher, DenseMultilinearExtension, DivisionRoute, FactorizeBudget, FactorizeRoute,
    GcdError, GcdRoute, GraeffeError, GraeffeStats, ModularComposer, Monomial, MonomialHasher,
    MonomialMap, MonomialOrder, MonomialSet, MultilinearError, MultivariateFactorization,
    MultivariateFactorizeError, MultivariatePolynomial, NormalFormError, Polynomial,
    PolynomialParams, PowerPermutation, RootStream, RootStreamCounters, RootStreamError,
    SquarefreeError, SubgroupRoute, UnivariatePolynomial, WeightedOrder, WeightedOrderError,
    WeightedTieBreak, Xgcd, KRONECKER_CROSSOVER,
};
pub use poly::{
    conway_polynomial, conway_polynomial_coefficients, count_irreducibles,
    cyclotomic_factor_pattern, cyclotomic_polynomial, first_irreducible, is_primitive_polynomial,
    random_irreducible, random_primitive, CyclotomicError, CyclotomicFactorPattern,
    PolynomialSearchError,
};
pub use poly::{
    crt, discriminant, inverse_mod, is_squarefree, rational_reconstruct, PolynomialModularError,
};
pub use rings::Ring;
// Measurement and differential-testing hooks, not API. Each module keeps its own list in its
// `unstable` submodule, so a new hook needs no edit here.
#[doc(hidden)]
pub use fft::unstable::*;
#[doc(hidden)]
pub use poly::unstable::*;

/// The code examples in the README and in `docs/guide/`, compiled and run.
///
/// Those documents are where a reader meets the public API, so their examples are the ones most
/// worth keeping true. `cfg(doctest)` means this item exists only when doc tests are collected, so
/// the documents are not pulled into the rendered crate documentation — only their fenced Rust
/// blocks become tests. Every guide file is listed, because a guide added without a line here would
/// have examples nothing compiles.
#[cfg(doctest)]
#[doc = include_str!("../README.md")]
#[doc = include_str!("../docs/guide/README.md")]
#[doc = include_str!("../docs/guide/benchmarking.md")]
#[doc = include_str!("../docs/guide/cli.md")]
#[doc = include_str!("../docs/guide/development.md")]
#[doc = include_str!("../docs/guide/extension-field-encoding.md")]
#[doc = include_str!("../docs/guide/external-engines.md")]
#[doc = include_str!("../docs/guide/f4.md")]
#[doc = include_str!("../docs/guide/f4-matrix-files.md")]
#[doc = include_str!("../docs/guide/finite-fields.md")]
#[doc = include_str!("../docs/guide/galois-compatibility.md")]
#[doc = include_str!("../docs/guide/galois-migration-0.4.12.md")]
#[doc = include_str!("../docs/guide/grobner-bases.md")]
#[doc = include_str!("../docs/guide/julia.md")]
#[doc = include_str!("../docs/guide/linear-algebra.md")]
#[doc = include_str!("../docs/guide/ntt.md")]
#[doc = include_str!("../docs/guide/number-theory.md")]
#[doc = include_str!("../docs/guide/polynomials.md")]
#[doc = include_str!("../docs/guide/prime-field-preview.md")]
#[doc = include_str!("../docs/guide/python.md")]
#[doc = include_str!("../docs/guide/qldpc-migration-check.md")]
#[doc = include_str!("../docs/guide/reed-solomon.md")]
#[doc = include_str!("../docs/guide/r1cs.md")]
#[doc = include_str!("../docs/guide/rosetta.md")]
#[doc = include_str!("../docs/guide/runtime-ring.md")]
#[doc = include_str!("../docs/guide/sage.md")]
#[doc = include_str!("../docs/guide/solving-systems.md")]
#[doc = include_str!("../docs/guide/status.md")]
pub struct DocumentationExamples;
