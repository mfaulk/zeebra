//! Finite Field Fast Fourier Transform (FFT) and Inverse Fast Fourier Transform (IFFT).

pub(crate) mod blocked;
mod bluestein;
pub(crate) mod cyclic;
mod domain;
mod evaluate;
mod interpolate;
pub(crate) mod multimodular;
pub(crate) mod multiply;
mod negacyclic;
mod parallel;
pub(crate) mod prime_factor;
pub(crate) mod transform;
pub(crate) mod wrap;

use crate::FiniteField;

pub use bluestein::{
    bluestein_convolution_domain, bluestein_convolution_length, bluestein_transform, with_bluestein,
};
pub use domain::{DomainError, FFTDomain};
pub use evaluate::evaluate;
pub use interpolate::{interpolate, try_interpolate, InterpolateError};
pub use multimodular::{
    try_multiply_multimodular, try_multiply_multimodular_with, MultimodularError, AUXILIARY_PRIMES,
};
pub use multiply::{
    fft_multiplication_crossover, multimodular_multiplication_crossover, multiply, multiply_above,
    multiply_over_domain, multiply_over_domain_with, multiply_with, try_multiply_via_fft,
    ProductOptions,
};
pub use negacyclic::{
    negacyclic_schoolbook, NegacyclicDomain, NegacyclicError, NegacyclicPolynomial,
};
pub use parallel::{evaluate_parallel, interpolate_parallel, try_interpolate_parallel};

/// Measurement hooks for `examples/bluestein_crossover.rs` and `examples/ntt_layout.rs`, not API.
#[doc(hidden)]
pub mod unstable {
    pub use super::prime_factor::{bluestein_crossover_unstable, dft_unstable};

    /// The reference radix-2 kernel, `values` in place over the `n` powers in `domain`.
    pub fn transform_reference_unstable<F: crate::FiniteField>(values: &mut [F], domain: &[F]) {
        super::transform::transform_reference(values, domain);
    }

    /// The blocked kernel (`examples/ntt_layout.rs`, #1367), with an explicit block and tile, or
    /// the default plan for `workers` where they are zero. `reversal` overrides the plan's bit
    /// reversal: `Some(0)` is the pairwise loop, `Some(q)` tiles of side `2^q` (#2268).
    pub fn transform_blocked_unstable<F: crate::FiniteField>(
        values: &mut [F],
        domain: &[F],
        block: usize,
        tile: usize,
        workers: usize,
        reversal: Option<u32>,
    ) {
        use super::blocked::{transform_blocked, Finish, Scalar};
        let plan = plan::<F>(values.len(), block, tile, workers, reversal);
        transform_blocked(values, domain, plan, &Scalar, Finish::None);
    }

    /// [`transform_blocked_unstable`] with the field's own butterfly row, which is packed over
    /// the 31-bit Montgomery fields on aarch64 and the scalar row elsewhere (#1208).
    pub fn transform_packed_unstable<F: crate::FiniteField>(
        values: &mut [F],
        domain: &[F],
        block: usize,
        tile: usize,
        workers: usize,
        reversal: Option<u32>,
    ) {
        use super::blocked::{transform_blocked, Finish, Packed};
        let plan = plan::<F>(values.len(), block, tile, workers, reversal);
        transform_blocked(values, domain, plan, &Packed, Finish::None);
    }

    fn plan<F>(
        n: usize,
        block: usize,
        tile: usize,
        workers: usize,
        reversal: Option<u32>,
    ) -> super::blocked::Plan {
        let mut plan = super::blocked::Plan::new::<F>(n, workers);
        if let Some(bits) = reversal {
            plan.reversal_bits = bits;
        }
        if block > 0 {
            plan.block = block;
        }
        if tile > 0 {
            plan.tile = tile;
        }
        plan
    }
}

/// Split x into its even-indexed and odd-indexed elements.
fn evens_and_odds<T: Clone>(x: &[T]) -> (Vec<T>, Vec<T>) {
    let evens: Vec<T> = x.iter().step_by(2).cloned().collect();
    let odds: Vec<T> = x.iter().skip(1).step_by(2).cloned().collect();
    (evens, odds)
}

/// Compute the powers 1, w, w^2, ..., w^{n-1}
///
/// The first eight powers are a chain of products by `w`, and each later one is the power eight
/// places back times `w^8`. The products then do not wait on each other, as a single chain's
/// latency would make them do (#2570). The values are the same.
pub fn powers_of<F: FiniteField>(w: &F, n: usize) -> Vec<F> {
    let mut powers = vec![F::one(); n];
    let mut power = F::one();
    for p in powers.iter_mut().take(POWER_CHAINS) {
        *p = power;
        power *= *w;
    }
    // `power` is now `w^POWER_CHAINS` whenever the loop below runs.
    for i in POWER_CHAINS..n {
        powers[i] = powers[i - POWER_CHAINS] * power;
    }
    powers
}

/// The independent product chains [`powers_of`] runs.
const POWER_CHAINS: usize = 8;

#[cfg(test)]
mod tests {
    use crate::{
        fft::powers_of, fields::PrimeFieldElement64, poly::UnivariatePolynomial, FiniteField,
    };

    /*
    Performing polynomial evaluations with Sage:

    sage: R.<x>=GF(5)[]
    sage: f=x^2
    sage: f(5)
    0
     */

    /// Creates a polynomial in F whose coefficients are given as u64s.
    pub(crate) fn to_polynomial<F: FiniteField>(coefficients: &[u64]) -> UnivariatePolynomial<F> {
        let coefficients_in_f: Vec<_> = coefficients.iter().map(|c| F::new(*c)).collect();
        UnivariatePolynomial::new(&coefficients_in_f)
    }

    #[test]
    // Should compute w^0, ..., w^{n-1}.
    fn test_get_powers() {
        type F = PrimeFieldElement64<13>;
        let w = F::new(4);
        let powers = powers_of(&w, 16);
        for i in 0..powers.len() {
            assert_eq!(powers[i], w.pow(i as u128));
        }
    }

    /// Every length around the number of chains, empty included, gives `w^i` at index `i` (#2570).
    #[test]
    fn test_powers_of_every_length_around_the_chains() {
        type F = PrimeFieldElement64<18446744073709551557>;
        let w = F::new(0x1234_5678_9abc_def1);
        for n in 0..=3 * super::POWER_CHAINS + 1 {
            let powers = powers_of(&w, n);
            assert_eq!(powers.len(), n);
            for (i, power) in powers.iter().enumerate() {
                assert_eq!(*power, w.pow(i as u128), "length {n}, index {i}");
            }
        }
    }
}
