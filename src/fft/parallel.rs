use crate::{
    evaluate,
    fft::{
        blocked::{transform_blocked, Finish, Plan, Scalar},
        domain::FFTDomain,
    },
    try_interpolate, FiniteField, InterpolateError, Polynomial, UnivariatePolynomial,
};

/// Below this many points a parallel transform runs on the calling thread: the team's start and
/// its barriers cost more than the work they share.
const PARALLEL_MIN_SIZE: usize = 1 << 12;

/// Whether a transform of this size over this domain takes the multicore route.
fn parallel<F: FiniteField>(w: &FFTDomain<F>, workers: usize) -> bool {
    let n = w.size();
    workers > 1 && n >= PARALLEL_MIN_SIZE && n.is_power_of_two() && w.is_power_sequence()
}

/// [`evaluate`] on up to `workers` threads, the calling thread among them.
///
/// The result is identical to `evaluate`'s. A power-of-two domain of at least 2^12 points over a
/// field that is `Send + Sync` runs the cache-blocked radix-2 transform on a team of scoped
/// threads, joined before this returns; every other case, and `workers <= 1`, is `evaluate`.
///
/// # Panics
/// As [`evaluate`].
pub fn evaluate_parallel<F: FiniteField>(
    p: &impl Polynomial<F>,
    w: &FFTDomain<F>,
    workers: usize,
) -> Vec<F> {
    if !parallel(w, workers) {
        return evaluate(p, w);
    }
    let n = w.size();
    let d = p.degree() as usize;
    assert!(d < n, "p has degree {} but must be less than {}", d, n);
    let coefficients = p.coefficients();
    let mut values = vec![F::zero(); n];
    values[..coefficients.len()].copy_from_slice(coefficients);
    let plan = Plan::new::<F>(n, workers);
    transform_blocked(&mut values, w.powers(), plan, &Scalar, Finish::None);
    values
}

/// [`crate::interpolate`] on up to `workers` threads, with the same result and the same routing
/// as [`evaluate_parallel`]. The read-back and `1/n` scaling are shared out too.
///
/// # Panics
/// As [`crate::interpolate`].
pub fn interpolate_parallel<F: FiniteField>(
    x: &[F],
    w: &FFTDomain<F>,
    workers: usize,
) -> UnivariatePolynomial<F> {
    try_interpolate_parallel(x, w, workers).unwrap_or_else(|error| panic!("{error}"))
}

/// [`interpolate_parallel`], returning the ill-posed case as [`try_interpolate`] does.
pub fn try_interpolate_parallel<F: FiniteField>(
    x: &[F],
    w: &FFTDomain<F>,
    workers: usize,
) -> Result<UnivariatePolynomial<F>, InterpolateError> {
    if !parallel(w, workers) {
        return try_interpolate(x, w);
    }
    assert_eq!(x.len(), w.size());
    let size = F::new(w.size() as u64);
    if size.is_zero() {
        return Err(InterpolateError::SizeNotInvertible { size: w.size() });
    }
    let mut coefficients = x.to_vec();
    let plan = Plan::new::<F>(x.len(), workers);
    let finish = Finish::ReverseAndScale(size.inverse());
    transform_blocked(&mut coefficients, w.powers(), plan, &Scalar, finish);
    Ok(UnivariatePolynomial::from_coefficients(coefficients))
}

#[cfg(test)]
mod tests {
    use super::{evaluate_parallel, interpolate_parallel, try_interpolate_parallel};
    use crate::{
        evaluate,
        fields::{Bls12_381Fr, Bn254Fr, KoalaBear},
        interpolate, FFTDomain, FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
    };
    use rand::{prelude::StdRng, SeedableRng};

    /// Forward and inverse agree with the serial transforms at 2^1 to 2^16 and 1, 2, 4 and 8
    /// workers, across the size gate.
    fn agrees_with_serial<F: KnownOrder>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        for log_n in 1..=16u32 {
            let n = 1usize << log_n;
            let w = F::two_adic_root_of_unity(log_n, &mut rng);
            let domain = FFTDomain::from_generator(w, n);
            // Short of the domain, so the zero padding is exercised.
            let p = UnivariatePolynomial::<F>::rand((n - n / 4 - 1) as u64, &mut rng);
            let values: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let forward = evaluate(&p, &domain);
            let inverse = interpolate(&values, &domain);
            for workers in [1, 2, 4, 8] {
                assert!(
                    evaluate_parallel(&p, &domain, workers) == forward,
                    "forward, n = {n}, {workers} workers"
                );
                assert!(
                    interpolate_parallel(&values, &domain, workers) == inverse,
                    "inverse, n = {n}, {workers} workers"
                );
            }
        }
    }

    /// BN254 Fr.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_bn254() {
        agrees_with_serial::<Bn254Fr>(0x2367);
    }

    /// BLS12-381 Fr.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_bls12_381() {
        agrees_with_serial::<Bls12_381Fr>(0x2368);
    }

    /// KoalaBear.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_koalabear() {
        agrees_with_serial::<KoalaBear>(0x2369);
    }

    /// A size that is not a power of two takes the serial route and gives its result.
    #[test]
    fn test_parallel_falls_back_on_a_mixed_radix_size() {
        type F = KoalaBear;
        let mut rng = StdRng::seed_from_u64(127);
        let n = 127 * 64;
        let domain = FFTDomain::from_generator(F::root_of_unity(n as u64, &mut rng), n);
        let p = UnivariatePolynomial::<F>::rand(n as u64 - 1, &mut rng);
        let values = evaluate_parallel(&p, &domain, 8);
        assert_eq!(values, evaluate(&p, &domain));
        assert_eq!(interpolate_parallel(&values, &domain, 8), p);
    }

    /// The even half of a split domain is a power sequence and takes the parallel route.
    #[test]
    fn test_parallel_interpolate_over_the_even_half_of_a_split_domain() {
        type F = Bn254Fr;
        let mut rng = StdRng::seed_from_u64(8191);
        let n = 1 << 14;
        let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(14, &mut rng), n);
        let (evens, _) = domain.split();
        let values: Vec<F> = (0..n / 2).map(|_| F::random(&mut rng)).collect();
        assert_eq!(
            interpolate_parallel(&values, &evens, 4),
            interpolate(&values, &evens)
        );
    }

    /// The odd half is not a power sequence: it takes `interpolate`'s route and is refused there.
    #[test]
    #[should_panic(expected = "primitive")]
    fn test_parallel_interpolate_refuses_the_odd_half_as_serial_does() {
        type F = Bn254Fr;
        let mut rng = StdRng::seed_from_u64(8192);
        let n = 1 << 14;
        let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(14, &mut rng), n);
        let (_, odds) = domain.split();
        let values: Vec<F> = (0..n / 2).map(|_| F::random(&mut rng)).collect();
        interpolate_parallel(&values, &odds, 4);
    }

    /// The fallible form returns the polynomial on an invertible size.
    #[test]
    fn test_try_interpolate_parallel_round_trips() {
        type F = Bn254Fr;
        let mut rng = StdRng::seed_from_u64(4096);
        let domain = FFTDomain::from_generator(F::two_adic_root_of_unity(12, &mut rng), 1 << 12);
        let p = UnivariatePolynomial::<F>::rand((1 << 12) - 1, &mut rng);
        let values = evaluate_parallel(&p, &domain, 3);
        assert_eq!(try_interpolate_parallel(&values, &domain, 3), Ok(p));
    }
}
