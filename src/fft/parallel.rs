use crate::{
    evaluate,
    fft::{
        blocked::{transform_blocked, Finish, Packed, Plan},
        domain::FFTDomain,
        transform::transform_in_place,
    },
    try_interpolate, FiniteField, InterpolateError, Polynomial, UnivariatePolynomial,
};

/// Below this many points a parallel transform runs on the calling thread, whatever the field.
const PARALLEL_MIN_SIZE: usize = 1 << 12;

/// The fewest elements a team member is given: below it the member's start and its share of the
/// barriers cost more than its butterflies. Measured on an Apple M4 Pro as the size from which a
/// team of 2, 4 and 8 beats one thread on the same row (#2546): 2^14 on the packed 31-bit row,
/// 2^13 on the 8-byte scalar row (Goldilocks), 2^9 on BN254 Fr. A 4-byte scalar row is cheaper
/// per element than either, so it takes the packed row's grain; 16 bytes sits between.
fn grain<F: FiniteField>() -> usize {
    match std::mem::size_of::<F>() {
        _ if F::packed_butterflies() => 1 << 14,
        0..=4 => 1 << 14,
        5..=8 => 1 << 13,
        9..=16 => 1 << 11,
        _ => 1 << 9,
    }
}

/// The team a transform of `n` elements of `F` runs on when the caller offers `workers`: one
/// member per [`grain`] of elements, at most `workers`, and the calling thread alone below
/// `PARALLEL_MIN_SIZE`.
pub(crate) fn team<F: FiniteField>(n: usize, workers: usize) -> usize {
    if n < PARALLEL_MIN_SIZE {
        return 1;
    }
    workers.clamp(1, (n / grain::<F>()).max(1))
}

/// The team a transform over this domain runs on; 1 is the serial transform.
fn parallel<F: FiniteField>(w: &FFTDomain<F>, workers: usize) -> usize {
    let n = w.size();
    if n.is_power_of_two() && w.is_power_sequence() {
        team::<F>(n, workers)
    } else {
        1
    }
}

/// `values` transformed in place over the `n` powers in `domain`, a primitive `n`th root's, on
/// up to `workers` threads: the blocked driver on the field's own row on a team of [`team`], and
/// the serial `transform_in_place` when that team is one or `n` is not a power of two. The
/// transform products' forward and inverse transforms (#2550).
pub(crate) fn transform_in_place_with<F: FiniteField>(
    values: &mut [F],
    domain: &[F],
    workers: usize,
) {
    let n = values.len();
    let team = if n.is_power_of_two() && n == domain.len() {
        team::<F>(n, workers)
    } else {
        1
    };
    if team == 1 {
        transform_in_place(values, domain);
    } else {
        transform_blocked(
            values,
            domain,
            Plan::new::<F>(n, team),
            &Packed,
            Finish::None,
        );
    }
}

/// [`evaluate`] on up to `workers` threads, the calling thread among them.
///
/// The result is identical to `evaluate`'s. A power-of-two domain of at least 2^12 points over a
/// field that is `Send + Sync` runs the cache-blocked radix-2 transform, on the field's own
/// butterfly row, on a team of scoped threads joined before this returns. The team is at most
/// `workers` and grows with the domain, so that each member has enough elements to pay for its
/// start: over the packed 31-bit fields a team of two starts at 2^15 points and of eight at 2^17.
/// Every case left with a team of one is `evaluate`.
///
/// # Panics
/// As [`evaluate`].
pub fn evaluate_parallel<F: FiniteField>(
    p: &impl Polynomial<F>,
    w: &FFTDomain<F>,
    workers: usize,
) -> Vec<F> {
    let workers = parallel(w, workers);
    if workers == 1 {
        return evaluate(p, w);
    }
    let n = w.size();
    let d = p.degree() as usize;
    assert!(d < n, "p has degree {} but must be less than {}", d, n);
    let coefficients = p.coefficients();
    let mut values = vec![F::zero(); n];
    values[..coefficients.len()].copy_from_slice(coefficients);
    let plan = Plan::new::<F>(n, workers);
    transform_blocked(&mut values, w.powers(), plan, &Packed, Finish::None);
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
    let workers = parallel(w, workers);
    if workers == 1 {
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
    transform_blocked(&mut coefficients, w.powers(), plan, &Packed, finish);
    Ok(UnivariatePolynomial::from_coefficients(coefficients))
}

#[cfg(test)]
mod tests {
    use super::{evaluate_parallel, interpolate_parallel, team, try_interpolate_parallel};
    use crate::{
        evaluate,
        fields::{BabyBear, Bls12_381Fr, Bn254Fr, KoalaBear, Zp18446744069414584321},
        interpolate, FFTDomain, FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
    };
    use rand::{prelude::StdRng, SeedableRng};

    /// Forward and inverse agree with the serial transforms at 2^1 to 2^`highest` and 1, 2, 4
    /// and 8 workers, across every size where the team grows.
    fn agrees_with_serial<F: KnownOrder>(seed: u64, highest: u32) {
        let mut rng = StdRng::seed_from_u64(seed);
        for log_n in 1..=highest {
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
        agrees_with_serial::<Bn254Fr>(0x2367, 14);
    }

    /// BLS12-381 Fr.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_bls12_381() {
        agrees_with_serial::<Bls12_381Fr>(0x2368, 14);
    }

    /// KoalaBear, to the size where a team of eight starts on the packed row.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_koalabear() {
        agrees_with_serial::<KoalaBear>(0x2369, 17);
    }

    /// BabyBear.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_babybear() {
        agrees_with_serial::<BabyBear>(0x236a, 17);
    }

    /// Goldilocks, on the scalar row.
    #[test]
    fn test_parallel_transforms_agree_with_serial_over_goldilocks() {
        agrees_with_serial::<Zp18446744069414584321>(0x236b, 16);
    }

    /// A team grows with the transform: each member gets at least a grain of elements, so a
    /// small transform runs on the calling thread and a team of eight waits for eight grains.
    #[test]
    fn test_the_team_grows_with_the_transform() {
        type Goldilocks = Zp18446744069414584321;
        // The packed row over the 31-bit fields on aarch64; the 4-byte scalar row elsewhere.
        for (n, team_of) in [(1 << 12, 1), (1 << 14, 1), (1 << 15, 2), (1 << 16, 4)] {
            assert_eq!(team::<BabyBear>(n, 8), team_of, "BabyBear, n = {n}");
            assert_eq!(team::<KoalaBear>(n, 8), team_of, "KoalaBear, n = {n}");
        }
        assert_eq!(team::<BabyBear>(1 << 17, 8), 8);
        assert_eq!(team::<BabyBear>(1 << 20, 8), 8);
        assert_eq!(team::<BabyBear>(1 << 17, 3), 3);
        for (n, team_of) in [(1 << 12, 1), (1 << 13, 1), (1 << 14, 2), (1 << 15, 4)] {
            assert_eq!(team::<Goldilocks>(n, 8), team_of, "Goldilocks, n = {n}");
        }
        assert_eq!(team::<Goldilocks>(1 << 16, 8), 8);
        // The wide fields: a team of eight from 2^12, as before, and no more than 2^12 / 2^9.
        assert_eq!(team::<Bn254Fr>(1 << 12, 8), 8);
        assert_eq!(team::<Bn254Fr>(1 << 12, 64), 8);
        assert_eq!(team::<Bn254Fr>(1 << 11, 8), 1);
        assert_eq!(team::<Bn254Fr>(1 << 20, 64), 64);
        // One worker offered is one worker used.
        assert_eq!(team::<BabyBear>(1 << 20, 1), 1);
        assert_eq!(team::<BabyBear>(1 << 20, 0), 1);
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
