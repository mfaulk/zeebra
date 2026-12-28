//! Polynomial multiplication over a word-size prime field with no usable two-adic root (#1226).
//!
//! A field such as `2^64 - 59` has two-adicity 2, so no power-of-two transform of useful size
//! exists in it and [`multiply`](super::multiply) used to fall back to Karatsuba at every degree.
//! This route never transforms in the target field. It lifts the coefficients to integers in
//! `[0, p)`, computes their integer product modulo `k` NTT-friendly 64-bit primes (one transform
//! each), recombines the `k` residues by the Chinese remainder theorem in Garner's mixed-radix form,
//! and reduces the result into the target field. The technique is textbook (von zur Gathen and
//! Gerhard, *Modern Computer Algebra*, §8.3), and FLINT and NTL both multiply over a general modulus
//! this way. The code here is written from that description, not from either library.
//!
//! # The coefficient bound
//!
//! With `a_i` and `b_j` lifted to `[0, p - 1]`, coefficient `c_t = sum_{i + j = t} a_i b_j` of the
//! integer product has at most `m = min(len a, len b)` terms, so `0 <= c_t <= m (p - 1)^2`. CRT
//! over primes whose product is `M` determines `c_t mod M`, and that is `c_t` itself exactly when
//! `m (p - 1)^2 < M`. [`auxiliary_prime_count`] takes the smallest prefix of [`AUXILIARY_PRIMES`]
//! for which that holds, checked in exact 256-bit arithmetic, and refuses when none does.
//!
//! The refusal is defensive for the lengths the transforms admit. A product has at most `2^32`
//! coefficients, because Goldilocks' two-adicity of 32 bounds the transform. So `m < 2^32` and
//! `m (p - 1)^2 < 2^160`, while the three primes multiply to more than `2^191`. One prime suffices
//! for a tiny `p`, two up to about `2^48` at any admitted length, and three for the rest of the word.
//!
//! # Two sets of primes
//!
//! Where the 31-bit transform has a packed kernel (aarch64 today), a product of up to `2^22`
//! points runs over the [`SMALL_PRIMES`] instead (#2570): five 31-bit primes in place of three
//! 64-bit ones for a 64-bit modulus, three in place of two for Mersenne-31. Each of their
//! transforms costs a third to a half of a 64-bit one, so the product is about twice as fast. The
//! bound is the same, checked against their product by [`small_prime_count`], and the residues are
//! recombined by [`garner_small`]. Elsewhere, and past `2^22` points, the 64-bit primes run.

use std::fmt::{Display, Formatter};

use crate::{
    fft::{
        multiply::ProductOptions,
        parallel::transform_in_place_with,
        powers_of,
        wrap::{top_coefficients, unwrap_cyclic, wrap_allowance, wrapped_size},
    },
    fields::{PrimeFieldElement32, PrimeFieldElement64},
    util::team,
    FiniteField, One, Polynomial, UnivariatePolynomial, Zero,
};

/// The auxiliary primes, in the order the planner takes them. Each is `2^64 - 2^e + 1`.
///
/// Goldilocks first because its own reduction is cheaper than Montgomery's (#781), and every
/// product uses the first prime.
pub const AUXILIARY_PRIMES: [u64; 3] = [Q1, Q2, Q3];

/// `2^64 - 2^32 + 1`, Goldilocks. Two-adicity 32.
const Q1: u64 = 18_446_744_069_414_584_321;
/// `2^64 - 2^34 + 1`. Two-adicity 34.
const Q2: u64 = 18_446_744_056_529_682_433;
/// `2^64 - 2^40 + 1`. Two-adicity 40.
const Q3: u64 = 18_446_742_974_197_923_841;

type F1 = PrimeFieldElement64<Q1>;
type F2 = PrimeFieldElement64<Q2>;
type F3 = PrimeFieldElement64<Q3>;

/// `log2` of the largest transform every auxiliary prime hosts: the smallest two-adicity, Q1's.
pub const MAX_LOG_POINTS: u32 = 32;

/// The small auxiliary primes (#2570), in the order the planner takes them: the five largest
/// primes `k 2^s + 1` below `2^31` with `s >= 22`, so that the packed 31-bit transform serves each.
/// Five multiply to more than `2^154`, which covers a 64-bit modulus up to `2^26` terms.
const SMALL_PRIMES: [u32; 5] = [S1, S2, S3, S4, S5];

/// `127 2^24 + 1`, KoalaBear.
const S1: u32 = 2_130_706_433;
/// `63 2^25 + 1`.
const S2: u32 = 2_113_929_217;
/// `249 2^23 + 1`.
const S3: u32 = 2_088_763_393;
/// `483 2^22 + 1`.
const S4: u32 = 2_025_848_833;
/// `15 2^27 + 1`, BabyBear.
const S5: u32 = 2_013_265_921;

/// `log2` of the largest transform every small prime hosts: the smallest two-adicity, S4's.
const SMALL_MAX_LOG_POINTS: u32 = 22;

/// Why the multi-modular product refused. Every variant is a fact about the field or the lengths.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MultimodularError {
    /// The field reports no [`FiniteField::word_residue`]: it is not a prime field of
    /// characteristic below `2^64`.
    NotAWordPrimeField,

    /// The product has more coefficients than the auxiliary primes' transforms can hold.
    TooLong { points: usize, max_points: u64 },

    /// No prefix of [`AUXILIARY_PRIMES`] multiplies to more than `terms (p - 1)^2`.
    CoefficientBoundExceeded { terms: usize },
}

impl Display for MultimodularError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotAWordPrimeField => {
                write!(f, "the field is not a prime field of characteristic below 2^64")
            }
            Self::TooLong { points, max_points } => write!(
                f,
                "a product of {points} coefficients exceeds the {max_points} the auxiliary primes \
                 can transform"
            ),
            Self::CoefficientBoundExceeded { terms } => write!(
                f,
                "a coefficient summing {terms} terms can exceed the product of every auxiliary prime"
            ),
        }
    }
}

impl std::error::Error for MultimodularError {}

/// The product of `a` and `b` through [`AUXILIARY_PRIMES`] and the Chinese remainder theorem.
///
/// Equal to `a * b` whenever it returns `Ok`. Bounded on [`FiniteField`] alone, so a caller without
/// [`KnownOrder`](crate::KnownOrder) can reach it; the modulus is read off
/// [`FiniteField::word_residue`].
///
/// # Errors
/// [`MultimodularError`] for a field that is not a word-size prime field, a product too long for
/// the transforms, or a coefficient bound no prefix of the primes exceeds.
pub fn try_multiply_multimodular<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> Result<UnivariatePolynomial<F>, MultimodularError> {
    try_multiply_multimodular_with(a, b, ProductOptions::default())
}

/// [`try_multiply_multimodular`] on up to [`ProductOptions::workers`] threads.
///
/// The residue products modulo the auxiliary primes are independent, so a team of up to one
/// member per prime runs them at once, and the workers left over are shared out to each residue
/// product's own transforms, which take a team as [`evaluate_parallel`](crate::evaluate_parallel)
/// does. The recombination stays on the calling thread. The result is identical, and one worker is
/// [`try_multiply_multimodular`]'s route.
///
/// # Errors
/// As [`try_multiply_multimodular`].
pub fn try_multiply_multimodular_with<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    options: ProductOptions,
) -> Result<UnivariatePolynomial<F>, MultimodularError> {
    let p_minus_one = (-F::one())
        .word_residue()
        .ok_or(MultimodularError::NotAWordPrimeField)?;
    if a.is_zero() || b.is_zero() {
        return Ok(UnivariatePolynomial::zero());
    }
    let (a, b) = (a.coefficients(), b.coefficients());
    let log_size = transform_log_size(a.len() + b.len() - 1)?;
    let terms = a.len().min(b.len());
    let primes = Primes::choose(p_minus_one, terms, log_size)
        .ok_or(MultimodularError::CoefficientBoundExceeded { terms })?;
    Ok(UnivariatePolynomial::from_coefficients(
        multiply_with_primes(a, b, primes, options.workers())?,
    ))
}

/// Which auxiliary primes a product runs over, and how many of them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Primes {
    /// The first `n` of [`AUXILIARY_PRIMES`].
    Word(usize),
    /// The first `n` of [`SMALL_PRIMES`] (#2570).
    Small(usize),
}

/// Whether the multi-modular product runs over the 31-bit [`SMALL_PRIMES`] where they host its
/// size: where their transform has a packed kernel ([`FiniteField::packed_butterflies`]), as
/// [`Primes::choose`] decides. [`multimodular_multiplication_crossover`] follows it (#2578).
///
/// [`multimodular_multiplication_crossover`]: crate::multimodular_multiplication_crossover
pub(crate) fn small_primes_are_packed() -> bool {
    PrimeFieldElement32::<S1>::packed_butterflies()
}

impl Primes {
    /// The primes for a product of `2^log_size` points whose coefficients sum at most `terms`
    /// products of residues up to `p - 1`, or `None` when no prefix of either set covers them.
    ///
    /// The small primes where their transform has a packed kernel
    /// ([`FiniteField::packed_butterflies`]) and they host the size, unless they would take three
    /// times as many primes as the word primes: a packed 31-bit transform costs a third to a
    /// half of a 64-bit one per point (#2570, development figures on an Apple M4 Pro). The word
    /// primes otherwise.
    fn choose(p_minus_one: u64, terms: usize, log_size: u32) -> Option<Self> {
        let word = auxiliary_prime_count(p_minus_one, terms);
        if small_primes_are_packed() && log_size <= SMALL_MAX_LOG_POINTS {
            if let Some(small) = small_prime_count(p_minus_one, terms) {
                if word.is_none_or(|word| small < 3 * word) {
                    return Some(Self::Small(small));
                }
            }
        }
        word.map(Self::Word)
    }
}

/// The fewest [`AUXILIARY_PRIMES`] whose product exceeds `terms (p - 1)^2`, or `None`.
///
/// Exact: both sides are formed in four 64-bit limbs, which hold `terms (p - 1)^2 < 2^192` and the
/// product of all three primes.
pub(crate) fn auxiliary_prime_count(p_minus_one: u64, terms: usize) -> Option<usize> {
    prefix_covering(p_minus_one, terms, AUXILIARY_PRIMES)
}

/// The fewest [`SMALL_PRIMES`] whose product exceeds `terms (p - 1)^2`, or `None`, exactly as
/// [`auxiliary_prime_count`]: the five multiply to less than `2^155`.
fn small_prime_count(p_minus_one: u64, terms: usize) -> Option<usize> {
    prefix_covering(p_minus_one, terms, SMALL_PRIMES.map(u64::from))
}

/// The length of the shortest prefix of `primes` whose product exceeds `terms (p - 1)^2`.
fn prefix_covering<const N: usize>(
    p_minus_one: u64,
    terms: usize,
    primes: [u64; N],
) -> Option<usize> {
    let square = mul_limbs(mul_limbs([1, 0, 0, 0], p_minus_one), p_minus_one);
    let bound = mul_limbs(square, terms as u64);
    let mut modulus = [1, 0, 0, 0];
    for (count, &q) in primes.iter().enumerate() {
        modulus = mul_limbs(modulus, q);
        if less_than(bound, modulus) {
            return Some(count + 1);
        }
    }
    None
}

/// `x * y` over little-endian limbs. Every call site stays below `2^256`, so no carry is lost.
fn mul_limbs(x: [u64; 4], y: u64) -> [u64; 4] {
    let mut out = [0; 4];
    let mut carry = 0u128;
    for (o, &limb) in out.iter_mut().zip(&x) {
        let wide = u128::from(limb) * u128::from(y) + carry;
        *o = wide as u64;
        carry = wide >> 64;
    }
    debug_assert_eq!(carry, 0, "a limb product overflowed 256 bits");
    out
}

/// `x < y` over little-endian limbs.
fn less_than(x: [u64; 4], y: [u64; 4]) -> bool {
    x.iter().rev().lt(y.iter().rev())
}

/// The `log2` of the transform a product of `points` coefficients needs: the next power of two,
/// or the one below when the product wraps onto it and is corrected (#2547).
fn transform_log_size(points: usize) -> Result<u32, MultimodularError> {
    let largest = 1usize << MAX_LOG_POINTS;
    let too_long = MultimodularError::TooLong {
        points,
        max_points: (largest + wrap_allowance(largest)) as u64,
    };
    if points.checked_next_power_of_two().is_none() {
        return Err(too_long);
    }
    let log_size = wrapped_size(points).trailing_zeros();
    if log_size > MAX_LOG_POINTS {
        return Err(too_long);
    }
    Ok(log_size)
}

/// The product over exactly `primes`, with no bound check.
///
/// Separate from [`try_multiply_multimodular`] so the tests can show the bound is necessary, by
/// running with one prime fewer than the planner chose, and run either set of primes on any
/// target. Both operands are nonempty.
fn multiply_with_primes<F: FiniteField>(
    a: &[F],
    b: &[F],
    primes: Primes,
    workers: usize,
) -> Result<Vec<F>, MultimodularError> {
    let lift = |c: &[F]| -> Result<Vec<u64>, MultimodularError> {
        c.iter()
            .map(|x| {
                x.word_residue()
                    .ok_or(MultimodularError::NotAWordPrimeField)
            })
            .collect()
    };
    let (a, b) = (lift(a)?, lift(b)?);
    let log_size = transform_log_size(a.len() + b.len() - 1)?;
    Ok(recombined(&a, &b, log_size, primes, workers, false))
}

/// The product of the integer sequences `a` and `b` over `primes`, recombined into `F`: as
/// [`cyclic_product`] gives it, modulo `x^(2^log_size) - 1` with `cyclic`.
fn recombined<F: FiniteField>(
    a: &[u64],
    b: &[u64],
    log_size: u32,
    primes: Primes,
    workers: usize,
    cyclic: bool,
) -> Vec<F> {
    match primes {
        Primes::Word(count) => {
            let (r1, r2, r3) = residues(a, b, log_size, count, workers, cyclic);
            garner(&r1, r2.as_deref(), r3.as_deref())
        }
        Primes::Small(count) => {
            garner_small(&small_residues(a, b, log_size, count, workers, cyclic))
        }
    }
}

/// `a * b mod (x^(2^log_size) - 1)` through the auxiliary primes, as `2^log_size` coefficients, on
/// up to `workers` threads, or `None` for a field without a word residue or a transform too long
/// for them (#2567).
///
/// No top coefficients are computed or taken back off: the wrap is the point. The operands are
/// folded modulo `x^(2^log_size) - 1` in `F` first, so each cyclic coefficient is a sum of at most
/// `2^log_size` products and the bound is the one [`auxiliary_prime_count`] checks for that many
/// terms.
pub(crate) fn cyclic_multimodular<F: FiniteField>(
    a: &[F],
    b: &[F],
    log_size: u32,
    workers: usize,
) -> Option<Vec<F>> {
    let p_minus_one = (-F::one()).word_residue()?;
    if log_size > MAX_LOG_POINTS {
        return None;
    }
    let size = 1usize << log_size;
    let primes = Primes::choose(p_minus_one, size, log_size)?;
    let lift = |c: &[F]| -> Option<Vec<u64>> {
        let mut folded = vec![F::zero(); size.min(c.len())];
        for (i, x) in c.iter().enumerate() {
            folded[i % size] += *x;
        }
        folded.iter().map(FiniteField::word_residue).collect()
    };
    let (a, b) = (lift(a)?, lift(b)?);
    if a.is_empty() || b.is_empty() {
        return Some(vec![F::zero(); size]);
    }
    Some(recombined(&a, &b, log_size, primes, workers, true))
}

/// The residues modulo the first one, two or three auxiliary primes recombined into `F`.
///
/// Garner's mixed radix: the integer is `v1 + v2 Q1 + v3 Q1 Q2` with `v_i` in `[0, Q_i)`, and each
/// `v_i` is fixed by the residue modulo `Q_i` and the digits before it. Reduced into F term by
/// term, which is where `Q1 mod p` and `Q1 Q2 mod p` come from; `new` reduces mod p.
fn garner<F: FiniteField>(r1: &[F1], r2: Option<&[F2]>, r3: Option<&[F3]>) -> Vec<F> {
    let q1 = F::new(Q1);
    let q12 = q1 * F::new(Q2);
    match (r2, r3) {
        (None, _) => r1.iter().map(|x| F::new(x.value())).collect(),
        (Some(r2), None) => {
            let inv_q1_mod_q2 = F2::new(Q1).inverse();
            r1.iter()
                .zip(r2)
                .map(|(x1, x2)| {
                    let v1 = x1.value();
                    let v2 = ((*x2 - F2::new(v1)) * inv_q1_mod_q2).value();
                    F::new(v1) + F::new(v2) * q1
                })
                .collect()
        }
        (Some(r2), Some(r3)) => {
            let inv_q1_mod_q2 = F2::new(Q1).inverse();
            let inv_q1_mod_q3 = F3::new(Q1).inverse();
            let inv_q2_mod_q3 = F3::new(Q2).inverse();
            r1.iter()
                .zip(r2)
                .zip(r3)
                .map(|((x1, x2), x3)| {
                    let v1 = x1.value();
                    let v2 = ((*x2 - F2::new(v1)) * inv_q1_mod_q2).value();
                    let t = (*x3 - F3::new(v1)) * inv_q1_mod_q3;
                    let v3 = ((t - F3::new(v2)) * inv_q2_mod_q3).value();
                    F::new(v1) + F::new(v2) * q1 + F::new(v3) * q12
                })
                .collect()
        }
    }
}

/// One residue product of [`residues`], whichever prime it is modulo.
enum Residue {
    Q1(Vec<F1>),
    Q2(Vec<F2>),
    Q3(Vec<F3>),
}

/// The products of `a` and `b` modulo the first `count` auxiliary primes, on up to `workers`
/// threads: one member per prime while the workers last, and the rest of the workers shared out to
/// each product's transforms. One worker computes them in turn on the calling thread. `cyclic`
/// keeps each product modulo `x^(2^log_size) - 1`, as [`cyclic_product`] does.
#[allow(clippy::type_complexity)]
fn residues(
    a: &[u64],
    b: &[u64],
    log_size: u32,
    count: usize,
    workers: usize,
    cyclic: bool,
) -> (Vec<F1>, Option<Vec<F2>>, Option<Vec<F3>>) {
    assert!((1..=AUXILIARY_PRIMES.len()).contains(&count));
    let members = workers.clamp(1, count);
    // Member `i` of `members` takes the workers `i, i + members, ...`; a member that runs more
    // than one prime runs them in turn, each on its share.
    let share = |prime: usize| {
        (workers / members + usize::from(prime % members < workers % members)).max(1)
    };
    let product = |prime: usize| match prime {
        0 => Residue::Q1(cyclic_product::<F1>(a, b, log_size, share(0), cyclic)),
        1 => Residue::Q2(cyclic_product::<F2>(a, b, log_size, share(1), cyclic)),
        _ => Residue::Q3(cyclic_product::<F3>(a, b, log_size, share(2), cyclic)),
    };
    let products = if members == 1 {
        (0..count).map(product).collect()
    } else {
        team::map(members, count, product)
    };
    let (mut r1, mut r2, mut r3) = (None, None, None);
    for residue in products {
        match residue {
            Residue::Q1(r) => r1 = Some(r),
            Residue::Q2(r) => r2 = Some(r),
            Residue::Q3(r) => r3 = Some(r),
        }
    }
    (r1.expect("every product uses the first prime"), r2, r3)
}

/// The product of the integer sequences `a` and `b` modulo the auxiliary prime of `Q`, through a
/// transform of `2^log_size` points, as `len a + len b - 1` coefficients.
///
/// Where the product is longer than the transform, the cyclic product wraps its top few
/// coefficients onto its bottom ones, and they are computed directly and taken back off (#2547).
/// With `cyclic` they are left wrapped and all `2^log_size` values come back (#2567).
fn cyclic_product<Q: FiniteField>(
    a: &[u64],
    b: &[u64],
    log_size: u32,
    workers: usize,
    cyclic: bool,
) -> Vec<Q> {
    let size = 1usize << log_size;
    let points = a.len() + b.len() - 1;
    let root = Q::transform_root_of_unity(log_size)
        .expect("every auxiliary prime hosts a transform of 2^MAX_LOG_POINTS points");
    let domain = powers_of(&root, size);
    let forward = |c: &[u64]| {
        let mut values = vec![Q::zero(); size];
        for (v, &x) in values.iter_mut().zip(c) {
            *v = Q::new(x);
        }
        // An operand longer than the transform folds modulo `x^size - 1`.
        for (i, &x) in c.iter().enumerate().skip(size) {
            values[i % size] += Q::new(x);
        }
        transform_in_place_with(&mut values, &domain, workers);
        values
    };
    let mut values = forward(a);
    {
        let other = forward(b);
        for (v, w) in values.iter_mut().zip(&other) {
            *v *= *w;
        }
    }
    // The inverse transform over `w^{-i} = w^{size - i}` is the forward one with its outputs read
    // at `(size - k) mod size`, so no second table is built (#1465).
    transform_in_place_with(&mut values, &domain, workers);
    drop(domain);
    values[1..].reverse();
    if !cyclic {
        values.truncate(points);
    }
    // Odd modulus, so the power of two is invertible.
    let scale = Q::new(size as u64).inverse();
    for v in values.iter_mut() {
        *v *= scale;
    }
    if cyclic {
        return values;
    }
    let top = top_coefficients(a, b, size, Q::new);
    unwrap_cyclic(&mut values, size, &top);
    values
}

/// The products of `a` and `b` modulo the first `count` [`SMALL_PRIMES`], as canonical residues, on
/// up to `workers` threads shared out as [`residues`] shares them.
fn small_residues(
    a: &[u64],
    b: &[u64],
    log_size: u32,
    count: usize,
    workers: usize,
    cyclic: bool,
) -> Vec<Vec<u32>> {
    assert!((1..=SMALL_PRIMES.len()).contains(&count));
    let members = workers.clamp(1, count);
    let share = |prime: usize| {
        (workers / members + usize::from(prime % members < workers % members)).max(1)
    };
    let product = |prime: usize| match prime {
        0 => small_cyclic_product::<S1>(a, b, log_size, share(0), cyclic),
        1 => small_cyclic_product::<S2>(a, b, log_size, share(1), cyclic),
        2 => small_cyclic_product::<S3>(a, b, log_size, share(2), cyclic),
        3 => small_cyclic_product::<S4>(a, b, log_size, share(3), cyclic),
        _ => small_cyclic_product::<S5>(a, b, log_size, share(4), cyclic),
    };
    if members == 1 {
        (0..count).map(product).collect()
    } else {
        team::map(members, count, product)
    }
}

/// [`cyclic_product`] modulo the small prime `Q`, as canonical residues.
///
/// The words go in and come out as the field's stored words ([`PrimeFieldElement32::raw`]), which
/// saves converting every coefficient twice. Write `e(x)` for the element whose word is `x`: it is
/// `x / R`, with `R = 2^32` in Montgomery form and 1 otherwise. So `b` enters as `e(b mod Q)`, `a`
/// as `e(a mod Q) R / 2^log_size`, which folds in the inverse transform's scaling, and the cyclic
/// product comes out as `c / R = e(c mod Q)`.
fn small_cyclic_product<const Q: u32>(
    a: &[u64],
    b: &[u64],
    log_size: u32,
    workers: usize,
    cyclic: bool,
) -> Vec<u32> {
    type E<const Q: u32> = PrimeFieldElement32<Q>;
    let size = 1usize << log_size;
    let points = a.len() + b.len() - 1;
    let root = E::<Q>::transform_root_of_unity(log_size)
        .expect("every small prime hosts a transform of 2^SMALL_MAX_LOG_POINTS points");
    let domain = powers_of(&root, size);
    let word = |x: u64| E::<Q>::from_raw((x % u64::from(Q)) as u32);
    let forward = |c: &[u64], scale: E<Q>| {
        let mut values = Vec::with_capacity(size);
        values.extend(c.iter().take(size).map(|&x| word(x) * scale));
        values.resize(size, E::<Q>::zero());
        // An operand longer than the transform folds modulo `x^size - 1`.
        for (i, &x) in c.iter().enumerate().skip(size) {
            values[i % size] += word(x) * scale;
        }
        transform_in_place_with(&mut values, &domain, workers);
        values
    };
    let scale = (E::<Q>::new(size as u64) * E::<Q>::from_raw(1)).inverse();
    let mut values = forward(a, scale);
    {
        let other = forward(b, E::<Q>::one());
        for (v, w) in values.iter_mut().zip(&other) {
            *v *= *w;
        }
    }
    // The forward transform read at `(size - k) mod size` is the inverse one (#1465).
    transform_in_place_with(&mut values, &domain, workers);
    drop(domain);
    let len = if cyclic { size } else { points.min(size) };
    let mut residues = Vec::with_capacity(len.max(points));
    residues.push(values[0].raw());
    residues.extend(values[1..].iter().rev().take(len - 1).map(|v| v.raw()));
    if !cyclic && points > size {
        let top = top_coefficients(a, b, size, E::<Q>::new);
        for (r, t) in residues.iter_mut().zip(&top) {
            *r = (E::<Q>::new(u64::from(*r)) - *t).value();
        }
        residues.extend(top.iter().map(E::<Q>::value));
    }
    residues
}

/// [`garner`] over the small primes: the residues modulo the first `residues.len()` of
/// [`SMALL_PRIMES`], canonical, recombined into `F`.
fn garner_small<F: FiniteField>(residues: &[Vec<u32>]) -> Vec<F> {
    let r: Vec<&[u32]> = residues.iter().map(Vec::as_slice).collect();
    match r.len() {
        1 => garner_small_n::<F, 1>(&r),
        2 => garner_small_n::<F, 2>(&r),
        3 => garner_small_n::<F, 3>(&r),
        4 => garner_small_n::<F, 4>(&r),
        _ => garner_small_n::<F, 5>(&r),
    }
}

/// [`garner_small`] for `COUNT` primes.
///
/// The integer is `sum v_j M_j` with `M_j = q_0 ... q_(j-1)` and digit `v_j` in `[0, q_j)`. Modulo
/// `q_k` that gives `v_k = r_k / M_k - sum_(j < k) v_j M_j / M_k`, one sum of `k + 1` products of
/// words below `2^31` and one remainder. The sum can pass `2^64` once at five primes, and the
/// carry is put back as `2^64 mod q_k`. The digits then meet `M_j mod p` in a `u128` below `2^98`,
/// reduced into `F` once.
fn garner_small_n<F: FiniteField, const COUNT: usize>(residues: &[&[u32]]) -> Vec<F> {
    let len = residues[0].len();
    let r: [&[u32]; COUNT] = std::array::from_fn(|k| &residues[k][..len]);
    // `inverse[k] = M_k^-1` and `weight[k][j] = -M_j M_k^-1`, modulo `q_k`.
    let mut inverse = [0u64; COUNT];
    let mut weight = [[0u64; COUNT]; COUNT];
    let mut wrap = [0u64; COUNT];
    for k in 1..COUNT {
        let q = u64::from(SMALL_PRIMES[k]);
        let prefixes: Vec<u64> = SMALL_PRIMES[..k]
            .iter()
            .scan(1, |m, &qj| {
                let mj = *m;
                *m = *m * u64::from(qj) % q;
                Some(mj)
            })
            .collect();
        let m_k = prefixes[k - 1] * u64::from(SMALL_PRIMES[k - 1]) % q;
        inverse[k] = power_mod(m_k, q - 2, q);
        for (w, mj) in weight[k].iter_mut().zip(&prefixes) {
            *w = (q - mj * inverse[k] % q) % q;
        }
        wrap[k] = ((1u128 << 64) % u128::from(q)) as u64;
    }
    // `M_j mod p`, canonical, and `2^64` in `F`.
    let mut in_field = [F::one(); COUNT];
    for j in 1..COUNT {
        in_field[j] = in_field[j - 1] * F::new(u64::from(SMALL_PRIMES[j - 1]));
    }
    let radix = in_field.map(|x| x.word_residue().expect("a word-size prime field"));
    let two_64 = F::new(1 << 32) * F::new(1 << 32);
    // Digit by digit over a block of coefficients rather than coefficient by coefficient: each
    // digit waits on the ones before it, and a block keeps many independent chains in flight.
    let mut out = Vec::with_capacity(len);
    let mut v = [[0u64; GARNER_BLOCK]; COUNT];
    for start in (0..len).step_by(GARNER_BLOCK) {
        let block = GARNER_BLOCK.min(len - start);
        for (d, &x) in v[0].iter_mut().zip(&r[0][start..start + block]) {
            *d = u64::from(x);
        }
        for k in 1..COUNT {
            let q = u64::from(SMALL_PRIMES[k]);
            let (done, rest) = v.split_at_mut(k);
            for (i, (d, &x)) in rest[0]
                .iter_mut()
                .zip(&r[k][start..start + block])
                .enumerate()
            {
                let (mut sum, mut carries) = (u64::from(x) * inverse[k], 0);
                for (vj, w) in done.iter().zip(&weight[k]) {
                    let (next, carry) = sum.overflowing_add(vj[i] * w);
                    sum = next;
                    carries += u64::from(carry);
                }
                // At most one carry, so both parts are below `q` and their sum below `2q`.
                let digit = sum % q + carries * wrap[k];
                *d = if digit >= q { digit - q } else { digit };
            }
        }
        out.extend((0..block).map(|i| {
            let t: u128 = v
                .iter()
                .zip(&radix)
                .map(|(v, &m)| u128::from(v[i]) * u128::from(m))
                .sum();
            F::new(t as u64) + F::new((t >> 64) as u64) * two_64
        }));
    }
    out
}

/// The coefficients [`garner_small_n`] takes a digit at a time.
const GARNER_BLOCK: usize = 256;

/// `base^exponent mod modulus`, for a modulus below `2^32`.
fn power_mod(base: u64, mut exponent: u64, modulus: u64) -> u64 {
    let (mut base, mut result) = (base % modulus, 1);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent >>= 1;
    }
    result
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, CryptoRng, RngCore, SeedableRng};

    use super::*;
    use crate::{
        fields::{
            Bn254Fr, Gf13Pow4, Gf256, Mersenne31, Zp1091, Zp18446744073709551263,
            Zp18446744073709551557, Zp2147483647, Zp7,
        },
        poly::multiply_dense,
        test_support::schoolbook_product,
        KnownOrder,
    };

    /// A 61-bit prime of two-adicity 1 placed so that two auxiliary primes cover a coefficient of
    /// up to 99 worst-case terms and not 100: `floor((Q1 Q2 - 1) / (p - 1)^2) = 99`.
    const BOUNDARY_PRIME: u64 = 1_844_674_406_297_213_347;
    type Boundary = PrimeFieldElement64<BOUNDARY_PRIME>;

    fn random_polynomial<F: FiniteField, R: RngCore + CryptoRng>(
        len: usize,
        rng: &mut R,
    ) -> UnivariatePolynomial<F> {
        let mut coefficients: Vec<F> = (0..len).map(|_| F::random(rng)).collect();
        while coefficients[len - 1].is_zero() {
            coefficients[len - 1] = F::random(rng);
        }
        UnivariatePolynomial::new(&coefficients)
    }

    /// Every coefficient `p - 1`, the input that maximizes every coefficient of the integer product.
    fn worst_case<F: FiniteField>(len: usize) -> UnivariatePolynomial<F> {
        UnivariatePolynomial::new(&vec![-F::one(); len])
    }

    /// The product of two all-`(p - 1)` polynomials in closed form: `(p - 1)^2 = 1 mod p`, so
    /// coefficient `t` is its number of terms.
    fn worst_case_product<F: FiniteField>(la: usize, lb: usize) -> UnivariatePolynomial<F> {
        let coefficients: Vec<F> = (0..la + lb - 1)
            .map(|t| {
                let low = t.saturating_sub(lb - 1);
                let high = t.min(la - 1);
                F::new((high - low + 1) as u64)
            })
            .collect();
        UnivariatePolynomial::new(&coefficients)
    }

    /// Lengths around the Karatsuba base cases, the power-of-two boundaries of the transform size,
    /// and the dispatcher's crossover, in equal and unequal pairs.
    const LENGTH_PAIRS: [(usize, usize); 16] = [
        (1, 1),
        (1, 2),
        (2, 1),
        (3, 5),
        (16, 17),
        (17, 16),
        (32, 33),
        (48, 49),
        (64, 65),
        (100, 1),
        (1, 300),
        (128, 129),
        (129, 128),
        (255, 258),
        (256, 257),
        (700, 333),
    ];

    /// The multi-modular product is the schoolbook and the Karatsuba product, coefficient for
    /// coefficient, over one field.
    fn agrees_with_schoolbook_and_karatsuba<F: KnownOrder>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        for &(la, lb) in &LENGTH_PAIRS {
            let a = random_polynomial::<F, _>(la, &mut rng);
            let b = random_polynomial::<F, _>(lb, &mut rng);
            let product = try_multiply_multimodular(&a, &b).expect("a word-size prime field");
            assert_eq!(product, schoolbook_product(&a, &b), "lengths {la}, {lb}");
            assert_eq!(product, multiply_dense(&a, &b), "lengths {la}, {lb}");
        }
    }

    #[test]
    fn test_the_product_agrees_with_schoolbook_and_karatsuba_on_low_two_adicity_primes() {
        assert_eq!(Zp18446744073709551557::two_adicity(), 2);
        assert_eq!(Zp18446744073709551263::two_adicity(), 1);
        assert_eq!(Mersenne31::two_adicity(), 1);
        assert_eq!(Boundary::two_adicity(), 1);
        agrees_with_schoolbook_and_karatsuba::<Zp18446744073709551557>(1);
        agrees_with_schoolbook_and_karatsuba::<Zp18446744073709551263>(2);
        agrees_with_schoolbook_and_karatsuba::<Boundary>(3);
        agrees_with_schoolbook_and_karatsuba::<Zp2147483647>(4);
        agrees_with_schoolbook_and_karatsuba::<Mersenne31>(5);
        agrees_with_schoolbook_and_karatsuba::<Zp1091>(6);
        agrees_with_schoolbook_and_karatsuba::<Zp7>(7);
    }

    /// All-`(p - 1)` operands, the largest integer coefficients there are, against both the
    /// closed form and Karatsuba.
    fn worst_case_agrees<F: KnownOrder>(pairs: &[(usize, usize)]) {
        for &(la, lb) in pairs {
            let a = worst_case::<F>(la);
            let b = worst_case::<F>(lb);
            let product = try_multiply_multimodular(&a, &b).expect("a word-size prime field");
            assert_eq!(
                product,
                worst_case_product::<F>(la, lb),
                "lengths {la}, {lb}"
            );
            assert_eq!(product, multiply_dense(&a, &b), "lengths {la}, {lb}");
        }
    }

    #[test]
    fn test_worst_case_coefficients_are_recovered_exactly() {
        let pairs = [
            (1, 1),
            (99, 99),
            (100, 100),
            (101, 7),
            (513, 1025),
            (2048, 2048),
        ];
        worst_case_agrees::<Zp18446744073709551557>(&pairs);
        worst_case_agrees::<Zp18446744073709551263>(&pairs);
        worst_case_agrees::<Boundary>(&pairs);
        worst_case_agrees::<Mersenne31>(&pairs);
        worst_case_agrees::<Zp7>(&pairs);
    }

    /// The largest product this suite runs: `2^17 - 1` coefficients from two operands of `2^16`,
    /// checked against the closed form because Karatsuba at this length is slow in a debug build.
    /// The supported maximum, `2^32` coefficients, is the planner's to enforce; see
    /// `test_the_transform_size_stops_at_the_auxiliary_two_adicity`.
    #[test]
    fn test_a_long_worst_case_product_is_exact() {
        let len = 1 << 16;
        let a = worst_case::<Zp18446744073709551557>(len);
        let product = try_multiply_multimodular(&a, &a).unwrap();
        assert_eq!(product, worst_case_product(len, len));
    }

    /// The number of primes grows with the field: one for a tiny prime, two for a 31-bit one,
    /// three for a 64-bit one.
    #[test]
    fn test_the_prime_count_follows_the_field_size() {
        assert_eq!(auxiliary_prime_count(6, 1 << 20), Some(1));
        assert_eq!(auxiliary_prime_count((1 << 31) - 2, 1 << 20), Some(2));
        assert_eq!(auxiliary_prime_count(u64::MAX - 59, 1), Some(3));
        assert_eq!(auxiliary_prime_count(u64::MAX - 59, 1 << 32), Some(3));
    }

    /// The bound is exact: the boundary prime takes two primes at 99 worst-case terms and three
    /// at 100.
    #[test]
    fn test_the_prime_count_switches_exactly_at_the_bound() {
        let p_minus_one = BOUNDARY_PRIME - 1;
        assert_eq!(auxiliary_prime_count(p_minus_one, 99), Some(2));
        assert_eq!(auxiliary_prime_count(p_minus_one, 100), Some(3));
        // The figure the doc comment states, in u128: Q1 Q2 < 2^128.
        let square = u128::from(p_minus_one) * u128::from(p_minus_one);
        assert_eq!((u128::from(Q1) * u128::from(Q2) - 1) / square, 99);
    }

    /// The bound is necessary, not merely sufficient: with one prime fewer than the planner chose,
    /// the worst case past the boundary comes out wrong, and the same count is right below it.
    #[test]
    fn test_one_prime_fewer_than_the_bound_requires_is_wrong() {
        let below = worst_case::<Boundary>(99);
        let product = multiply_with_primes(
            below.coefficients(),
            below.coefficients(),
            Primes::Word(2),
            1,
        );
        assert_eq!(
            UnivariatePolynomial::new(&product.unwrap()),
            worst_case_product::<Boundary>(99, 99)
        );

        let past = worst_case::<Boundary>(100);
        let product =
            multiply_with_primes(past.coefficients(), past.coefficients(), Primes::Word(2), 1);
        assert_ne!(
            UnivariatePolynomial::new(&product.unwrap()),
            worst_case_product::<Boundary>(100, 100)
        );
        // Through the public route the planner takes the third prime, and the product is right.
        assert_eq!(
            try_multiply_multimodular(&past, &past).unwrap(),
            worst_case_product::<Boundary>(100, 100)
        );
    }

    /// A bound no prefix of the primes exceeds is refused rather than computed wrong.
    #[test]
    fn test_an_unmeetable_bound_is_refused() {
        // (2^64 - 2)^2 (2^64 - 1) is about 2^192 - 5 * 2^128, above Q1 Q2 Q3 ~ 2^192 - 2^168.
        assert_eq!(auxiliary_prime_count(u64::MAX - 1, u64::MAX as usize), None);
    }

    /// The transform size stops at `2^32` points, Goldilocks' two-adicity, and a product a few
    /// coefficients past a power of two wraps onto it (#2547).
    #[test]
    fn test_the_transform_size_stops_at_the_auxiliary_two_adicity() {
        assert_eq!(transform_log_size(1), Ok(0));
        assert_eq!(transform_log_size(3), Ok(2));
        assert_eq!(transform_log_size(1 << 20), Ok(20));
        assert_eq!(transform_log_size((1 << 20) + 1), Ok(20));
        assert_eq!(transform_log_size((1 << 20) + 64), Ok(20));
        assert_eq!(transform_log_size((1 << 20) + 65), Ok(21));
        assert_eq!(transform_log_size(1 << 32), Ok(32));
        assert_eq!(transform_log_size((1 << 32) + 64), Ok(32));
        let max_points = (1 << 32) + 64;
        assert_eq!(
            transform_log_size((1 << 32) + 65),
            Err(MultimodularError::TooLong {
                points: (1 << 32) + 65,
                max_points,
            })
        );
        assert_eq!(
            transform_log_size(usize::MAX),
            Err(MultimodularError::TooLong {
                points: usize::MAX,
                max_points,
            })
        );
    }

    /// Products `r` coefficients past a power of two, for `r` in `1..=8` and either side, wrap
    /// onto it and are corrected exactly, worst-case coefficients included (#2547).
    #[test]
    fn test_a_product_just_past_a_power_of_two_wraps_and_corrects() {
        let mut rng = StdRng::seed_from_u64(2_547);
        for size in [256usize, 2048] {
            for points in size - 2..=size + 9 {
                for la in [points / 2, 1, points - 3] {
                    let lb = points + 1 - la;
                    let a = random_polynomial::<Zp18446744073709551557, _>(la, &mut rng);
                    let b = random_polynomial::<Zp18446744073709551557, _>(lb, &mut rng);
                    let product = try_multiply_multimodular(&a, &b).unwrap();
                    assert_eq!(product, schoolbook_product(&a, &b), "lengths {la}, {lb}");
                    let a = random_polynomial::<Mersenne31, _>(la, &mut rng);
                    let b = random_polynomial::<Mersenne31, _>(lb, &mut rng);
                    let product = try_multiply_multimodular(&a, &b).unwrap();
                    assert_eq!(product, schoolbook_product(&a, &b), "lengths {la}, {lb}");
                }
                let lb = points + 1 - points / 2;
                worst_case_agrees::<Zp18446744073709551557>(&[(points / 2, lb)]);
            }
        }
    }

    /// Each auxiliary prime hosts the largest transform the planner admits.
    #[test]
    fn test_every_auxiliary_prime_hosts_the_largest_transform() {
        assert_eq!(F1::two_adicity(), 32);
        assert_eq!(F2::two_adicity(), 34);
        assert_eq!(F3::two_adicity(), 40);
        assert!(F1::transform_root_of_unity(MAX_LOG_POINTS).is_some());
        assert!(F2::transform_root_of_unity(MAX_LOG_POINTS).is_some());
        assert!(F3::transform_root_of_unity(MAX_LOG_POINTS).is_some());
    }

    /// A field that is not a word-size prime field is refused: wide, binary, and extension.
    #[test]
    fn test_a_field_without_a_word_residue_is_refused() {
        fn refused<F: FiniteField>() {
            let a = UnivariatePolynomial::new(&[F::one(), F::one()]);
            assert_eq!(
                try_multiply_multimodular(&a, &a),
                Err(MultimodularError::NotAWordPrimeField)
            );
        }
        refused::<Bn254Fr>();
        refused::<Gf256>();
        refused::<Gf13Pow4>();
    }

    /// `word_residue` is the residue `new` maps back from, over both word widths.
    #[test]
    fn test_the_word_residue_round_trips_through_new() {
        fn round_trips<F: FiniteField>(values: &[u64]) {
            for &v in values {
                let x = F::new(v);
                let r = x.word_residue().expect("a word-size prime field");
                assert_eq!(F::new(r), x);
                assert_eq!(r, (-F::one()).word_residue().map(|m| v % (m + 1)).unwrap());
            }
        }
        round_trips::<Mersenne31>(&[0, 1, 2, (1 << 31) - 2, (1 << 31) - 1, u64::MAX]);
        round_trips::<Zp18446744073709551557>(&[0, 1, u64::MAX - 59, u64::MAX - 58, u64::MAX]);
        round_trips::<Zp7>(&[0, 6, 7, 13]);
    }

    #[test]
    fn test_a_zero_operand_gives_zero() {
        let a = worst_case::<Zp18446744073709551557>(5);
        let zero = UnivariatePolynomial::<Zp18446744073709551557>::zero();
        assert!(try_multiply_multimodular(&a, &zero).unwrap().is_zero());
        assert!(try_multiply_multimodular(&zero, &a).unwrap().is_zero());
    }

    /// Every prime count of either set, on any target, against schoolbook: the planner's route
    /// choice depends on the machine (#2570), so both are run here explicitly.
    fn both_sets_agree<F: KnownOrder>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let p_minus_one = (-F::one()).word_residue().unwrap();
        for &(la, lb) in &LENGTH_PAIRS {
            let a = random_polynomial::<F, _>(la, &mut rng);
            let b = random_polynomial::<F, _>(lb, &mut rng);
            let expected = schoolbook_product(&a, &b);
            let terms = la.min(lb);
            let word = auxiliary_prime_count(p_minus_one, terms).unwrap();
            let small = small_prime_count(p_minus_one, terms).unwrap();
            let primes = (word..=AUXILIARY_PRIMES.len())
                .map(Primes::Word)
                .chain((small..=SMALL_PRIMES.len()).map(Primes::Small));
            for primes in primes {
                for workers in [1, 3] {
                    let product =
                        multiply_with_primes(a.coefficients(), b.coefficients(), primes, workers);
                    assert_eq!(
                        UnivariatePolynomial::new(&product.unwrap()),
                        expected,
                        "lengths {la}, {lb}, {primes:?}, {workers} workers"
                    );
                }
            }
        }
    }

    #[test]
    fn test_every_prime_set_agrees_with_schoolbook() {
        both_sets_agree::<Zp18446744073709551557>(2_570);
        both_sets_agree::<Boundary>(2_571);
        both_sets_agree::<Mersenne31>(2_572);
        both_sets_agree::<Zp2147483647>(2_573);
        both_sets_agree::<Zp1091>(2_574);
        both_sets_agree::<Zp7>(2_575);
    }

    /// Worst-case coefficients over the small primes, past a power of two (the top coefficients
    /// unwrapped per prime) and at the five primes' largest bound this suite runs.
    #[test]
    fn test_the_small_primes_recover_worst_case_coefficients() {
        fn check<F: KnownOrder>(la: usize, lb: usize) {
            let p_minus_one = (-F::one()).word_residue().unwrap();
            let count = small_prime_count(p_minus_one, la.min(lb)).unwrap();
            let (a, b) = (worst_case::<F>(la), worst_case::<F>(lb));
            let product =
                multiply_with_primes(a.coefficients(), b.coefficients(), Primes::Small(count), 1);
            assert_eq!(
                UnivariatePolynomial::new(&product.unwrap()),
                worst_case_product::<F>(la, lb),
                "lengths {la}, {lb}"
            );
        }
        for (la, lb) in [(1, 1), (99, 99), (2048, 2049), (2049, 2049), (5000, 3)] {
            check::<Zp18446744073709551557>(la, lb);
            check::<Mersenne31>(la, lb);
            check::<Zp7>(la, lb);
        }
        check::<Zp18446744073709551557>(1 << 15, 1 << 15);
    }

    /// The small-prime count follows the bound exactly: five for a 64-bit modulus up to the
    /// largest size they host, three for Mersenne-31, and the switch from one count to the next
    /// sits where the product of the primes passes `terms (p - 1)^2`.
    #[test]
    fn test_the_small_prime_count_follows_the_bound() {
        assert_eq!(small_prime_count(u64::MAX - 59, 1), Some(5));
        assert_eq!(
            small_prime_count(u64::MAX - 59, 1 << SMALL_MAX_LOG_POINTS),
            Some(5)
        );
        assert_eq!(small_prime_count((1 << 31) - 2, 1 << 17), Some(3));
        assert_eq!(small_prime_count(6, 1 << 20), Some(1));
        assert_eq!(small_prime_count(u64::MAX - 1, 1 << 30), None);
        for count in 1..SMALL_PRIMES.len() {
            let modulus: u128 = SMALL_PRIMES[..count]
                .iter()
                .map(|&q| u128::from(q))
                .product();
            // The largest `p - 1` whose square times one term the prefix still covers.
            let p_minus_one = (modulus - 1).isqrt() as u64;
            assert_eq!(small_prime_count(p_minus_one, 1), Some(count));
            assert_eq!(small_prime_count(p_minus_one + 1, 1), Some(count + 1));
        }
    }

    /// With one small prime fewer than the bound asks for, the worst case comes out wrong.
    #[test]
    fn test_one_small_prime_fewer_than_the_bound_requires_is_wrong() {
        let a = worst_case::<Zp18446744073709551557>(64);
        let product =
            multiply_with_primes(a.coefficients(), a.coefficients(), Primes::Small(4), 1).unwrap();
        assert_ne!(
            UnivariatePolynomial::new(&product),
            worst_case_product(64, 64)
        );
    }

    /// Each small prime is the stated `k 2^s + 1`, below `2^31` so the packed kernel takes it, and
    /// hosts a transform of `2^SMALL_MAX_LOG_POINTS` points, which `S4` bounds.
    #[test]
    fn test_every_small_prime_hosts_the_largest_small_transform() {
        fn hosts<const Q: u32>() -> u32 {
            assert!(Q < 1 << 31);
            assert!(
                PrimeFieldElement32::<Q>::transform_root_of_unity(SMALL_MAX_LOG_POINTS).is_some()
            );
            PrimeFieldElement32::<Q>::two_adicity()
        }
        assert_eq!(
            [
                hosts::<S1>(),
                hosts::<S2>(),
                hosts::<S3>(),
                hosts::<S4>(),
                hosts::<S5>()
            ],
            [24, 25, 23, 22, 27]
        );
        assert_eq!(
            SMALL_PRIMES.map(|q| (q - 1) >> (q - 1).trailing_zeros()),
            [127, 63, 249, 483, 15]
        );
    }

    /// The planner takes the small primes exactly where their packed kernel runs and they host
    /// the size, and the word primes elsewhere, read through the hook rather than the target.
    #[test]
    fn test_the_planner_takes_the_small_primes_where_they_are_packed() {
        let packed = PrimeFieldElement32::<S1>::packed_butterflies();
        let p64 = u64::MAX - 59;
        let expected = if packed {
            Primes::Small(5)
        } else {
            Primes::Word(3)
        };
        assert_eq!(Primes::choose(p64, 1 << 16, 17), Some(expected));
        assert_eq!(
            Primes::choose(p64, 1 << 16, SMALL_MAX_LOG_POINTS + 1),
            Some(Primes::Word(3))
        );
        let m31 = (1 << 31) - 2;
        let expected = if packed {
            Primes::Small(3)
        } else {
            Primes::Word(2)
        };
        assert_eq!(Primes::choose(m31, 1 << 16, 17), Some(expected));
        // A bound of 2^63 takes one word prime or three small ones: the word prime.
        assert_eq!(small_prime_count(1 << 30, 8), Some(3));
        assert_eq!(Primes::choose(1 << 30, 8, 10), Some(Primes::Word(1)));
    }

    /// The cyclic product through either set is the linear product folded modulo `x^size - 1`.
    #[test]
    fn test_the_cyclic_product_agrees_on_either_set() {
        let mut rng = StdRng::seed_from_u64(2_576);
        type F = Zp18446744073709551557;
        let log_size = 9;
        let size = 1 << log_size;
        for (la, lb) in [(size, size), (size + 7, 3), (100, 200)] {
            let a: Vec<F> = (0..la).map(|_| F::random(&mut rng)).collect();
            let b: Vec<F> = (0..lb).map(|_| F::random(&mut rng)).collect();
            let linear = schoolbook_product(
                &UnivariatePolynomial::new(&a),
                &UnivariatePolynomial::new(&b),
            );
            let mut folded = vec![F::zero(); size];
            for (i, c) in linear.coefficients().iter().enumerate() {
                folded[i % size] += *c;
            }
            assert_eq!(cyclic_multimodular(&a, &b, log_size, 1).unwrap(), folded);
            let words = |c: &[F]| -> Vec<u64> {
                let mut f = vec![F::zero(); size.min(c.len())];
                for (i, x) in c.iter().enumerate() {
                    f[i % size] += *x;
                }
                f.iter().map(|x| x.word_residue().unwrap()).collect()
            };
            let (wa, wb) = (words(&a), words(&b));
            for primes in [Primes::Word(3), Primes::Small(5)] {
                let product: Vec<F> = recombined(&wa, &wb, log_size, primes, 2, true);
                assert_eq!(product, folded, "lengths {la}, {lb}, {primes:?}");
            }
        }
    }

    /// The residue products on 1, 2, 4 and 8 workers give the serial product (#2550), over three
    /// auxiliary primes (`2^64 - 59`) and two (Mersenne-31), at a length where each transform's
    /// own team grows too.
    #[test]
    fn test_workers_agree_with_serial() {
        fn check<F: KnownOrder>(len: usize, seed: u64) {
            let mut rng = rand::prelude::StdRng::seed_from_u64(seed);
            let a = UnivariatePolynomial::new(
                &(0..len).map(|_| F::random(&mut rng)).collect::<Vec<_>>(),
            );
            let b = UnivariatePolynomial::new(
                &(0..len).map(|_| F::random(&mut rng)).collect::<Vec<_>>(),
            );
            let serial = try_multiply_multimodular(&a, &b).unwrap();
            for workers in [1, 2, 4, 8] {
                let options = crate::fft::ProductOptions::default().with_workers(workers);
                assert!(
                    try_multiply_multimodular_with(&a, &b, options).unwrap() == serial,
                    "length {len}, {workers} workers"
                );
            }
        }
        check::<Zp18446744073709551557>(1 << 14, 2_556);
        check::<Mersenne31>((1 << 14) + 3, 2_557);
    }
}
