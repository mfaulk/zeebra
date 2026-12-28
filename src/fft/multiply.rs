//! Polynomial multiplication through the transform, and the dispatcher that chooses it.
//!
//! Evaluate both operands on a domain large enough to hold the product, multiply pointwise, and
//! interpolate: `O(n log n)` against the schoolbook `O(d^2)` of `Mul`.
//!
//! [`multiply`] dispatches over **three** routes by measured threshold — schoolbook, Karatsuba,
//! then a transform: the field's own where its two-adicity hosts the domain, and otherwise the
//! multi-modular product of [`try_multiply_multimodular`](crate::try_multiply_multimodular) (#1226), on its own crossover. The first two are [`multiply_dense`]'s own choice on its base case; this
//! module chooses between that and the transform on [`fft_multiplication_crossover`]. #185 is where
//! the three were joined, and its finding is that the threshold has to be measured against
//! Karatsuba rather than inherited from the schoolbook-versus-transform figure.
//!
//! **`Mul` reaches the transforms too, since #1225**, without `KnownOrder` or randomness:
//! `poly::univariate::product` takes the in-field root from the deterministic
//! `FiniteField::transform_root_of_unity` and calls [`multiply_over_domain`], or calls
//! [`try_multiply_multimodular`](crate::try_multiply_multimodular), which reads its modulus off `FiniteField::word_residue`. Its
//! choice is a padding-aware cost comparison anchored at the same two crossovers, so it can keep
//! Karatsuba on a product this dispatcher would transform. [`multiply`] remains the entry for a
//! caller with `KnownOrder` and an rng.
//!
//! One consequence for the tests below: they compare against
//! `test_support::schoolbook_product` rather than against `a * b`, because the operator is now one
//! of the routes under test.

use rand::{CryptoRng, RngCore};

use crate::{
    fft::{
        domain::FFTDomain,
        multimodular::try_multiply_multimodular_with,
        parallel::{team as transform_team, transform_in_place_with},
        prime_factor::transform_any,
        wrap::{top_coefficients, unwrap_cyclic, wrap_allowance, wrapped_size},
    },
    fields::{ConcurrentJob, RootOfUnityError},
    interpolate, interpolate_parallel,
    poly::multiply_dense,
    util::team,
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// The product degree at and above which the transform beats `multiply_dense`, measured per
/// element width.
///
/// **The comparand is Karatsuba, not schoolbook** (#185). That is the whole content of these
/// numbers and the reason they are not the ones #124 and #161 measured: the dispatcher's question
/// is which of the two routes it actually has is faster, and below this threshold that route is
/// `multiply_dense`, which is Karatsuba above its own base case. Since Karatsuba is 10.7x–22.9x
/// schoolbook at degree `2^14` (#165), a threshold calibrated against schoolbook is calibrated
/// against a route the dispatcher never takes.
///
/// `examples/multiplication_dispatch.rs` is the instrument — three arms in one process, interleaved
/// and `taskset`-pinned, agreement checked outside the timing. Measured crossings, as the bracket
/// between the two adjacent doublings that straddle them:
///
/// | field | element | Karatsuba-vs-transform crossing | threshold |
/// |---|---|---|---|
/// | KoalaBear | 4 bytes | (2046, 4094] | **4096** |
/// | Zp65537 | 8 bytes | (126, 254] | 256 |
/// | Goldilocks | 8 bytes | (254, 510] | **512** |
/// | BN254 `Fr` | 32 bytes | (254, 510] | **512** |
///
/// Rounded **up** to the next power of two, and for the 8-byte tier up to the later of the two
/// fields measured, so the dispatcher errs toward the route that is cheaper at small sizes and
/// never pays the transform's fixed cost on a product too small to amortize it. The cost of erring
/// that way is bounded and small — on Zp65537 between 256 and 512 the transform is at most 1.60x
/// ahead — where erring the other way pays the transform's setup on every product in the band.
///
/// How these differ from the figures they replace, and why the direction is not uniform:
///
/// | element | #124 | #161's schoolbook-vs-transform | **this** |
/// |---|---:|---:|---:|
/// | 4 bytes | 16384 | not measurable from `univariate_scaling` | **4096** |
/// | 8 bytes | 2048 | 512 | **512** |
/// | 32 bytes | 512 | 256 | **512** |
///
/// The 4-byte row falls 4x because 16384 was never measured against anything — at product degree
/// 32766 the transform is 2.98x ahead of Karatsuba there, so the old threshold gave that up. The
/// 32-byte row does **not** fall to 256: Karatsuba is still 1.18x ahead at product degree 254 over
/// BN254, so taking #161's schoolbook crossing would have moved the threshold the wrong way. Both
/// corrections come from measuring the route the dispatcher has rather than the one it had.
///
/// # The 4-byte row is contingent, and the other two are not
///
/// Only the 4-byte tier's schoolbook loop autovectorizes — a 64-bit Montgomery reduction is
/// 128-bit arithmetic LLVM does not vectorize and a 32-bit one is 64-bit arithmetic it does, which
/// is `docs/MILESTONE-SIMD-PARALLELISM.md` §8.3's finding. So only the 4-byte tier's threshold
/// depends on whether that vectorization happened, and **under whole-program optimization (`lto =
/// "fat"`, `codegen-units = 1`, today's `release-fat`) it is not stable against things that are
/// not the source.** The same source
/// at the same commit, built two ways:
///
/// | build | `vpmuludq` in the artifact | schoolbook at operand 1024 | Karatsuba | crossing |
/// |---|---:|---:|---:|---|
/// | `cargo build --release --examples` | 91 | 295.4 µs | 81.5 µs | (2046, 4094] → 4096 |
/// | `cargo build --release --example multiplication_dispatch` | **0** | 527.2 µs | 141.0 µs | (510, 1022] → 1024 |
///
/// Both scalar routes lose 1.74x–1.77x together and the transform does not move at all (98.1 µs
/// against 100.6), which is what identifies the cause as the 4-byte inner loop rather than
/// anything in the dispatch. The 8- and 32-byte crossings are **identical in both artifacts**, as
/// the paragraph above predicts they must be.
///
/// **4096 is the vectorized figure, and it is shipped because that is the state the library is
/// normally in**: `univariate_scaling`, `karatsuba_crossover`, `field_width` and
/// `cryptanalysis_ladder` all carry `vpmuludq` at this commit. A consumer whose own binary loses
/// the vectorization will see the transform win from product degree 1024 rather than 4096, and
/// Karatsuba at most 2.00x behind it in between. `multiply_above` takes an explicit threshold for
/// exactly this kind of caller. Tracked as #244.
///
/// # Fields with packed butterflies
///
/// Where the transform runs packed butterflies ([`FiniteField::packed_butterflies`]: BabyBear and
/// KoalaBear on aarch64, #1208) the transform is 2-3x faster and Karatsuba is not, and the
/// crossing over KoalaBear is (126, 254], so the threshold is **256**. An unpinned development
/// figure from an M4 Pro (`docs/research/1208-packed-crossover.md`).
pub fn fft_multiplication_crossover<F: FiniteField>() -> u32 {
    match std::mem::size_of::<F>() {
        0..=4 if F::packed_butterflies() => 256,
        0..=4 => 4096,
        // The 8-byte and wider tiers coincide at this measurement. Kept as separate arms rather
        // than collapsed: they are separate because the cost of one field multiplication differs
        // by 11x across them, and a re-measurement is as likely to separate them again as not.
        5..=8 => 512,
        _ => 512,
    }
}

/// The product degree at and above which [`try_multiply_multimodular`](crate::try_multiply_multimodular) beats `multiply_dense`,
/// per element width, for a field whose two-adicity cannot host the product's domain.
///
/// `examples/multimodular_crossover.rs` is the instrument: Karatsuba against the multi-modular
/// product, interleaved, minimum of up to seven repetitions, agreement checked outside the timing.
/// **Unpinned development figures** from an M4 Pro laptop under concurrent builds (#1226), so the
/// bench host has to confirm them:
///
/// | field | element | primes | Karatsuba-vs-CRT crossing | threshold |
/// |---|---|---:|---|---|
/// | `2^64 - 59` | 8 bytes | 3 | (3070, 4094] | **4096** |
/// | `2^31 - 1` in a `u64` | 8 bytes | 2 | (3070, 4094] | **4096** |
/// | Mersenne-31 | 4 bytes | 2 | (24574, 32766] | **32768** |
///
/// The 4-byte crossing is where the CRT side stays ahead; it first edges ahead at (12286, 16382]
/// and loses again at 24574, because a length of `3 * 2^k` pays for a `2^(k+2)`-point transform.
/// Rounded up, as [`fft_multiplication_crossover`] rounds. No word prime is wider than 8 bytes, so
/// the wider arm is never reached through the multi-modular route.
///
/// # Where the product runs over the 31-bit primes
///
/// Where the 31-bit transform has a packed kernel (aarch64 with NEON), the product runs over five
/// 31-bit primes, three for Mersenne-31, and is about twice as fast (#2570). Re-measured there with
/// the same instrument in quarter-octave steps (#2578,
/// `docs/research/2578-multimodular-crossovers.md`, unpinned M4 Pro figures, medians of three
/// sweeps), Karatsuba over the multi-modular product at product degree `2^k - 2`, a transform the
/// product fills:
///
/// | field | element | primes | 2^9 | 2^10 | 2^11 | 2^12 | 2^13 | threshold |
/// |---|---|---:|---:|---:|---:|---:|---:|---|
/// | `2^64 - 59` | 8 bytes | 5 | 0.70x | 1.11x | 1.67x | 2.46x | 3.56x | **1024** |
/// | `2^31 - 1` in a `u64` | 8 bytes | 3 | 0.87x | 1.35x | 2.05x | 2.99x | 4.40x | **1024** |
/// | Mersenne-31 | 4 bytes | 3 | 0.36x | 0.56x | 0.84x | 1.24x | 1.80x | **4096** |
///
/// The threshold is the first power of two the product wins on, which is the shape
/// `poly::univariate::product`'s cost model is anchored to. A product a few coefficients past a
/// power of two pays for a transform of twice the size, and loses until it fills enough of it: over
/// Mersenne-31 the CRT side is 1.27x ahead at product degree 4096, which wraps onto 4096 points
/// (#2547), and 0.72x at 4352, which takes 8192. So [`multiply`] and Newton division's cyclic
/// products take these primes only where the product fills its transform past a share that falls
/// with the size (`small_primes_fill`). Elsewhere, x86-64 included, the 64-bit primes' figures
/// above stand until the bench host reads the 31-bit route.
pub fn multimodular_multiplication_crossover<F: FiniteField>() -> u32 {
    let small_primes = super::multimodular::small_primes_are_packed();
    match (std::mem::size_of::<F>(), small_primes) {
        (0..=4, true) => 4096,
        (_, true) => 1024,
        _ => word_primes_crossover::<F>(),
    }
}

/// The 64-bit primes' crossover (#1226): 32768 for 4-byte fields, 4096 for wider ones.
pub(crate) fn word_primes_crossover<F: FiniteField>() -> u32 {
    match std::mem::size_of::<F>() {
        0..=4 => 32768,
        _ => 4096,
    }
}

/// Whether a multi-modular transform of `size` points over the 31-bit primes, `points` of which a
/// product needs, beats Karatsuba (#2578): from [`multimodular_multiplication_crossover`] points,
/// where the product needs at least `0.83 size`, a share that falls by `0.82` per doubling of
/// `size`, as the transform grows as `N log N` and Karatsuba as `n^1.585`.
///
/// The break-even shares measured on an M4 Pro: 0.81-0.85 of 1024 points for `2^64 - 59` and of
/// 4096 for Mersenne-31, both for a linear product and for Newton division's cyclic ones, and
/// 0.61-0.66 of the next size, where the rule asks 0.68. Only meaningful where the 31-bit primes
/// run.
pub(crate) fn small_primes_fill<F: FiniteField>(points: usize, size: usize) -> bool {
    let first = multimodular_multiplication_crossover::<F>() as usize;
    if size < first {
        return false;
    }
    let doublings = (size / first).trailing_zeros() as i32;
    points as f64 >= 0.83 * 0.82f64.powi(doublings) * size as f64
}

/// How a transform product runs (#2550): today, the threads it may use.
///
/// Taken by [`multiply_with`], [`multiply_over_domain_with`],
/// [`try_multiply_multimodular_with`](crate::try_multiply_multimodular_with) and
/// [`div_with_remainder_with`](crate::div_with_remainder_with). The default is one worker, which is
/// the route of the entry points without `_with`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProductOptions {
    /// The most threads a product may run on, the calling thread among them. Zero and one both
    /// mean the calling thread alone. An upper bound: each transform takes a team that grows with
    /// its size, as [`evaluate_parallel`](crate::evaluate_parallel) does, and the multi-modular
    /// product shares the workers among its auxiliary primes.
    pub workers: usize,
}

impl Default for ProductOptions {
    fn default() -> Self {
        Self { workers: 1 }
    }
}

impl ProductOptions {
    /// These options with a different worker count. See [`Self::workers`].
    pub fn with_workers(self, workers: usize) -> Self {
        Self { workers }
    }

    /// The worker count, with zero read as one.
    pub fn workers(&self) -> usize {
        self.workers.max(1)
    }
}

/// The product of `a` and `b`, evaluated and interpolated over `domain`.
///
/// The domain is a parameter because one domain serves any number of products that fit in it, and
/// building it is the expensive part: a root of unity costs a rejection sample and an
/// exponentiation, against `n` multiplications for the powers.
///
/// Bounded on [`FiniteField`] alone, so the core that has no field cardinality can still use it
/// with a domain from elsewhere. The domain must be the powers of a root of unity starting at one
/// — what [`FFTDomain::try_from_generator`] builds — and not, say, the odd half that
/// [`FFTDomain::split`] returns, which is a point set the transform does not invert over.
///
/// A product a few coefficients longer than the domain is still exact (#2547): the cyclic product
/// wraps its top `r` coefficients onto its bottom `r`, and those are computed directly from the
/// operands' top coefficients and taken back off. `r` may be up to `min(64, sqrt(n))` for a domain
/// of `n >= 16` points, which is what lets two degree-`2^k` operands, `2^(k+1) + 1` coefficients, use a
/// `2^(k+1)`-point domain rather than pad to `2^(k+2)`.
///
/// # Panics
/// Panics if the domain holds fewer than `deg a + deg b + 1 - r` points, for that largest `r`,
/// where the product would wrap further than can be corrected. That is a choice the caller made,
/// unlike the field's two-adicity.
pub fn multiply_over_domain<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    domain: &FFTDomain<F>,
) -> UnivariatePolynomial<F> {
    multiply_over_domain_with(a, b, domain, ProductOptions::default())
}

/// [`multiply_over_domain`] with its transforms on up to [`ProductOptions::workers`] threads.
///
/// The result is identical. Over a power-of-two domain that is a power sequence, the two forward
/// transforms and the inverse each run as [`evaluate_parallel`](crate::evaluate_parallel) does,
/// on a team that grows with the domain, so a small product, and one worker, take exactly
/// [`multiply_over_domain`]'s route.
///
/// # Panics
/// As [`multiply_over_domain`].
pub fn multiply_over_domain_with<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    domain: &FFTDomain<F>,
    options: ProductOptions,
) -> UnivariatePolynomial<F> {
    if a.is_zero() || b.is_zero() {
        return UnivariatePolynomial::zero();
    }

    let points = product_degree(a, b) as usize + 1;
    let size = domain.size();
    assert!(
        size + wrap_allowance(size) >= points,
        "a product of degree {} needs a domain of at least {points} points, less the \
         min(64, sqrt n) a domain of n >= 16 points may wrap, not {size}",
        points - 1,
    );

    let workers = options.workers();
    let product = if workers == 1 {
        let a_values = evaluate_cyclic(a.coefficients(), domain);
        let b_values = evaluate_cyclic(b.coefficients(), domain);
        let products: Vec<F> = a_values
            .iter()
            .zip(b_values.iter())
            .map(|(x, y)| *x * *y)
            .collect();
        interpolate(&products, domain)
    } else {
        let forward = Forward {
            a: a.coefficients(),
            b: b.coefficients(),
            domain,
            workers,
        };
        let products = if forward.is_concurrent() {
            F::run_concurrent(forward).unwrap_or_else(Forward::serial)
        } else {
            forward.serial()
        };
        interpolate_parallel(&products, domain, workers)
    };
    if points <= size {
        return product;
    }
    let top = top_coefficients(a.coefficients(), b.coefficients(), size, |x| x);
    let mut coefficients = product.coefficients;
    unwrap_cyclic(&mut coefficients, size, &top);
    UnivariatePolynomial::from_coefficients(coefficients)
}

/// The values of a product on its domain: both operands' forward transforms and their pointwise
/// product.
///
/// On a team the two transforms run at once, each on half the workers, since two transforms on
/// half a team each are cheaper than two in turn on the whole of it, and the pointwise product is
/// shared out across as many workers as a transform of the domain would take. That route is taken
/// where a transform of the domain would itself take a team, so a small product stays on the
/// calling thread.
struct Forward<'a, F: FiniteField> {
    a: &'a [F],
    b: &'a [F],
    domain: &'a FFTDomain<F>,
    workers: usize,
}

impl<F: FiniteField> Forward<'_, F> {
    /// Whether the transforms take the concurrent route.
    fn is_concurrent(&self) -> bool {
        let n = self.domain.size();
        self.workers > 1
            && n.is_power_of_two()
            && self.domain.is_power_sequence()
            && transform_team::<F>(n, self.workers) > 1
    }

    /// The transforms in turn and the pointwise product on the calling thread, each transform on
    /// the whole team.
    fn serial(self) -> Vec<F> {
        let mut values = evaluate_cyclic_with(self.a, self.domain, self.workers);
        let other = evaluate_cyclic_with(self.b, self.domain, self.workers);
        multiply_pointwise(&mut values, &other);
        values
    }
}

impl<F: FiniteField> ConcurrentJob<F> for Forward<'_, F> {
    type Output = Vec<F>;

    fn run(self) -> Vec<F>
    where
        F: Send + Sync,
    {
        let (half, rest) = (self.workers / 2, self.workers - self.workers / 2);
        let (mut values, other) = std::thread::scope(|scope| {
            let b = team::spawn(scope, || evaluate_cyclic_with(self.b, self.domain, half));
            let a = evaluate_cyclic_with(self.a, self.domain, rest);
            (a, team::join(b))
        });
        // As many members as a transform of this size would take, so that each has enough
        // products to pay for its start.
        let members = transform_team::<F>(values.len(), self.workers);
        let chunk = values.len().div_ceil(members);
        std::thread::scope(|scope| {
            let mut pairs = values.chunks_mut(chunk).zip(other.chunks(chunk));
            let mine = pairs.next();
            let members: Vec<_> = pairs
                .map(|(xs, ys)| team::spawn(scope, move || multiply_pointwise(xs, ys)))
                .collect();
            if let Some((xs, ys)) = mine {
                multiply_pointwise(xs, ys);
            }
            team::join_all(members);
        });
        values
    }
}

/// `xs[i] *= ys[i]`.
fn multiply_pointwise<F: FiniteField>(xs: &mut [F], ys: &[F]) {
    for (x, y) in xs.iter_mut().zip(ys) {
        *x *= *y;
    }
}

/// [`evaluate`](crate::evaluate) of `c` reduced modulo `x^n - 1`, for a domain of `n` points: coefficients past
/// the domain fold onto the bottom as they are copied into the transform buffer, so an operand
/// that fits costs exactly what `evaluate` does.
fn evaluate_cyclic<F: FiniteField>(c: &[F], domain: &FFTDomain<F>) -> Vec<F> {
    let mut values = fold_cyclic(c, domain.size());
    transform_any(&mut values, domain.powers(), domain.bluestein_domain());
    values
}

/// [`evaluate_cyclic`] on up to `workers` threads over a power-of-two power sequence.
fn evaluate_cyclic_with<F: FiniteField>(c: &[F], domain: &FFTDomain<F>, workers: usize) -> Vec<F> {
    let n = domain.size();
    if !(n.is_power_of_two() && domain.is_power_sequence()) {
        return evaluate_cyclic(c, domain);
    }
    let mut values = fold_cyclic(c, n);
    transform_in_place_with(&mut values, domain.powers(), workers);
    values
}

/// `c` modulo `x^n - 1`, as `n` coefficients.
fn fold_cyclic<F: FiniteField>(c: &[F], n: usize) -> Vec<F> {
    let mut values = vec![F::zero(); n];
    let (head, tail) = c.split_at(c.len().min(n));
    values[..head.len()].copy_from_slice(head);
    for (i, x) in tail.iter().enumerate() {
        values[i % n] += *x;
    }
    values
}

/// The product of `a` and `b` through a domain built for the occasion.
///
/// Fails if the field's two-adicity is below `log2` of the points the product needs, where no
/// power-of-two domain of that size exists — a fact about the field, so a value rather than a
/// panic. [`multiply`] falls back to the multi-modular product on exactly that failure.
pub fn try_multiply_via_fft<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    rng: &mut R,
) -> Result<UnivariatePolynomial<F>, RootOfUnityError> {
    try_multiply_via_fft_with(a, b, rng, ProductOptions::default())
}

/// [`try_multiply_via_fft`] on [`multiply_over_domain_with`].
fn try_multiply_via_fft_with<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    rng: &mut R,
    options: ProductOptions,
) -> Result<UnivariatePolynomial<F>, RootOfUnityError> {
    if a.is_zero() || b.is_zero() {
        return Ok(UnivariatePolynomial::zero());
    }

    let points = product_degree(a, b) as usize + 1;
    let size = wrapped_size(points);
    let generator = F::try_two_adic_root_of_unity(size.trailing_zeros(), rng)?;
    // Infallible: `size` is a power of two and the root above has order exactly `size`, which are
    // the only two things the domain checks.
    let domain = FFTDomain::from_generator(generator, size);

    Ok(multiply_over_domain_with(a, b, &domain, options))
}

/// The product of `a` and `b`, by whichever route is faster for their degree.
///
/// Three routes, by measured threshold: schoolbook, then Karatsuba, then a transform. The first
/// two are `multiply_dense`'s own choice on `karatsuba_base_case`. The transform is the field's
/// own above [`fft_multiplication_crossover`] where its two-adicity hosts the product's domain, and
/// the multi-modular product above [`multimodular_multiplication_crossover`] where it does not. A
/// field that has neither — not a word-size prime and without the two-adicity — falls back to
/// `multiply_dense`. Always returns the same polynomial as `a * b`.
pub fn multiply<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    rng: &mut R,
) -> UnivariatePolynomial<F> {
    if a.is_zero() || b.is_zero() {
        return UnivariatePolynomial::zero();
    }
    multiply_above(a, b, transform_crossover::<F>(product_degree(a, b)), rng)
}

/// [`multiply`] with its transform on up to [`ProductOptions::workers`] threads.
///
/// The same routes on the same crossovers and the same result: only the transform product runs
/// on a team, the field's own through [`multiply_over_domain_with`] and the multi-modular one
/// through [`try_multiply_multimodular_with`](crate::try_multiply_multimodular_with). Below the
/// crossover the product is `multiply_dense`'s on the calling thread.
pub fn multiply_with<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    rng: &mut R,
    options: ProductOptions,
) -> UnivariatePolynomial<F> {
    if a.is_zero() || b.is_zero() {
        return UnivariatePolynomial::zero();
    }
    let crossover = transform_crossover::<F>(product_degree(a, b));
    multiply_above_with(a, b, crossover, rng, options)
}

/// The crossover [`multiply`] applies at this product degree: the field's own transform's where its
/// two-adicity hosts the domain, and the multi-modular product's where it does not, unless the
/// product fills too little of the 31-bit primes' transform ([`small_primes_fill`]).
fn transform_crossover<F: KnownOrder>(degree: u32) -> u32 {
    let in_field = fft_multiplication_crossover::<F>();
    if degree < in_field.min(multimodular_multiplication_crossover::<F>()) {
        // Dense either way; skips reading the two-adicity, which allocates, on a small product.
        return in_field;
    }
    let points = degree as usize + 1;
    let size = wrapped_size(points);
    if size.trailing_zeros() <= F::two_adicity() {
        in_field
    } else if super::multimodular::small_primes_are_packed()
        && !small_primes_fill::<F>(points, size)
    {
        // A product that barely spills past a power of two keeps Karatsuba (#2578).
        u32::MAX
    } else {
        multimodular_multiplication_crossover::<F>()
    }
}

/// [`multiply`] with the crossover stated rather than taken from the measurement.
///
/// For a caller who has measured their own field, or whose polynomials are sparse enough that the
/// schoolbook loop skips most of its work and the default threshold is too low. At and above
/// `crossover` it tries the field's own transform, then the multi-modular product, then
/// `multiply_dense`.
pub fn multiply_above<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    crossover: u32,
    rng: &mut R,
) -> UnivariatePolynomial<F> {
    multiply_above_with(a, b, crossover, rng, ProductOptions::default())
}

/// [`multiply_above`] on [`ProductOptions::workers`].
fn multiply_above_with<F: KnownOrder, R: RngCore + CryptoRng>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    crossover: u32,
    rng: &mut R,
    options: ProductOptions,
) -> UnivariatePolynomial<F> {
    if a.is_zero() || b.is_zero() {
        return UnivariatePolynomial::zero();
    }

    if product_degree(a, b) < crossover {
        return multiply_dense(a, b);
    }

    // Not a rare corner: a field whose two-adicity cannot host the domain takes the multi-modular
    // arm at *every* degree above the crossover. Mersenne-31 and 2^64 - 59 are such fields. Only a
    // field that is neither NTT-friendly nor a word-size prime reaches `multiply_dense` here.
    try_multiply_via_fft_with(a, b, rng, options)
        .ok()
        .or_else(|| try_multiply_multimodular_with(a, b, options).ok())
        .unwrap_or_else(|| multiply_dense(a, b))
}

/// The degree of the product, which over a field is the sum of the degrees.
///
/// Both operands are nonzero at every call site, so no leading coefficient is zero and the
/// leading terms cannot cancel.
fn product_degree<F: FiniteField>(a: &UnivariatePolynomial<F>, b: &UnivariatePolynomial<F>) -> u32 {
    a.degree() + b.degree()
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, Rng, SeedableRng};

    use crate::{
        fft::{
            multimodular::try_multiply_multimodular,
            multiply::{
                fft_multiplication_crossover, multimodular_multiplication_crossover, multiply,
                multiply_above, multiply_over_domain, multiply_over_domain_with, multiply_with,
                transform_crossover, try_multiply_via_fft, ProductOptions,
            },
        },
        fields::{
            BabyBear, Bn254Fr, Gf13Pow4, KoalaBear, Mersenne31, RootOfUnityError,
            Zp18446744069414584321, Zp18446744073709551557, Zp65537,
        },
        karatsuba_base_case_unstable,
        poly::multiply_dense,
        test_support::schoolbook_product,
        FFTDomain, FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
    };

    /// A polynomial of exactly the given degree: the leading coefficient is never zero.
    fn random_polynomial<F: FiniteField, R: Rng>(
        degree: usize,
        rng: &mut R,
    ) -> UnivariatePolynomial<F> {
        let mut coefficients: Vec<F> = (0..=degree)
            .map(|_| F::new(rng.gen::<u32>() as u64))
            .collect();
        while coefficients[degree].is_zero() {
            coefficients[degree] = F::new(rng.gen::<u32>() as u64);
        }
        UnivariatePolynomial::new(&coefficients)
    }

    /// The transform agrees with the schoolbook product it replaces, over one field.
    fn agrees_with_schoolbook<F: KnownOrder>(seed: u64, degrees: &[(usize, usize)]) {
        let mut rng = StdRng::seed_from_u64(seed);
        for &(da, db) in degrees {
            let a = random_polynomial::<F, _>(da, &mut rng);
            let b = random_polynomial::<F, _>(db, &mut rng);
            let expected = schoolbook_product(&a, &b);
            let product = try_multiply_via_fft(&a, &b, &mut rng)
                .expect("the field has the two-adicity for this degree");
            assert_eq!(product, expected, "degrees {da} and {db}");
            assert_eq!(product.degree() as usize, da + db);
        }
    }

    /// The transform's product is the schoolbook product, over every field with an NTT domain.
    ///
    /// The degree pairs include the boundary where `da + db + 1` is exactly a power of two, which
    /// is where an off-by-one in the domain size would wrap the product around.
    #[test]
    fn test_the_transform_agrees_with_schoolbook() {
        let degrees = [
            (0, 0),
            (1, 0),
            (1, 1),
            (3, 4),
            (4, 3),
            (7, 8),
            (15, 16),
            (31, 32),
        ];
        agrees_with_schoolbook::<Zp65537>(1, &degrees);
        agrees_with_schoolbook::<KoalaBear>(2, &degrees);
        agrees_with_schoolbook::<BabyBear>(3, &degrees);
        agrees_with_schoolbook::<Zp18446744069414584321>(4, &degrees);
        agrees_with_schoolbook::<Bn254Fr>(5, &degrees);
    }

    /// A degree whose domain would exceed the field's two-adicity is an error, not a wrong product.
    ///
    /// `2^31 - 1` is a Mersenne prime, so `q - 1 = 2 * (2^30 - 1)` and the largest power-of-two
    /// domain has two points. A product of degree 2 needs four.
    #[test]
    fn test_a_field_without_the_two_adicity_refuses() {
        let mut rng = StdRng::seed_from_u64(7);
        let a = random_polynomial::<Mersenne31, _>(1, &mut rng);
        let b = random_polynomial::<Mersenne31, _>(1, &mut rng);
        assert_eq!(
            try_multiply_via_fft(&a, &b, &mut rng),
            Err(RootOfUnityError::TwoAdicityExceeded {
                log_n: 2,
                two_adicity: 1,
            })
        );
    }

    /// The dispatcher stays exact on such a field, below and above the in-field crossover.
    #[test]
    fn test_the_dispatcher_is_exact_when_the_field_cannot_host_a_domain() {
        let mut rng = StdRng::seed_from_u64(11);
        assert_eq!(Mersenne31::two_adicity(), 1);
        for degree in [1, 8, 64, 2049, 3000] {
            let a = random_polynomial::<Mersenne31, _>(degree, &mut rng);
            let b = random_polynomial::<Mersenne31, _>(degree, &mut rng);
            let product = multiply(&a, &b, &mut rng);
            assert_eq!(product, schoolbook_product(&a, &b), "degree {degree}");
            assert_eq!(product.degree() as usize, 2 * degree, "degree {degree}");
        }
    }

    /// Above the in-field crossover over a field of two-adicity 1, `try_multiply_via_fft` reports
    /// the error `multiply_above` catches, and the multi-modular arm then gives the product.
    #[test]
    fn test_a_low_two_adicity_field_takes_the_multimodular_arm() {
        let mut rng = StdRng::seed_from_u64(1_111);
        let degree = 2_049;
        let a = random_polynomial::<Mersenne31, _>(degree, &mut rng);
        let b = random_polynomial::<Mersenne31, _>(degree, &mut rng);
        assert!(
            try_multiply_via_fft(&a, &b, &mut rng).is_err(),
            "a two-adicity of 1 cannot host this domain, so the fallback is live"
        );
        let expected = schoolbook_product(&a, &b);
        assert_eq!(try_multiply_multimodular(&a, &b).unwrap(), expected);
        assert_eq!(multiply_above(&a, &b, 0, &mut rng), expected);
        assert_eq!(multiply(&a, &b, &mut rng), expected);
    }

    /// A field with neither the two-adicity nor a word residue reaches `multiply_dense`.
    ///
    /// GF(13^4) has `q - 1 = 2^4 * 1785`, so a product of degree 38 needs 64 points it cannot host,
    /// and as an extension field it has no word residue.
    #[test]
    fn test_a_field_with_neither_transform_falls_back_to_dense() {
        let mut rng = StdRng::seed_from_u64(1_226);
        assert_eq!(Gf13Pow4::two_adicity(), 4);
        let a = random_polynomial::<Gf13Pow4, _>(19, &mut rng);
        let b = random_polynomial::<Gf13Pow4, _>(19, &mut rng);
        assert!(try_multiply_via_fft(&a, &b, &mut rng).is_err());
        assert!(try_multiply_multimodular(&a, &b).is_err());
        assert_eq!(
            multiply_above(&a, &b, 0, &mut rng),
            schoolbook_product(&a, &b)
        );
    }

    /// 2^64 - 59, the issue's field: the dispatcher agrees with Karatsuba on both sides of the
    /// multi-modular crossover, at product degrees one below it and at it.
    #[test]
    fn test_the_dispatcher_agrees_across_the_multimodular_crossover() {
        type F = Zp18446744073709551557;
        let mut rng = StdRng::seed_from_u64(12_262);
        let half = multimodular_multiplication_crossover::<F>() as usize / 2;
        for (da, db) in [(half - 1, half), (half, half)] {
            let a = random_polynomial::<F, _>(da, &mut rng);
            let b = random_polynomial::<F, _>(db, &mut rng);
            assert_eq!(
                multiply(&a, &b, &mut rng),
                multiply_dense(&a, &b),
                "{da}, {db}"
            );
        }
    }

    /// `multiply` takes the multi-modular crossover exactly where the field cannot host the domain.
    #[test]
    fn test_the_crossover_depends_on_whether_the_field_hosts_the_domain() {
        let wide = multimodular_multiplication_crossover::<Zp18446744073709551557>();
        // 2^64 - 59: two-adicity 2, so any product past 4 points takes the multi-modular crossover.
        assert_eq!(transform_crossover::<Zp18446744073709551557>(5_000), wide);
        assert_eq!(
            transform_crossover::<Mersenne31>(40_000),
            multimodular_multiplication_crossover::<Mersenne31>()
        );
        // Goldilocks hosts it, so the in-field figure applies.
        assert_eq!(transform_crossover::<Zp18446744069414584321>(5_000), 512);
        // Zp65537 hosts 2^16 points and no more, and a product up to 64 coefficients past that
        // wraps onto them (#2547): past that, the multi-modular figure.
        assert_eq!(transform_crossover::<Zp65537>(65_535), 512);
        assert_eq!(transform_crossover::<Zp65537>(65_599), 512);
        assert_eq!(transform_crossover::<Zp65537>(65_600), wide);
    }

    /// The multi-modular crossover is indexed by element width, and by which primes the product
    /// runs over (#2578): the 31-bit primes' figures where their transform is packed, the 64-bit
    /// primes' elsewhere. Read through the capability, so no architecture is assumed.
    #[test]
    fn test_the_multimodular_crossover_follows_the_element_width_and_the_primes() {
        let expected = match crate::fft::multimodular::small_primes_are_packed() {
            true => (4096, 1024),
            false => (32768, 4096),
        };
        let got = (
            multimodular_multiplication_crossover::<Mersenne31>(),
            multimodular_multiplication_crossover::<Zp18446744073709551557>(),
        );
        assert_eq!(got, expected);
    }

    /// The dispatcher agrees with schoolbook across all three routes' thresholds.
    ///
    /// Over an 8-byte field the Karatsuba base case is 16 coefficients and the transform threshold
    /// is a product degree of 512, so these operand degrees land on every route: 1 and 4 schoolbook
    /// inside `multiply_dense`, 16 through 300 Karatsuba, 600 and 1100 the transform.
    #[test]
    fn test_the_dispatcher_agrees_with_schoolbook_on_every_route() {
        let mut rng = StdRng::seed_from_u64(13);
        assert_eq!(fft_multiplication_crossover::<Zp65537>(), 512);
        assert_eq!(karatsuba_base_case_unstable::<Zp65537>(), 16);
        for degree in [1, 4, 16, 64, 300, 600, 1100] {
            let a = random_polynomial::<Zp65537, _>(degree, &mut rng);
            let b = random_polynomial::<Zp65537, _>(degree, &mut rng);
            assert_eq!(
                multiply(&a, &b, &mut rng),
                schoolbook_product(&a, &b),
                "degree {degree}"
            );
        }
    }

    /// Every degree from zero to past twice the widest Karatsuba base case agrees with schoolbook,
    /// which pins the schoolbook/Karatsuba boundary inside `multiply_dense` rather than sampling
    /// around it.
    ///
    /// Over a 4-byte field, where the base case is 48 — the largest of the three tiers, so this
    /// also covers the 16 and 4 of the others.
    #[test]
    fn test_every_small_degree_agrees_with_schoolbook() {
        let mut rng = StdRng::seed_from_u64(1_185);
        for degree in 0..=100 {
            let a = random_polynomial::<KoalaBear, _>(degree, &mut rng);
            let b = random_polynomial::<KoalaBear, _>(degree, &mut rng);
            let expected = schoolbook_product(&a, &b);
            let dispatched = multiply(&a, &b, &mut rng);
            assert_eq!(dispatched, expected, "degree {degree}");
            assert_eq!(dispatched.degree(), expected.degree(), "degree {degree}");
        }
    }

    /// The crossover is indexed by element width, which is what the measurement varies with.
    ///
    /// The figures are #185's, measured against Karatsuba rather than against schoolbook; see
    /// `fft_multiplication_crossover`'s doc comment for the table and for why the 4-byte tier fell
    /// 4x while the 32-byte tier did not move.
    #[test]
    fn test_the_crossover_follows_the_element_width() {
        assert_eq!(std::mem::size_of::<KoalaBear>(), 4);
        // A field whose transform runs packed butterflies crosses 16x lower (#1208).
        let four_bytes = if KoalaBear::packed_butterflies() {
            256
        } else {
            4096
        };
        assert_eq!(fft_multiplication_crossover::<KoalaBear>(), four_bytes);
        assert!(!Mersenne31::packed_butterflies());
        assert_eq!(fft_multiplication_crossover::<Mersenne31>(), 4096);
        assert_eq!(std::mem::size_of::<Zp18446744069414584321>(), 8);
        assert_eq!(
            fft_multiplication_crossover::<Zp18446744069414584321>(),
            512
        );
        assert_eq!(std::mem::size_of::<Bn254Fr>(), 32);
        assert_eq!(fft_multiplication_crossover::<Bn254Fr>(), 512);
    }

    /// Every threshold is at or above the Karatsuba base case for the same width, so the three
    /// routes are ordered and no band is skipped.
    ///
    /// This is the invariant that would break silently if one of the two constants were
    /// re-measured without the other: a transform threshold below the base case would leave
    /// Karatsuba unreachable through `multiply`.
    #[test]
    fn test_the_three_routes_are_ordered_at_every_width() {
        fn ordered<F: FiniteField>() {
            let base_case = karatsuba_base_case_unstable::<F>() as u32;
            let crossover = fft_multiplication_crossover::<F>();
            assert!(
                base_case <= crossover,
                "base case {base_case} is above the transform crossover {crossover} for a {}-byte element",
                std::mem::size_of::<F>()
            );
        }
        ordered::<KoalaBear>();
        ordered::<Mersenne31>();
        ordered::<Zp65537>();
        ordered::<Zp18446744069414584321>();
        ordered::<Bn254Fr>();
    }

    /// An explicit crossover overrides the measured one, in both directions.
    #[test]
    fn test_an_explicit_crossover_chooses_the_route() {
        let mut rng = StdRng::seed_from_u64(29);
        let a = random_polynomial::<Zp65537, _>(8, &mut rng);
        let b = random_polynomial::<Zp65537, _>(8, &mut rng);
        let expected = schoolbook_product(&a, &b);
        // Degree 16 is below the default, so force the transform with a crossover of zero.
        assert_eq!(multiply_above(&a, &b, 0, &mut rng), expected);
        assert_eq!(multiply_above(&a, &b, u32::MAX, &mut rng), expected);
    }

    /// Multiplying by the zero polynomial gives zero, which has no degree to transform.
    #[test]
    fn test_a_zero_operand_gives_zero() {
        let mut rng = StdRng::seed_from_u64(17);
        let a = random_polynomial::<Zp65537, _>(5, &mut rng);
        let zero = UnivariatePolynomial::<Zp65537>::zero();
        assert!(try_multiply_via_fft(&a, &zero, &mut rng).unwrap().is_zero());
        assert!(try_multiply_via_fft(&zero, &a, &mut rng).unwrap().is_zero());
        assert!(multiply(&zero, &zero, &mut rng).is_zero());
    }

    /// One domain serves many products, which is why the domain is a parameter.
    #[test]
    fn test_one_domain_serves_several_products() {
        let mut rng = StdRng::seed_from_u64(19);
        let n = 32;
        let w = Zp65537::root_of_unity(n as u64, &mut rng);
        let domain = FFTDomain::from_generator(w, n);

        for _ in 0..5 {
            let a = random_polynomial::<Zp65537, _>(10, &mut rng);
            let b = random_polynomial::<Zp65537, _>(10, &mut rng);
            assert_eq!(
                multiply_over_domain(&a, &b, &domain),
                schoolbook_product(&a, &b)
            );
        }
    }

    /// A domain too small for the product is a programmer error, since the caller chose it.
    #[test]
    #[should_panic(expected = "needs a domain of at least")]
    fn test_a_domain_too_small_for_the_product_is_refused() {
        let mut rng = StdRng::seed_from_u64(23);
        let w = Zp65537::root_of_unity(8, &mut rng);
        let domain = FFTDomain::from_generator(w, 8);
        let a = random_polynomial::<Zp65537, _>(5, &mut rng);
        let b = random_polynomial::<Zp65537, _>(5, &mut rng);
        // The product has degree 10, so 11 points: three past 8, beyond the sqrt(8) a domain of
        // eight points may wrap and correct.
        let _ = multiply_over_domain(&a, &b, &domain);
    }

    /// A product `r` coefficients past the domain, for `r` up to the allowance, is computed on
    /// the domain by wrapping and correcting (#2547), in balanced and unbalanced shapes,
    /// including an operand longer than the domain itself.
    #[test]
    fn test_a_product_just_past_the_domain_wraps_and_corrects() {
        fn check<F: KnownOrder>(seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            for log_size in [6u32, 10] {
                let size = 1usize << log_size;
                let w = F::root_of_unity(size as u64, &mut rng);
                let domain = FFTDomain::from_generator(w, size);
                for r in 1..=8 {
                    let points = size + r;
                    for la in [points / 2, points - 1, 3, size + 1] {
                        if la < 1 || la > points - 1 + 1 || la > points {
                            continue;
                        }
                        let lb = points + 1 - la;
                        let a = random_polynomial::<F, _>(la - 1, &mut rng);
                        let b = random_polynomial::<F, _>(lb - 1, &mut rng);
                        assert_eq!(
                            multiply_over_domain(&a, &b, &domain),
                            schoolbook_product(&a, &b),
                            "size {size}, lengths {la} x {lb}"
                        );
                    }
                }
            }
        }
        check::<BabyBear>(2_547);
        check::<Zp18446744069414584321>(2_548);
    }

    /// The transform's own entry sizes the domain the same way: degree-2^k operands, whose
    /// product is one past a power of two, agree with schoolbook at lengths 2^m + r and
    /// around them, and Zp65537 now hosts a product one past its 2^16-point maximum.
    #[test]
    fn test_try_multiply_via_fft_wraps_products_just_past_a_power_of_two() {
        let mut rng = StdRng::seed_from_u64(25_470);
        for m in [8usize, 11] {
            for points in (1 << m) - 2..=(1 << m) + 9 {
                let da = points / 2;
                let db = points - 1 - da;
                let a = random_polynomial::<KoalaBear, _>(da, &mut rng);
                let b = random_polynomial::<KoalaBear, _>(db, &mut rng);
                assert_eq!(
                    try_multiply_via_fft(&a, &b, &mut rng).unwrap(),
                    schoolbook_product(&a, &b),
                    "points {points}"
                );
            }
        }
        let a = random_polynomial::<Zp65537, _>(1 << 15, &mut rng);
        let b = random_polynomial::<Zp65537, _>(1 << 15, &mut rng);
        let product = try_multiply_via_fft(&a, &b, &mut rng)
            .expect("65537 points wrap onto the 2^16-point domain");
        assert_eq!(product, multiply_dense(&a, &b));
    }

    /// The transform product on 1, 2, 4 and 8 workers is the serial one (#2550), over a domain
    /// large enough that each field's team grows past one, with the product filling the domain
    /// and wrapping a few coefficients past it.
    #[test]
    fn test_multiply_over_domain_with_workers_agrees_with_serial() {
        fn check<F: KnownOrder>(seed: u64, log_size: u32) {
            let mut rng = StdRng::seed_from_u64(seed);
            let size = 1usize << log_size;
            let domain = FFTDomain::from_generator(F::root_of_unity(size as u64, &mut rng), size);
            for (la, lb) in [
                (size / 2, size / 2),
                (size / 2 + 1, size / 2 + 4),
                (size - 9, 10),
            ] {
                let a = random_polynomial::<F, _>(la - 1, &mut rng);
                let b = random_polynomial::<F, _>(lb - 1, &mut rng);
                let serial = multiply_over_domain(&a, &b, &domain);
                for workers in [1, 2, 4, 8] {
                    let options = ProductOptions::default().with_workers(workers);
                    assert!(
                        multiply_over_domain_with(&a, &b, &domain, options) == serial,
                        "2^{log_size}, {la} x {lb}, {workers} workers"
                    );
                }
            }
        }
        check::<Zp18446744069414584321>(2_550, 15);
        check::<BabyBear>(2_551, 17);
        check::<Bn254Fr>(2_552, 12);
    }

    /// `multiply_with` reaches the parallel product through both transforms: the field's own over
    /// Goldilocks, the multi-modular one over `2^64 - 59` and Mersenne-31.
    #[test]
    fn test_multiply_with_workers_agrees_with_serial() {
        fn check<F: KnownOrder>(seed: u64, degree: usize) {
            let mut rng = StdRng::seed_from_u64(seed);
            let a = random_polynomial::<F, _>(degree, &mut rng);
            let b = random_polynomial::<F, _>(degree, &mut rng);
            let serial = multiply(&a, &b, &mut rng);
            for workers in [1, 2, 4, 8] {
                let options = ProductOptions::default().with_workers(workers);
                assert!(
                    multiply_with(&a, &b, &mut rng, options) == serial,
                    "degree {degree}, {workers} workers"
                );
            }
        }
        check::<Zp18446744069414584321>(2_553, 1 << 14);
        check::<Zp18446744073709551557>(2_554, 1 << 14);
        check::<Mersenne31>(2_555, 1 << 14);
    }

    /// One worker is the default, and zero means one.
    #[test]
    fn test_product_options_default_to_one_worker() {
        assert_eq!(ProductOptions::default().workers, 1);
        assert_eq!(ProductOptions::default().with_workers(0).workers(), 1);
        assert_eq!(ProductOptions::default().with_workers(6).workers(), 6);
    }
}
