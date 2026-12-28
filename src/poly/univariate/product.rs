//! The univariate layer's product dispatcher: schoolbook, Karatsuba, then a transform (#1225).
//!
//! `&a * &b` and the Newton division's slice products come here. Below the measured crossovers,
//! and over every field no transform serves, the route is [`multiply_karatsuba`] exactly as before.
//! Above them there are two transforms, the same two `fft::multiply` has:
//!
//! - over a field whose [`FiniteField::transform_root_of_unity`] serves the domain,
//!   [`multiply_over_domain`] in the field itself;
//! - over a word-size prime field without such a root — Mersenne-31, `2^64 - 59` — the
//!   multi-modular product [`try_multiply_multimodular`] (#1226), which transforms over auxiliary
//!   NTT primes and recombines by CRT.
//!
//! Both are `fft`'s own entry points, so an improvement there reaches the operator too.
//!
//! **No `KnownOrder` and no randomness.** `Mul`'s signature carries neither, which is what kept the
//! operator off the transform until now (`docs/research/fast-univariate.md` §4.1). The in-field
//! root comes from the deterministic `FiniteField` hook #783 added for the transform tree, and the
//! multi-modular product reads its modulus off [`FiniteField::word_residue`], so the operator stays
//! bounded on `FiniteField` alone. Fields with neither — the binary fields, the extension fields —
//! keep Karatsuba at every degree.
//!
//! **Bit-identical to Karatsuba everywhere.** Every route computes the product exactly over the
//! field, so the choice changes the work and never the answer.

use crate::{
    fft::{
        evaluate, fft_multiplication_crossover, interpolate, multimodular_multiplication_crossover,
        multiply_over_domain_with, try_multiply_multimodular_with,
        wrap::{wrap_allowance, wrapped_size},
        FFTDomain, ProductOptions,
    },
    poly::univariate::{
        karatsuba::{multiply_karatsuba, multiply_karatsuba_into},
        Polynomial, UnivariatePolynomial,
    },
    FiniteField,
};

#[cfg(test)]
thread_local! {
    /// How many products this thread has sent through either transform: the tests' proof that a
    /// route was taken, since its output is by design indistinguishable from Karatsuba's.
    static TRANSFORM_PRODUCTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };

    /// How many of those went through the multi-modular product.
    static MULTIMODULAR_PRODUCTS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };

    /// Set by [`karatsuba_only`]: every product on this thread takes the old route, so a primitive
    /// can be run both ways and its outputs compared.
    static KARATSUBA_ONLY: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `f` with both transform routes switched off on this thread.
#[cfg(test)]
pub(crate) fn karatsuba_only<T>(f: impl FnOnce() -> T) -> T {
    KARATSUBA_ONLY.with(|flag| flag.set(true));
    let result = f();
    KARATSUBA_ONLY.with(|flag| flag.set(false));
    result
}

/// Products this thread has sent through either transform so far.
#[cfg(test)]
pub(crate) fn transform_products() -> usize {
    TRANSFORM_PRODUCTS.with(std::cell::Cell::get)
}

/// Products this thread has sent through the multi-modular product so far.
#[cfg(test)]
pub(crate) fn multimodular_products() -> usize {
    MULTIMODULAR_PRODUCTS.with(std::cell::Cell::get)
}

/// Which transform a block product goes through.
enum Route<'d, F: FiniteField> {
    InField(&'d FFTDomain<F>),
    Multimodular,
}

/// How a product goes through a transform: the route, and the block length the longer operand is
/// cut into so that every block's product with the shorter one fits one transform size.
struct Plan<'d, F: FiniteField> {
    route: Route<'d, F>,
    block: usize,
}

/// What one computation's products keep between them: the transform domains, so that a caller
/// forming many products, half-GCD's matrices for one, finds a domain's root and twiddles once
/// rather than once per product, and the Karatsuba arena (#2549). [`multiply_polynomials`]
/// starts an empty one per product.
#[derive(Default)]
pub(crate) struct ProductCache<F: FiniteField> {
    /// Entry `j` serves size `2^j`.
    by_log: Vec<CachedSize<F>>,
    arena: Vec<F>,
}

/// One transform size's entry in a [`ProductCache`]: the field's root of that order, once asked
/// for (`Some(None)` when it has none), and its domain, once a product is planned on it.
type CachedSize<F> = (Option<Option<F>>, Option<FFTDomain<F>>);

impl<F: FiniteField> ProductCache<F> {
    fn entry(&mut self, size: usize) -> &mut CachedSize<F> {
        let log = size.trailing_zeros() as usize;
        if self.by_log.len() <= log {
            self.by_log.resize_with(log + 1, || (None, None));
        }
        &mut self.by_log[log]
    }

    /// Whether [`FiniteField::transform_root_of_unity`] serves a domain of `size` points.
    fn has_root(&mut self, size: usize) -> bool {
        self.entry(size)
            .0
            .get_or_insert_with(|| F::transform_root_of_unity(size.trailing_zeros()))
            .is_some()
    }

    /// The domain of `size` points, for a size [`Self::has_root`] answered yes to.
    fn domain(&mut self, size: usize) -> &FFTDomain<F> {
        let (root, domain) = self.entry(size);
        let root = root.flatten().expect("asked only after has_root");
        // The hook promises a root of order exactly `size`, which is all the domain checks.
        domain.get_or_insert_with(|| FFTDomain::from_generator(root, size))
    }
}

/// `log2 3`, Karatsuba's exponent.
const KARATSUBA_EXPONENT: f64 = 1.584_962_500_721_156;

/// The longest block of the long operand whose product with the short one a `size`-point
/// transform holds: up to [`wrap_allowance`] coefficients past `size`, which wrap and are
/// corrected (#2547).
fn block_len(short_len: usize, size: usize) -> usize {
    size + wrap_allowance(size) - short_len + 1
}

/// A transform of `size` points, blocked over the long operand: `blocks * size * log2 size`.
fn transform_cost(short_len: usize, long_len: usize, size: usize) -> f64 {
    let blocks = long_len.div_ceil(block_len(short_len, size)) as f64;
    blocks * size as f64 * f64::from(size.trailing_zeros())
}

/// Karatsuba's `long * short^(log2 3 - 1)`, on the scale where it equals [`transform_cost`] for two
/// `c / 2` operands on a `c`-point domain: the shape the crossover `c` was measured on.
fn karatsuba_cost(short_len: usize, long_len: usize, crossover: usize) -> f64 {
    let c = crossover as f64;
    let scale = c * c.log2() / (c / 2.0).powf(KARATSUBA_EXPONENT);
    scale * long_len as f64 * (short_len as f64).powf(KARATSUBA_EXPONENT - 1.0)
}

/// Whether a product is past crossover `c` at all: its degree, and the short operand's square's.
fn past(short_len: usize, long_len: usize, crossover: usize) -> bool {
    short_len + long_len - 2 >= crossover && 2 * short_len - 2 >= crossover
}

/// The smallest transform size holding a block of the short operand's length.
fn smallest_size(short_len: usize) -> usize {
    wrapped_size(2 * short_len - 1)
}

/// The power of two minimizing [`transform_cost`], from [`smallest_size`] up to the size holding
/// the whole product.
fn cheapest_size(short_len: usize, long_len: usize) -> usize {
    let whole = wrapped_size(short_len + long_len - 1);
    let mut size = smallest_size(short_len);
    let mut best = size;
    while size < whole {
        size *= 2;
        if transform_cost(short_len, long_len, size) < transform_cost(short_len, long_len, best) {
            best = size;
        }
    }
    best
}

/// The plan for a product of `short_len` by `long_len` coefficients, or `None` to keep it on
/// Karatsuba.
///
/// A cost comparison anchored at the route's measured crossover `c`:
/// [`fft_multiplication_crossover`] in the field, [`multimodular_multiplication_crossover`] through
/// CRT. Both were measured against Karatsuba on balanced operands of power-of-two length, so on
/// domains the product nearly fills, and [`karatsuba_cost`] is scaled to agree with
/// [`transform_cost`] there.
///
/// That is stricter than `fft::multiply`'s rule, which takes a transform at every product degree
/// from `c`. The difference is padding. A product one coefficient past a power of two pays for a
/// domain twice its length, which the measured points do not show, and over BN254 a 257 x 257
/// product inside Newton division measured 0.85x on the whole division under the plain degree rule.
///
/// The transform is blocked the way Karatsuba is: one domain sized for the whole product would pay
/// `O(n log n)` in the long length where Karatsuba pays `O(n)`. The size is [`cheapest_size`], or
/// smaller if the field's two-adicity runs out first. Only when the two-adicity cannot hold even
/// [`smallest_size`] is the multi-modular product considered, as in `fft::multiply`. Below `c`, and
/// while the short operand's own square is below it, nothing is costed, which keeps `from_zeros`'s
/// `n x 2` fold and every small product on exactly the route they had.
fn plan<F: FiniteField>(
    short_len: usize,
    long_len: usize,
    cache: &mut ProductCache<F>,
) -> Option<Plan<'_, F>> {
    let plan = plan_quietly::<F>(short_len, long_len, cache)?;
    count_transform(matches!(plan.route, Route::Multimodular));
    Some(plan)
}

/// [`plan`] without counting the product as taken, for a caller that is only asking.
fn plan_quietly<F: FiniteField>(
    short_len: usize,
    long_len: usize,
    cache: &mut ProductCache<F>,
) -> Option<Plan<'_, F>> {
    if short_len == 0 || !transforms_allowed() {
        return None;
    }
    // The multi-modular crossover is never below the in-field one, so a product short of the
    // latter is short of both.
    let in_field = fft_multiplication_crossover::<F>() as usize;
    if !past(short_len, long_len, in_field) {
        return None;
    }

    let smallest = smallest_size(short_len);
    let mut size = cheapest_size(short_len, long_len);
    let root = loop {
        if cache.has_root(size) {
            break true;
        }
        if size == smallest {
            break false;
        }
        size /= 2;
    };
    let plan = match root {
        true => {
            let karatsuba = karatsuba_cost(short_len, long_len, in_field);
            if transform_cost(short_len, long_len, size) > karatsuba {
                return None;
            }
            Plan {
                route: Route::InField(cache.domain(size)),
                block: block_len(short_len, size),
            }
        }
        false => {
            let crossover = multimodular_multiplication_crossover::<F>() as usize;
            if (-F::one()).word_residue().is_none() || !past(short_len, long_len, crossover) {
                return None;
            }
            let size = cheapest_size(short_len, long_len);
            let karatsuba = karatsuba_cost(short_len, long_len, crossover);
            if transform_cost(short_len, long_len, size) > karatsuba {
                return None;
            }
            Plan {
                route: Route::Multimodular,
                block: block_len(short_len, size),
            }
        }
    };
    Some(plan)
}

/// Whether a product may take a transform: always, except on a test thread inside
/// [`karatsuba_only`]. Newton division's cyclic products ask it too.
pub(crate) fn transforms_allowed() -> bool {
    !inside_karatsuba_only()
}

/// Whether this thread is inside [`karatsuba_only`].
#[cfg(test)]
fn inside_karatsuba_only() -> bool {
    KARATSUBA_ONLY.with(std::cell::Cell::get)
}

/// Never, outside the tests.
#[cfg(not(test))]
fn inside_karatsuba_only() -> bool {
    false
}

/// Count one product through a transform, and through the multi-modular one if `multimodular`,
/// for the tests' proof that a route was taken. Nothing outside the tests.
pub(crate) fn count_transform(multimodular: bool) {
    #[cfg(test)]
    {
        TRANSFORM_PRODUCTS.with(|count| count.set(count.get() + 1));
        if multimodular {
            MULTIMODULAR_PRODUCTS.with(|count| count.set(count.get() + 1));
        }
    }
    #[cfg(not(test))]
    let _ = multimodular;
}

/// The cost [`multiply_coefficients_with`] would pay for a `short_len` by `long_len` product
/// through a transform, on [`transform_cost`]'s scale of one transform's `size * log2 size` per
/// block, or `None` where it would take Karatsuba. Newton division compares a cyclic product
/// against it (#2567).
pub(crate) fn linear_transform_cost<F: FiniteField>(
    short_len: usize,
    long_len: usize,
) -> Option<f64> {
    let mut cache = ProductCache::default();
    let plan = plan_quietly::<F>(short_len, long_len, &mut cache)?;
    let size = match plan.route {
        Route::InField(domain) => domain.size(),
        Route::Multimodular => cheapest_size(short_len, long_len),
    };
    Some(transform_cost(short_len, long_len, size))
}

/// One block product through `route`, both operands nonzero, its transforms on up to `options`'
/// workers.
fn multiply_routed<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    route: &Route<'_, F>,
    options: ProductOptions,
) -> UnivariatePolynomial<F> {
    match route {
        Route::InField(domain) => multiply_over_domain_with(a, b, domain, options),
        // `Err` only past the auxiliary primes' transform length or coefficient bound, which no
        // block reaches; Karatsuba is the same answer if one ever does.
        Route::Multimodular => try_multiply_multimodular_with(a, b, options).unwrap_or_else(|_| {
            UnivariatePolynomial::from_coefficients(multiply_karatsuba(
                a.coefficients(),
                b.coefficients(),
            ))
        }),
    }
}

/// `short * long` block by block through `plan`, as `a.len() + b.len() - 1` coefficients.
fn multiply_blocked<F: FiniteField>(
    short: &[F],
    long: &[F],
    plan: &Plan<'_, F>,
    options: ProductOptions,
) -> Vec<F> {
    let mut product = vec![F::zero(); short.len() + long.len() - 1];
    let short = UnivariatePolynomial::new(short);
    if short.is_zero() {
        return product;
    }
    for (i, block) in long.chunks(plan.block).enumerate() {
        let block = UnivariatePolynomial::new(block);
        if block.is_zero() {
            continue;
        }
        let piece = multiply_routed(&short, &block, &plan.route, options);
        for (slot, c) in product[i * plan.block..]
            .iter_mut()
            .zip(piece.coefficients())
        {
            *slot += *c;
        }
    }
    product
}

/// The shorter operand first.
fn by_length<'a, T>(a: &'a [T], b: &'a [T]) -> (&'a [T], &'a [T]) {
    if a.len() <= b.len() {
        (a, b)
    } else {
        (b, a)
    }
}

/// The product of two polynomials, by the faster route the field allows. What `Mul` runs.
pub(crate) fn multiply_polynomials<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    multiply_polynomials_in(a, b, &mut ProductCache::default())
}

/// [`multiply_polynomials`], keeping what the next product can reuse in `cache`.
pub(crate) fn multiply_polynomials_in<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    cache: &mut ProductCache<F>,
) -> UnivariatePolynomial<F> {
    let (short, long) = by_length(a.coefficients(), b.coefficients());
    if !a.is_zero() && !b.is_zero() {
        if let Some(plan) = plan::<F>(short.len(), long.len(), cache) {
            let options = ProductOptions::default();
            if long.len() <= plan.block {
                return multiply_routed(a, b, &plan.route, options);
            }
            let product = multiply_blocked(short, long, &plan, options);
            return UnivariatePolynomial::from_coefficients(product);
        }
    }
    if short.is_empty() {
        return UnivariatePolynomial::zero();
    }
    let mut product = vec![F::zero(); short.len() + long.len() - 1];
    multiply_karatsuba_into(short, long, &mut product, &mut cache.arena);
    UnivariatePolynomial::from_coefficients(product)
}

/// `a * b` written into `out`, which is at least as long as the product of the trimmed operands
/// and is zero-filled past it: [`multiply_polynomials_in`]'s route on the operands with their
/// high-order zeros stripped, so a tree level stored flat takes the route its trimmed polynomials
/// took. Below the crossovers nothing is allocated (#2561).
pub(crate) fn multiply_into_in<F: FiniteField>(
    a: &[F],
    b: &[F],
    out: &mut [F],
    cache: &mut ProductCache<F>,
) {
    let trimmed =
        |v: &'_ [F]| -> usize { v.iter().rposition(|c| !c.is_zero()).map_or(0, |i| i + 1) };
    let (a, b) = (&a[..trimmed(a)], &b[..trimmed(b)]);
    let (short, long) = by_length(a, b);
    if short.is_empty() {
        out.fill(F::zero());
        return;
    }
    let len = short.len() + long.len() - 1;
    let (product, rest) = out.split_at_mut(len);
    rest.fill(F::zero());
    match plan::<F>(short.len(), long.len(), cache) {
        Some(plan) if long.len() <= plan.block => {
            let options = ProductOptions::default();
            let piece = multiply_routed(
                &UnivariatePolynomial::new(short),
                &UnivariatePolynomial::new(long),
                &plan.route,
                options,
            );
            // The operands are trimmed and nonzero, so the product has its full length.
            product.copy_from_slice(piece.coefficients());
        }
        Some(plan) => {
            product.copy_from_slice(&multiply_blocked(
                short,
                long,
                &plan,
                ProductOptions::default(),
            ));
        }
        None => multiply_karatsuba_into(short, long, product, &mut cache.arena),
    }
}

/// For each entry of `sums`, `left[i] * right[j] + left[k] * right[l]` where the entry is
/// `[(i, j), (k, l)]`: a 2x2 matrix product, or a matrix applied to a pair.
///
/// When the largest of the products takes the in-field transform in one block, every operand is
/// transformed once and every sum is inverted once, on the domain of the largest product: a 2x2
/// matrix product spends 12 transforms where eight separate products spend 24 (#2549). Otherwise
/// each product takes [`multiply_polynomials_in`]'s own route.
pub(crate) fn sums_of_products_in<F: FiniteField>(
    left: &[&UnivariatePolynomial<F>],
    right: &[&UnivariatePolynomial<F>],
    sums: &[[(usize, usize); 2]],
    cache: &mut ProductCache<F>,
) -> Vec<UnivariatePolynomial<F>> {
    let lengths = |(i, j): (usize, usize)| {
        let (a, b) = (left[i].coefficients().len(), right[j].coefficients().len());
        (a.min(b), a.max(b))
    };
    let (short, long) = sums
        .iter()
        .flatten()
        .map(|&term| lengths(term))
        .max_by_key(|(short, long)| short + long)
        .unwrap_or((0, 0));
    let shared = match plan::<F>(short, long, cache) {
        Some(Plan {
            route: Route::InField(_),
            block,
        }) => long <= block,
        _ => false,
    };
    let size = (short + long).saturating_sub(1).next_power_of_two();
    if !shared || !cache.has_root(size) {
        return sums
            .iter()
            .map(|terms| {
                let [first, second] = terms
                    .map(|(i, j)| multiply_polynomials_in(left[i], right[j], cache).coefficients);
                let (mut sum, other) = if first.len() >= second.len() {
                    (first, second)
                } else {
                    (second, first)
                };
                for (slot, value) in sum.iter_mut().zip(&other) {
                    *slot += *value;
                }
                UnivariatePolynomial::from_coefficients(sum)
            })
            .collect();
    }
    let domain = cache.domain(size);
    let mut left_values: Vec<Option<Vec<F>>> = vec![None; left.len()];
    let mut right_values: Vec<Option<Vec<F>>> = vec![None; right.len()];
    for &(i, j) in sums.iter().flatten() {
        left_values[i].get_or_insert_with(|| evaluate(left[i], domain));
        right_values[j].get_or_insert_with(|| evaluate(right[j], domain));
    }
    fn values<F>(slot: &Option<Vec<F>>) -> &[F] {
        slot.as_deref().expect("evaluated above")
    }
    sums.iter()
        .map(|[(i, j), (k, l)]| {
            let sum: Vec<F> = values(&left_values[*i])
                .iter()
                .zip(values(&right_values[*j]))
                .zip(
                    values(&left_values[*k])
                        .iter()
                        .zip(values(&right_values[*l])),
                )
                .map(|((a, b), (c, d))| *a * *b + *c * *d)
                .collect();
            interpolate(&sum, domain)
        })
        .collect()
}

/// [`multiply_polynomials`] on coefficient slices, under [`multiply_karatsuba`]'s contract: exactly
/// `a.len() + b.len() - 1` coefficients, high-order zeros carried rather than trimmed, and an empty
/// `Vec` for an empty operand. The tests' entry; the crate calls [`multiply_coefficients_with`].
#[cfg(test)]
pub(crate) fn multiply_coefficients<F: FiniteField>(a: &[F], b: &[F]) -> Vec<F> {
    multiply_coefficients_with(a, b, ProductOptions::default())
}

/// [`multiply_coefficients`] with a transform product's transforms on up to `options`' workers
/// (#2550). The route is chosen as for one worker, so the work and the answer are the same.
pub(crate) fn multiply_coefficients_with<F: FiniteField>(
    a: &[F],
    b: &[F],
    options: ProductOptions,
) -> Vec<F> {
    let (short, long) = by_length(a, b);
    match plan::<F>(short.len(), long.len(), &mut ProductCache::default()) {
        Some(plan) => multiply_blocked(short, long, &plan, options),
        None => multiply_karatsuba(a, b),
    }
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::{
        karatsuba_only, multimodular_products, multiply_coefficients, plan, sums_of_products_in,
        transform_products, ProductCache, Route,
    };
    use crate::{
        fft::{fft_multiplication_crossover, multimodular_multiplication_crossover},
        fields::{
            BabyBear, Bn254Fr, Gf13Pow4, Gf256, KoalaBear, Mersenne31, PrimeFieldElement64,
            Zp18446744069414584321 as Goldilocks, Zp18446744073709551557 as P64m59, Zp65537, Zp7,
        },
        identities::Zero,
        poly::univariate::{
            compose_mod, div_with_remainder_long_unstable, gcd, karatsuba::multiply_karatsuba,
            pow_mod::pow_mod_limbs, resultant_half_gcd_unstable, xgcd,
        },
        test_support::schoolbook_product,
        FiniteField, Polynomial, UnivariatePolynomial,
    };

    /// 12289 = 3 * 2^12 + 1: a field whose root runs out at a 4096-point domain, inside the band
    /// the 8-byte crossover opens, so both sides of the two-adicity limit are reachable.
    type Zp12289 = PrimeFieldElement64<12289>;

    /// A polynomial of exactly `degree`: the leading coefficient is redrawn until nonzero.
    fn exact<F: FiniteField>(degree: usize, rng: &mut StdRng) -> UnivariatePolynomial<F> {
        let mut c: Vec<F> = (0..=degree).map(|_| F::random(rng)).collect();
        while c[degree].is_zero() {
            c[degree] = F::random(rng);
        }
        UnivariatePolynomial::new(&c)
    }

    /// `&a * &b` against the definition, and whether it went through the transform.
    fn product_route<F: FiniteField>(da: usize, db: usize, seed: u64) -> bool {
        let mut rng = StdRng::seed_from_u64(seed);
        let (a, b) = (exact::<F>(da, &mut rng), exact::<F>(db, &mut rng));
        let before = transform_products();
        let product = &a * &b;
        let took = transform_products() > before;
        assert_eq!(product, schoolbook_product(&a, &b), "degrees {da} x {db}");
        assert_eq!(product.degree() as usize, da + db, "degrees {da} x {db}");
        assert_eq!(product, &a * &b, "the same product on a second call");
        took
    }

    /// Product shapes either side of the crossover `c`, with whether the transform should take
    /// them: never below `c`, not on a domain the product barely fills, and yes on one it does or
    /// overruns by a coefficient it can wrap and correct (#2547).
    fn crossover_shapes(c: usize) -> Vec<(usize, usize, bool)> {
        let half = c / 2;
        // A quarter of c past what 2c points can correct.
        let past = 2 * c - 1 - half + c / 4;
        vec![
            // Product degree c - 1: below the crossover.
            (half, half - 1, false),
            // Degree c, length c + 1: one past a c-point domain, which wraps onto it.
            (half, half, true),
            // Length 2c - 1 and exactly 2c on a 2c-point domain, balanced and 3:1.
            (c - 1, c - 1, true),
            (2 * c - 1 - half, half, true),
            // One past, wrapped onto 2c points.
            (2 * c - half, half, true),
            // Past what 2c points can correct, where no blocking beats Karatsuba.
            (past, half, false),
        ]
    }

    /// Over every NTT-friendly width the operator takes the transform where the cost model says,
    /// and agrees with the definition on both sides.
    #[test]
    fn test_the_operator_takes_the_transform_past_the_crossover_on_ntt_fields() {
        fn check<F: FiniteField>(label: &str, seed: u64) {
            let crossover = fft_multiplication_crossover::<F>() as usize;
            for (i, (da, db, expected)) in crossover_shapes(crossover).into_iter().enumerate() {
                let took = product_route::<F>(da, db, seed + i as u64);
                assert_eq!(took, expected, "{label}: route at degrees {da} x {db}");
                let took = product_route::<F>(db, da, seed + 100 + i as u64);
                assert_eq!(took, expected, "{label}: route at degrees {db} x {da}");
            }
        }
        check::<Goldilocks>("Goldilocks", 1);
        check::<Zp65537>("Zp65537", 2);
        check::<Bn254Fr>("BN254 Fr", 3);
        check::<KoalaBear>("KoalaBear", 4);
        check::<BabyBear>("BabyBear", 5);
    }

    /// A short operand keeps Karatsuba however long the other is, until its product with itself
    /// reaches the crossover; past that the long operand is cut into blocks, which agree with the
    /// definition at every ratio.
    #[test]
    fn test_an_unbalanced_product_keeps_karatsuba_until_the_short_operand_is_long() {
        let half = fft_multiplication_crossover::<Goldilocks>() as usize / 2;
        for short in [0, 1, 2, half - 1] {
            assert!(!product_route::<Goldilocks>(4000, short, 10 + short as u64));
            assert!(!product_route::<Goldilocks>(short, 4000, 20 + short as u64));
        }
        for (long, seed) in [(700, 31), (4000, 32), (40_000, 33)] {
            assert!(product_route::<Goldilocks>(long, half, seed));
            assert!(product_route::<Goldilocks>(half, long, seed + 100));
        }
        let half = fft_multiplication_crossover::<KoalaBear>() as usize / 2;
        assert!(product_route::<KoalaBear>(20 * half + 17, half, 40));
    }

    /// The block domain stays inside the two-adicity when the whole product's would not.
    #[test]
    fn test_blocks_fit_a_field_whose_root_cannot_hold_the_whole_product() {
        // The whole product needs 16384 points; 12289 holds 4096, enough for 1000-long blocks.
        assert!(product_route::<Zp12289>(9999, 999, 83));
        assert!(product_route::<Zp12289>(999, 9999, 84));
    }

    /// Fields without a usable root keep Karatsuba around the in-field crossover, which is below
    /// the multi-modular one (Mersenne-31, `Zp7`), and at every degree when they have no word
    /// residue either: characteristic two, and an extension field.
    #[test]
    fn test_fields_without_a_usable_root_keep_karatsuba_above_the_crossover() {
        fn check<F: FiniteField>(label: &str, seed: u64) {
            let crossover = fft_multiplication_crossover::<F>() as usize;
            for (i, (da, db, _)) in crossover_shapes(crossover).into_iter().enumerate() {
                let took = product_route::<F>(da, db, seed + i as u64);
                assert!(!took, "{label}: transform at degrees {da} x {db}");
            }
        }
        // Where the 31-bit primes run the two crossovers coincide for Mersenne-31 (#2578).
        if multimodular_multiplication_crossover::<Mersenne31>()
            > fft_multiplication_crossover::<Mersenne31>()
        {
            check::<Mersenne31>("Mersenne-31", 40);
        }
        check::<Zp7>("Zp7", 50);
        check::<Gf256>("GF(2^8)", 60);
        check::<Gf13Pow4>("GF(13^4)", 70);
        // Past the multi-modular crossover too: no word residue, so no CRT route.
        let crossover = multimodular_multiplication_crossover::<Gf256>() as usize;
        assert!(!product_route::<Gf256>(crossover - 1, crossover - 1, 71));
    }

    /// A word-size prime with two-adicity 2 takes the multi-modular product (#1226) where the cost
    /// model says, anchored at its own crossover, and agrees with the definition on both sides.
    #[test]
    fn test_a_low_two_adicity_word_prime_takes_the_multimodular_product() {
        let crossover = multimodular_multiplication_crossover::<P64m59>() as usize;
        for (i, (da, db, expected)) in crossover_shapes(crossover).into_iter().enumerate() {
            let before = multimodular_products();
            let took = product_route::<P64m59>(da, db, 200 + i as u64);
            assert_eq!(took, expected, "2^64 - 59: route at degrees {da} x {db}");
            assert_eq!(
                multimodular_products() > before,
                expected,
                "2^64 - 59: CRT at {da} x {db}"
            );
        }
        // Blocked: a 3000-long operand against a 20 000-long one.
        assert!(product_route::<P64m59>(20_000, 2999, 210));
    }

    /// Mersenne-31 reaches the multi-modular product only at its own, much later, 4-byte crossover.
    /// Checked against Karatsuba, since the definition is too slow at this size.
    #[test]
    fn test_mersenne_31_takes_the_multimodular_product_past_its_crossover() {
        type F = Mersenne31;
        let c = multimodular_multiplication_crossover::<F>() as usize;
        let mut rng = StdRng::seed_from_u64(220);
        let (a, b) = (exact::<F>(c - 1, &mut rng), exact::<F>(c - 1, &mut rng));
        let before = multimodular_products();
        let product = &a * &b;
        assert!(
            multimodular_products() > before,
            "Mersenne-31 did not take CRT"
        );
        let expected = multiply_karatsuba(a.coefficients(), b.coefficients());
        assert_eq!(product, UnivariatePolynomial::new(&expected));
    }

    /// Past the field's two-adicity the operator falls back to Karatsuba rather than failing, and
    /// up to it the transform is taken.
    #[test]
    fn test_a_product_past_the_two_adicity_falls_back_to_karatsuba() {
        // 4096 points is the largest domain 12289 holds. A product up to 64 coefficients longer
        // wraps onto it (#2547); a short operand of 3001 needs 8192 points for even one block.
        assert!(product_route::<Zp12289>(2048, 2047, 80));
        assert!(product_route::<Zp12289>(2048, 2048, 81));
        assert!(product_route::<Zp12289>(2048, 2111, 85));
        // Past it, Karatsuba or the multi-modular product, which its cost model takes where the
        // 31-bit primes run (#2578), but never the field's own transform.
        let before = multimodular_products();
        let took = product_route::<Zp12289>(3000, 3000, 82);
        assert_eq!(took, multimodular_products() > before);
    }

    /// Through the operator, products `r` past a power of two for `r` in `1..=8`, and either
    /// side, agree with the definition on the in-field and the multi-modular routes (#2547).
    #[test]
    fn test_products_just_past_a_power_of_two_agree_with_the_definition() {
        // Around twice the field's own crossover, which differs by architecture: BabyBear's is 256
        // where its butterflies are packed (aarch64 with NEON) and 4096 elsewhere.
        fn check<F: FiniteField>(label: &str, seed: u64) {
            let c = fft_multiplication_crossover::<F>() as usize;
            for points in [
                2 * c - 2,
                2 * c - 1,
                2 * c,
                2 * c + 1,
                2 * c + 2,
                2 * c + 8,
                2 * c + 9,
            ] {
                let da = points / 2;
                let db = points - 1 - da;
                let took = product_route::<F>(da, db, seed + points as u64);
                assert!(took, "{label}: {points} points kept Karatsuba");
                let took = product_route::<F>(db, da, 2 * seed + points as u64);
                assert!(took, "{label}: {points} points kept Karatsuba");
            }
        }
        check::<Goldilocks>("Goldilocks", 1);
        check::<BabyBear>("BabyBear", 2);
        let half = multimodular_multiplication_crossover::<P64m59>() as usize;
        for points in 2 * half - 1..=2 * half + 8 {
            let da = points / 2;
            let before = multimodular_products();
            assert!(product_route::<P64m59>(da, points - 1 - da, points as u64));
            assert!(multimodular_products() > before);
        }
    }

    /// The slice form keeps `multiply_karatsuba`'s contract on the transform route: exact length,
    /// high-order zeros carried, an all-zero operand a run of zeros, an empty one an empty product.
    #[test]
    fn test_the_slice_form_keeps_the_karatsuba_contract_on_the_transform_route() {
        type F = Goldilocks;
        let mut rng = StdRng::seed_from_u64(90);
        let mut a: Vec<F> = (0..900).map(|_| F::random(&mut rng)).collect();
        let mut b: Vec<F> = (0..800).map(|_| F::random(&mut rng)).collect();
        a.extend(std::iter::repeat_n(F::zero(), 30));
        b.extend(std::iter::repeat_n(F::zero(), 5));

        let before = transform_products();
        let product = multiply_coefficients(&a, &b);
        assert!(transform_products() > before, "the transform was not taken");
        assert_eq!(product.len(), a.len() + b.len() - 1);
        assert_eq!(product, multiply_karatsuba(&a, &b));

        let zeros = vec![F::zero(); 800];
        assert_eq!(
            multiply_coefficients(&a, &zeros),
            vec![F::zero(); a.len() + 799]
        );
        assert!(multiply_coefficients(&a, &[]).is_empty());
        assert!(multiply_coefficients::<F>(&[], &b).is_empty());
    }

    /// Run `f` on both routes, assert that the transform was reached on the first and that the
    /// two agree.
    fn both_routes<T: PartialEq + std::fmt::Debug>(label: &str, f: impl Fn() -> T) {
        let before = transform_products();
        let fast = f();
        assert!(
            transform_products() > before,
            "{label}: never reached the transform"
        );
        let before = transform_products();
        let old = karatsuba_only(&f);
        assert_eq!(
            transform_products(),
            before,
            "{label}: the control took the transform"
        );
        assert_eq!(fast, old, "{label}: the routes disagree");
    }

    /// Every primitive the issue names is built on these products, and returns the same answer
    /// with them routed as with Karatsuba alone.
    #[test]
    fn test_the_primitives_built_on_the_product_agree_with_the_karatsuba_route() {
        type F = Goldilocks;
        let mut rng = StdRng::seed_from_u64(100);

        // Newton division, checked against long division too, which shares no product.
        let f = exact::<F>(3000, &mut rng);
        let g = exact::<F>(1400, &mut rng);
        both_routes("divrem", || &f % &g);
        both_routes("quotient", || &f / &g);
        assert_eq!((&f / &g, &f % &g), div_with_remainder_long_unstable(&f, &g));

        let h = exact::<F>(1000, &mut rng);
        let base = exact::<F>(999, &mut rng);
        both_routes("pow_mod", || {
            pow_mod_limbs(&base, &[0x1234_5678_9abc_def1, 3], &h)
        });
        let inner = exact::<F>(999, &mut rng);
        let outer = exact::<F>(700, &mut rng);
        both_routes("compose_mod", || compose_mod(&outer, &inner, &h));

        let common = exact::<F>(1000, &mut rng);
        let a = &common * &exact::<F>(2200, &mut rng);
        let b = &common * &exact::<F>(2150, &mut rng);
        both_routes("gcd", || gcd(&a, &b));
        both_routes("xgcd", || xgcd(&a, &b));
        // `resultant` itself is classical Euclid, whose quotients are too short to reach the
        // transform; the half-GCD resultant is the one built on large products.
        let (r, t) = (exact::<F>(2000, &mut rng), exact::<F>(1900, &mut rng));
        both_routes("resultant", || resultant_half_gcd_unstable(&r, &t));

        let points: Vec<F> = (0..1500).map(|_| F::random(&mut rng)).collect();
        // The subproduct tree's node products. `multipoint_evaluate` and `lagrange_interpolate`
        // are not here: over these fields they already take #783's transform tree, not `Mul`.
        both_routes("from_zeros", || UnivariatePolynomial::from_zeros(&points));

        // A word prime without the two-adicity: the same primitives through the CRT product.
        type P = P64m59;
        let f = exact::<P>(12_000, &mut rng);
        let g = exact::<P>(6_000, &mut rng);
        let before = multimodular_products();
        both_routes("divrem over 2^64 - 59", || (&f / &g, &f % &g));
        assert!(multimodular_products() > before, "divrem did not take CRT");
        let h = exact::<P>(4_096, &mut rng);
        let base = exact::<P>(4_095, &mut rng);
        both_routes("pow_mod over 2^64 - 59", || {
            pow_mod_limbs(&base, &[0xffff], &h)
        });
    }

    /// The shared-transform sums of products equal the products summed one by one, on both sides
    /// of the transform: a 2x2 matrix product and a matrix applied to a pair, as half-GCD forms
    /// them.
    #[test]
    fn test_sums_of_products_agree_with_separate_products() {
        fn check<F: FiniteField>(degree: usize, seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            let left: Vec<_> = (0..4).map(|i| exact::<F>(degree + i, &mut rng)).collect();
            let right: Vec<_> = (0..4).map(|i| exact::<F>(degree - i, &mut rng)).collect();
            let (left, right): (Vec<_>, Vec<_>) = (left.iter().collect(), right.iter().collect());
            let sums = [
                [(0, 0), (1, 2)],
                [(0, 1), (1, 3)],
                [(2, 0), (3, 2)],
                [(2, 1), (3, 3)],
            ];
            let mut cache = ProductCache::default();
            let shared = sums_of_products_in(&left, &right, &sums, &mut cache);
            for (sum, [(i, j), (k, l)]) in shared.iter().zip(sums) {
                let expected = &(left[i] * right[j]) + &(left[k] * right[l]);
                assert_eq!(*sum, expected, "degree {degree}");
            }
        }
        // Far enough past the 8-byte crossover that the products take the in-field transform,
        // which is the shared route; and below it, where each product is Karatsuba.
        type F = Goldilocks;
        let mut cache = ProductCache::<F>::default();
        let routed = plan::<F>(1501, 1504, &mut cache).map(|plan| plan.route);
        assert!(matches!(routed, Some(Route::InField(_))));
        check::<F>(1500, 1);
        check::<F>(40, 2);
        check::<KoalaBear>(3000, 3);
    }

    /// The slice form writes the operator's product into a longer buffer, zero-filled past it, for
    /// operands carrying high-order zeros and for a zero operand, and takes the route the trimmed
    /// operands take: Karatsuba, the multi-modular product in one block, and blocked (#2561).
    #[test]
    fn test_multiply_into_matches_the_operator_on_padded_operands() {
        fn check<F: FiniteField>(da: usize, db: usize, multimodular: bool, seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            let (a, b) = (exact::<F>(da, &mut rng), exact::<F>(db, &mut rng));
            let expected = &a * &b;
            let mut padded_a = a.coefficients().to_vec();
            padded_a.extend([F::zero(); 3]);
            let mut padded_b = b.coefficients().to_vec();
            padded_b.push(F::zero());
            let mut out = vec![F::one(); padded_a.len() + padded_b.len() - 1];
            let mut cache = ProductCache::default();
            let before = multimodular_products();
            super::multiply_into_in(&padded_a, &padded_b, &mut out, &mut cache);
            assert_eq!(
                multimodular_products() > before,
                multimodular,
                "{da} x {db}"
            );
            assert_eq!(&out[..da + db + 1], expected.coefficients(), "{da} x {db}");
            assert!(out[da + db + 1..].iter().all(Zero::is_zero), "{da} x {db}");

            let zero = [F::zero(); 4];
            super::multiply_into_in(&zero, &padded_b, &mut out, &mut cache);
            assert!(out.iter().all(Zero::is_zero), "zero x {db}");
        }
        let crossover = multimodular_multiplication_crossover::<P64m59>() as usize;
        check::<P64m59>(20, 7, false, 1);
        check::<P64m59>(crossover - 1, crossover - 1, true, 2);
        check::<P64m59>(20_000, 2999, true, 3);
        check::<Mersenne31>(40, 40, false, 4);
    }
}
