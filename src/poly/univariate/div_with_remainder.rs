//! Polynomial division with remainder.
//!
//! Both `Div` and `Rem` on `DensePolynomial` are one call to this and a projection, so a caller
//! that wants the quotient *and* the remainder must come here rather than write `f / g` and
//! `f % g`, which would run the division twice.
//!
//! Two routes, selected by [`newton_is_cheaper`]:
//!
//! - **Long division** over a coefficient array. Each step subtracts `c * x^e * divisor` from the
//!   working remainder in place, which is `deg(divisor) + 1` multiplications, so dividing degree
//!   `2d` by degree `d` costs `d^2` of them. It allocates nothing beyond its two output arrays and
//!   its inner loop vectorizes.
//! - **Newton inversion of the reversed divisor** (#193), which is `O(M(d))` for whatever product
//!   `M` the crate reaches. Since #231 that product is Karatsuba above a measured base case, so
//!   `M(d) = d^1.585` and this route is genuinely sub-quadratic.
//!
//! Long division is written out rather than expressed with the polynomial operators because doing
//! the latter made it **cubic**. Forming `c * x^e` as a polynomial and multiplying by the divisor
//! ran the schoolbook product over all `e + 1` coefficients of a term that has one, so a step cost
//! `(e + 1) * (deg(divisor) + 1)` rather than `deg(divisor) + 1`, and the sum over e was
//! `d^3 / 2`. Measured at exponent 2.99 by `examples/univariate_scaling.rs` against a predicted
//! 2, which is how it was found: every caller of `pow_mod_limbs` reduces once per squaring, so
//! root finding over a 254-bit field paid `254 * d^3 / 2`.
//!
//! # Why the crossover is a shape and not a number
//!
//! Write `k` for the quotient length `deg f - deg g + 1` and `m` for the divisor length
//! `deg g + 1`. Long division costs `k * m` multiplications, exactly.
//!
//! Newton's cost is driven by **`k` alone**, which is the one thing about this that is not
//! obvious. `k` is the precision the power series is carried to, and the iteration's second
//! product multiplies two series that are both as long as the precision — so the inversion pays
//! `M(k)` no matter how long the divisor is. Only the final `r = f - q*g` sees `m`, and it sees it
//! as the *long* operand of an asymmetric product, which costs `(m/k) * M(k)` rather than `M(m)`.
//! Together:
//!
//! ```text
//!   long division   k * m
//!   Newton          C * M(k)  +  (m/k) * M(k)
//! ```
//!
//! Dividing through by `k * m` with `M(d) = d^e`, `e = log2 3`, the second Newton term becomes
//! `k^(e-1)/k`, which is below 1 for every `k` past the Karatsuba base case. **The recovery never
//! blocks the route; only the inversion does.** Newton therefore wins exactly when
//!
//! ```text
//!   C * k^e < k * m   <=>   m > C * k^(e - 1)
//! ```
//!
//! and the condition is asymmetric in `k` and `m` — which is what the measurement found, in both
//! directions:
//!
//! - **A long quotient against a short divisor must stay on long division.** Dividing degree
//!   `10^6` by degree `250` is 2.5e8 multiplications long-hand against `M(10^6)` by Newton, three
//!   orders of magnitude worse. A gate reading only `deg(g) >= t` would take it.
//! - **A short quotient against a long divisor must take Newton**, and this is the case a
//!   `min(k, m)` rule gets wrong. Measured on this workstation at `k = 1024`, Newton is 3.6x
//!   faster than long division at `m = 65536` over Mersenne-31 and 7.8x over BN254 `Fr` — because
//!   it never pays `M(m)` at all, while long division pays every one of the `k * m` steps.
//!
//! Fixing `C` so that the balanced case `k = m = d` crosses exactly at `d = t` gives
//! `C = t^(2 - e)` and leaves **one** measured constant, [`newton_crossover`], in the same
//! three-tier per-element-width shape as `karatsuba_base_case`. The exponent is the crate's
//! multiplication exponent rather than a second knob.
//!
//! # The floor on `k`, measured by #527
//!
//! The rule above also carries a floor on `k`, which is **not** implied by the inequality: at
//! `k = 2` and `m = 10^6` the inequality holds and the floor is what refuses it. The reason is the
//! `C` the derivation dropped. Newton runs five products at the precision before the recovery, so
//! at small `k` that fixed cost is not amortized.
//!
//! #193 put the floor at `t` because that was the only length it had measured, and guessed the
//! true floor near `t/68`. **Both were wrong, and #527 measured it**: sweeping `k` downward at a
//! fixed `m = 65536`, long division's last win is at `k = 32 / 8 / 16 / 4` over Mersenne-31 in a
//! `u32`, Mersenne-31 in a `u64`, Goldilocks and BN254 `Fr`, and Newton wins by more than 10% from
//! `64 / 16 / 32 / 8`. So a floor at `t` was **16x to 32x too high**, and it forgave 1.2x to 3.7x
//! across a 16x band of `k` on every field.
//!
//! The floor is therefore **[`karatsuba_base_case`]**, not a fourth tuned constant per width.
//! That is what #527 asked for — "a stated function of `t` ... rather than a fourth tuned number"
//! — and it is better than a function of `t`, because it is an existing *measured* constant with
//! the right reason behind it: below the base case every product inside the iteration is
//! schoolbook, so Newton is long division with allocations, and at and above it Karatsuba starts
//! paying for the recursion. Its 48 / 16 / 4 brackets every measured floor without regressing any
//! field — 48 excludes `k = 32`, where the 4-byte field measures 0.99x, and admits `k = 64` at
//! 1.25x; 4 excludes BN254's 1.01x tie at `k = 4` and admits its 1.21x at 8.
//!
//! # Cyclic products above the transform's crossover (#2567)
//!
//! Every product of the Newton route needs only some of its coefficients, so above the
//! transform's crossover each is a cyclic product ([`Cyclic`]) on the fewest points that keep the
//! wanted coefficients clear of the wrap. An inversion step to precision `n` takes two on
//! `N >= n - 1` points and transforms `h` once for both. The quotient's top half is a Newton step
//! on the quotient (Karp–Markstein), so the inverse is needed only to precision `k/2`. The
//! remainder is a cyclic product on `deg g` points. Over Goldilocks at a balanced `2^16` this is
//! about 16 transforms of `2^16` points, where the linear products took about 48. Below the
//! crossover the same steps run on truncated linear products.

use crate::{
    fft::{cyclic::Cyclic, wrap::top_coefficients},
    poly::univariate::{
        karatsuba::karatsuba_base_case,
        product::{
            count_transform, linear_transform_cost, multiply_coefficients_with, transforms_allowed,
        },
        Polynomial, UnivariatePolynomial,
    },
    FiniteField, ProductOptions,
};

/// `log2 3`, the exponent of the product the iteration below calls.
///
/// `Mul` dispatches to `multiply_karatsuba` above its own base case (#231), so this is a property
/// of the crate's multiplication rather than a tuning constant — which is why fixing it does not
/// make the crossover rule two-parameter.
///
/// Since #1225 the products above `fft_multiplication_crossover` go through the transform, whose
/// exponent is lower, so above that degree the rule overstates Newton's cost and errs toward long
/// division. The crossovers themselves sit far below that degree, where it is still Karatsuba.
const KARATSUBA_EXPONENT: f64 = 1.584_962_500_721_156;

/// Quotient length at which Newton inversion overtakes long division on a balanced division, for
/// an element of at most 4 bytes. Measured by `examples/division_crossover.rs`, not derived.
///
/// The dispatch is on `k > t`, so each constant is the largest swept length at which Newton does
/// *not* win by more than 10%. Not the largest at which it loses: inside 10% the two routes cost
/// the same to within this workstation's run-to-run variation, and the tiebreak is then peak
/// memory, where long division's measured `6 n B` beats Newton's `10 n B`. Over Mersenne-31 in a
/// `u32` the balanced row at `d = 1024` is 1.01x, which is that tie exactly, and the first clear
/// win is 1.31x at `d = 2048`.
pub(crate) const NEWTON_CROSSOVER_32_BIT: usize = 1024;

/// The same, for an element of 5 to 8 bytes.
///
/// 256 rather than 512 because the two 8-byte fields disagreed and 256 is the choice that costs
/// neither: at `d = 512` Newton is 1.23x over Mersenne-31 in a `u64` and 1.09x over Goldilocks, so
/// selecting it there wins clearly on one field and ties on the other, while 512 would forgo the
/// 1.23x. At `d = 256` both are losses (0.92x, 0.81x), which is what puts the floor here.
pub(crate) const NEWTON_CROSSOVER_64_BIT: usize = 256;

/// The same, for an element wider than 8 bytes. Measured over BN254 `Fr`, where an element is 32
/// bytes.
pub(crate) const NEWTON_CROSSOVER_WIDE: usize = 128;

/// The measured balanced crossover for `F`, the single source of truth for the dispatch.
///
/// Three tiers because `karatsuba_base_case` found three, and the crossover falls with width for
/// the same reason the base case does: long division's inner loop is a vectorizable
/// `remainder[i] -= c * b` that gets relatively less help the wider the element, while Newton's
/// cost is multiplications, which a wide element makes expensive on both sides alike. The measured
/// fall is 8x across the widths this crate uses, in the same direction as the base case's 12x.
pub(crate) fn newton_crossover<F: FiniteField>() -> usize {
    match std::mem::size_of::<F>() {
        0..=4 => NEWTON_CROSSOVER_32_BIT,
        5..=8 => NEWTON_CROSSOVER_64_BIT,
        _ => NEWTON_CROSSOVER_WIDE,
    }
}

/// Whether Newton inversion is the cheaper route for a quotient of length `quotient_len` against a
/// divisor of length `divisor_len`. See the module comment for the derivation.
pub(crate) fn newton_is_cheaper<F: FiniteField>(quotient_len: usize, divisor_len: usize) -> bool {
    newton_is_cheaper_within(
        quotient_len,
        divisor_len,
        newton_crossover::<F>(),
        karatsuba_base_case::<F>(),
    )
}

/// [`newton_is_cheaper`] with the crossover supplied, so that a sweep can move it.
fn newton_is_cheaper_at(quotient_len: usize, divisor_len: usize, crossover: usize) -> bool {
    newton_is_cheaper_within(quotient_len, divisor_len, crossover, crossover)
}

/// [`newton_is_cheaper_at`] with the floor supplied separately from the balanced crossover.
///
/// Two parameters because #527 measured them apart: the crossover sets `C` in the inequality and
/// the floor bounds the precision, and they differ by 16x to 32x. A sweep can move either.
fn newton_is_cheaper_within(
    quotient_len: usize,
    divisor_len: usize,
    crossover: usize,
    floor: usize,
) -> bool {
    // The floor on the precision, a genuine extra condition rather than a restatement of the
    // inequality below — see the module comment for what #527 measured it at and why it is
    // `karatsuba_base_case` rather than a tuned constant. It also keeps the floating point off
    // every tiny division, and tiny divisions are most of them: every `pow_mod` squaring reduces
    // once.
    if quotient_len <= floor {
        return false;
    }

    // The balanced case, decided integrally and with no floating point at all. `k = m` is exactly
    // what the crossover was measured at, and in exact arithmetic the inequality below reduces to
    // `t > t` there — so it is already the right answer and the only risk is rounding. Left to two
    // `powf` calls it fell the *wrong* way, selecting Newton at the measured crossover rather than
    // above it. Before #527 this was covered by the floor equalling the crossover; now that they
    // differ by 16x-32x it needs saying separately.
    if quotient_len == divisor_len {
        return quotient_len > crossover;
    }
    let c = (crossover as f64).powf(2.0 - KARATSUBA_EXPONENT);
    (divisor_len as f64) > c * (quotient_len as f64).powf(KARATSUBA_EXPONENT - 1.0)
}

/// Computes dividend = quotient * divisor + remainder.
///
/// # Panics
/// Panics if `divisor` is the zero polynomial.
pub fn div_with_remainder<F: FiniteField>(
    dividend: &UnivariatePolynomial<F>,
    divisor: &UnivariatePolynomial<F>,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    div_with_remainder_with(dividend, divisor, ProductOptions::default())
}

/// [`Polynomial::div_with_remainder`], with the products of its Newton route on up to
/// [`ProductOptions::workers`] threads (#2550).
///
/// The route is chosen as `div_with_remainder` chooses it, and the quotient and remainder are the
/// same. On the Newton route each product the transform serves takes a team as
/// [`multiply_over_domain_with`](crate::multiply_over_domain_with) or
/// [`try_multiply_multimodular_with`](crate::try_multiply_multimodular_with) does; long division and
/// the products below the transform's crossover stay on the calling thread.
///
/// # Panics
/// Panics if `divisor` is the zero polynomial.
pub fn div_with_remainder_with<F: FiniteField>(
    dividend: &UnivariatePolynomial<F>,
    divisor: &UnivariatePolynomial<F>,
    options: ProductOptions,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    let Some((f, g)) = reducible(dividend, divisor) else {
        return (UnivariatePolynomial::zero(), dividend.clone());
    };

    let (quotient, remainder) = if newton_is_cheaper::<F>(f.len() - g.len() + 1, g.len()) {
        divide_newton(f, g, options)
    } else {
        divide_long(f, g)
    };

    (
        UnivariatePolynomial::new(&quotient),
        UnivariatePolynomial::new(&remainder),
    )
}

/// The quotient alone, skipping the work that only the remainder needs.
///
/// This is not the same saving on both routes, which is why it is a separate entry point rather
/// than a projection of [`div_with_remainder`]. Long division produces the remainder *in* its
/// working array, so dropping it saves nothing. Newton produces the quotient first and recovers
/// `r = f - q*g` with one more product, a cyclic one on `deg g` points above the transform's
/// crossover (#2567), so dropping it saves that product. `Div` takes this; `Rem` cannot.
pub fn quotient<F: FiniteField>(
    dividend: &UnivariatePolynomial<F>,
    divisor: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    let Some((f, g)) = reducible(dividend, divisor) else {
        return UnivariatePolynomial::zero();
    };

    let quotient = if newton_is_cheaper::<F>(f.len() - g.len() + 1, g.len()) {
        quotient_newton(f, g, ProductOptions::default())
    } else {
        divide_long(f, g).0
    };
    UnivariatePolynomial::new(&quotient)
}

/// Repeated reduction modulo one fixed divisor, with the Newton reciprocal paid for once.
///
/// [`div_with_remainder`] inverts `rev(g)` on every call, which is most of the Newton route's
/// cost. A caller reducing many products by the same modulus keeps the inverse to the precision
/// its largest dividend needs, and each reduction is then two products.
pub(crate) struct PreparedDivisor<F: FiniteField> {
    divisor: Vec<F>,
    reversed_inverse: Vec<F>,
}

impl<F: FiniteField> PreparedDivisor<F> {
    /// Prepares `divisor` for dividends of fewer than `divisor.len() + precision` coefficients.
    ///
    /// # Panics
    /// Panics if `divisor` is the zero polynomial or `precision` is zero.
    pub(crate) fn new(divisor: &UnivariatePolynomial<F>, precision: usize) -> Self {
        assert!(!divisor.is_zero(), "Divisor must not be zero");
        let divisor = divisor.coefficients().to_vec();
        let reversed: Vec<F> = divisor.iter().rev().copied().collect();
        let reversed_inverse = invert_mod_xk(&reversed, precision, ProductOptions::default());
        Self {
            divisor,
            reversed_inverse,
        }
    }

    /// Coefficients of the divisor, so `deg + 1`.
    pub(crate) fn divisor_len(&self) -> usize {
        self.divisor.len()
    }

    /// `rev(divisor)^-1 mod x^precision`.
    pub(crate) fn reversed_inverse(&self) -> &[F] {
        &self.reversed_inverse
    }

    /// `dividend mod divisor`.
    ///
    /// # Panics
    /// Panics if the dividend exceeds the precision the divisor was prepared for.
    pub(crate) fn rem(&self, dividend: &UnivariatePolynomial<F>) -> UnivariatePolynomial<F> {
        let (f, g) = (dividend.coefficients(), self.divisor.as_slice());
        if f.len() < g.len() {
            return dividend.clone();
        }
        let k = f.len() - g.len() + 1;
        assert!(
            k <= self.reversed_inverse.len(),
            "dividend of length {} exceeds the prepared precision",
            f.len()
        );
        let reversed_dividend: Vec<F> = f.iter().rev().take(k).copied().collect();
        let one = ProductOptions::default();
        let mut q = multiply_truncated(&reversed_dividend, &self.reversed_inverse[..k], k, one);
        q.reverse();
        // Only the coefficients below deg g survive; the rest cancel against the dividend.
        let low = g.len() - 1;
        let product = multiply_truncated(&q, g, low, one);
        let remainder: Vec<F> = f[..low].iter().zip(product).map(|(a, b)| *a - b).collect();
        UnivariatePolynomial::new(&remainder)
    }
}

/// The two coefficient slices, or `None` when the dividend is already the remainder.
///
/// Both routes need `deg(f) >= deg(g)` and a non-zero divisor, and both need the slices trimmed so
/// that `len() - 1` is the true degree — which `UnivariatePolynomial::new` guarantees.
///
/// # Panics
/// Panics if `divisor` is the zero polynomial.
fn reducible<'a, F: FiniteField>(
    dividend: &'a UnivariatePolynomial<F>,
    divisor: &'a UnivariatePolynomial<F>,
) -> Option<(&'a [F], &'a [F])> {
    // TODO: return a Result instead of panicking.
    assert!(
        !divisor.is_zero(),
        "Divisor must not be zero: {:?}",
        divisor
    );
    if dividend.is_zero() || dividend.degree() < divisor.degree() {
        return None;
    }
    Some((dividend.coefficients(), divisor.coefficients()))
}

/// Long division. `(deg f - deg g + 1) * (deg g + 1)` multiplications, no allocation beyond the
/// two outputs.
pub(crate) fn divide_long<F: FiniteField>(dividend: &[F], divisor: &[F]) -> (Vec<F>, Vec<F>) {
    let divisor_degree = divisor.len() - 1;
    // One inversion for the whole division rather than one division per step.
    let leading_inverse = divisor[divisor_degree].inverse();

    let mut remainder = dividend.to_vec();
    let mut quotient = vec![F::zero(); remainder.len() - divisor_degree];

    // High-order term first. After each step `remainder[exponent + divisor_degree]` is exactly
    // zero, so the next leading coefficient is the next one down.
    for exponent in (0..quotient.len()).rev() {
        let c = remainder[exponent + divisor_degree] * leading_inverse;
        if c.is_zero() {
            continue;
        }
        quotient[exponent] = c;
        for (i, b) in divisor.iter().enumerate() {
            remainder[exponent + i] -= c * *b;
        }
    }

    (quotient, remainder)
}

/// Long division by a monic `divisor` in place: on return `work[..divisor.len() - 1]` is the
/// remainder, and the entries above it are spent. No inverse and no allocation.
pub(crate) fn reduce_monic_in_place<F: FiniteField>(work: &mut [F], divisor: &[F]) {
    debug_assert!(divisor.last().is_some_and(|lead| lead.is_one()));
    let divisor_degree = divisor.len() - 1;
    for exponent in (0..(work.len() + 1).saturating_sub(divisor.len())).rev() {
        let c = work[exponent + divisor_degree];
        if c.is_zero() {
            continue;
        }
        for (slot, value) in work[exponent..].iter_mut().zip(divisor) {
            *slot -= c * *value;
        }
    }
}

/// `dividend mod divisor` for a monic `divisor`, written into `out`, which is `deg divisor` long
/// and zero-filled past the remainder's degree.
///
/// [`div_with_remainder`]'s route on the trimmed dividend, so the same remainder, but long division
/// runs in `work`, reused across calls, rather than in a fresh quotient and remainder (#2561).
pub(crate) fn rem_monic_into<F: FiniteField>(
    dividend: &[F],
    divisor: &[F],
    out: &mut [F],
    work: &mut Vec<F>,
) {
    let len = dividend
        .iter()
        .rposition(|c| !c.is_zero())
        .map_or(0, |i| i + 1);
    let dividend = &dividend[..len];
    if dividend.len() < divisor.len() {
        out[..dividend.len()].copy_from_slice(dividend);
        out[dividend.len()..].fill(F::zero());
        return;
    }
    if newton_is_cheaper::<F>(dividend.len() - divisor.len() + 1, divisor.len()) {
        let (_, remainder) = divide_newton(dividend, divisor, ProductOptions::default());
        out.copy_from_slice(&remainder);
        return;
    }
    work.clear();
    work.extend_from_slice(dividend);
    reduce_monic_in_place(work, divisor);
    out.copy_from_slice(&work[..out.len()]);
}

/// Division by Newton inversion of the reversed divisor, then one product to recover the
/// remainder.
fn divide_newton<F: FiniteField>(
    dividend: &[F],
    divisor: &[F],
    options: ProductOptions,
) -> (Vec<F>, Vec<F>) {
    let q = quotient_newton(dividend, divisor, options);
    let remainder = remainder_of(dividend, divisor, &q, options);
    (q, remainder)
}

/// `f - q*g` for the quotient `q` of `f` by `g`, as `deg g` coefficients, untrimmed for the
/// caller's `new`.
///
/// The remainder has degree below `deg g`, so it survives reduction modulo `x^n - 1` intact for any
/// `n >= deg g`: it is `(f mod (x^n - 1)) - (q g mod (x^n - 1))`, read off a cyclic product of `n`
/// points rather than the `len f` the whole product needs (#2567). Taken where that is cheaper than
/// the linear product's transform, which keeps a long divisor against a short quotient on the
/// blocked product, and where the linear product would take a transform at all.
fn remainder_of<F: FiniteField>(f: &[F], g: &[F], q: &[F], options: ProductOptions) -> Vec<F> {
    let low = g.len() - 1;
    let size = low.next_power_of_two();
    let (short, long) = (q.len().min(g.len()), q.len().max(g.len()));
    let cyclic_is_cheaper = linear_transform_cost::<F>(short, long)
        .is_some_and(|linear| (size * size.trailing_zeros() as usize) as f64 <= linear);
    if let Some(cyclic) = cyclic_is_cheaper
        .then(|| cyclic_products(low, options))
        .flatten()
    {
        let product = cyclic.multiply(q, g);
        let mut remainder = f[..low].to_vec();
        for (i, c) in f.iter().enumerate().skip(size) {
            if i % size < low {
                remainder[i % size] += *c;
            }
        }
        for (slot, c) in remainder.iter_mut().zip(product) {
            *slot -= c;
        }
        return remainder;
    }
    // Only the coefficients below deg g survive; the rest cancel against the dividend.
    let product = multiply_coefficients_with(q, g, options);
    f[..low].iter().zip(product).map(|(a, b)| *a - b).collect()
}

/// Cyclic products on `points.next_power_of_two()` points for the Newton route, `points` of them
/// needed, or `None` to take the truncated linear product: below the transform's crossover, over a
/// field no transform serves, and on a test thread inside `karatsuba_only`.
fn cyclic_products<F: FiniteField>(points: usize, options: ProductOptions) -> Option<Cyclic<F>> {
    if !transforms_allowed() {
        return None;
    }
    let cyclic = Cyclic::for_points(points, options.workers())?;
    count_transform(cyclic.is_multimodular());
    Some(cyclic)
}

/// Coefficients `[p, n)` of a product of linear length at most `n + p - 1`, read off its cyclic
/// product on `N >= n - 1` points, given its low coefficients `known`.
///
/// Coefficient `i < N` is not wrapped onto: what folds onto it is coefficient `i + N >= p + n - 1`,
/// past the product. Only `i = N`, when `n = N + 1`, is itself folded, onto coefficient 0, and is
/// recovered by subtracting the known coefficient 0.
fn unwrapped_high<F: FiniteField>(cyclic: &[F], known: &[F], p: usize, n: usize) -> Vec<F> {
    let size = cyclic.len();
    debug_assert!(size + 1 >= n && p >= 1);
    (p..n)
        .map(|i| {
            if i < size {
                cyclic[i]
            } else {
                cyclic[i - size] - known[i - size]
            }
        })
        .collect()
}

/// The quotient by Newton inversion, with no remainder recovery.
///
/// Reversing `f = qg + r` through `x -> 1/x` and multiplying by `x^deg f` gives
///
/// ```text
///   rev(f) = rev(q) * rev(g) + x^k * rev(r),    k = deg f - deg g + 1
/// ```
///
/// so `rev(q) = rev(f) * rev(g)^-1 mod x^k`, and the remainder term is annihilated by the
/// truncation rather than computed. `rev(g)`'s constant term is `g`'s leading coefficient, which is
/// non-zero for every non-zero `g`, so the inverse always exists — the same quantity long division
/// inverts.
///
/// The inverse is taken only to precision `p = ceil(k/2)`, and the quotient's top half is a Newton
/// step on the quotient itself (Karp and Markstein): with `h = rev(g)^-1 mod x^p` and
/// `q0 = rev(f) h mod x^p`, the error `rev(f) - rev(g) q0` vanishes below `x^p`, and
///
/// ```text
///   rev(q) = q0 + x^p (h * (rev(f) - rev(g) q0) / x^p  mod x^(k - p))
/// ```
///
/// Three products on `k` points, where a last inversion step and a full product cost two on `k`
/// points and one on `2k` (#2567).
fn quotient_newton<F: FiniteField>(
    dividend: &[F],
    divisor: &[F],
    options: ProductOptions,
) -> Vec<F> {
    let k = dividend.len() - divisor.len() + 1;

    // Only the leading `k` coefficients of either operand survive the truncation, which is the
    // whole saving when the divisor is long: the products are on `k` points, not `deg f`.
    let reversed_divisor: Vec<F> = divisor.iter().rev().take(k).copied().collect();
    let reversed_dividend: Vec<F> = dividend.iter().rev().take(k).copied().collect();
    if k == 1 {
        return vec![reversed_dividend[0] * reversed_divisor[0].inverse()];
    }
    let p = k.div_ceil(2);
    let inverse = invert_mod_xk(&reversed_divisor, p, options);

    let mut quotient = match cyclic_products::<F>(k - 1, options) {
        Some(cyclic) => {
            let size = cyclic.size();
            let inverse_values = cyclic.prepare(&inverse);
            // `2p - 1 <= k <= size + 1` points, so at most the top one wraps, onto coefficient 0.
            let mut low = cyclic.product(&cyclic.prepare(&reversed_dividend[..p]), &inverse_values);
            low.truncate(p);
            let top = top_coefficients(&reversed_dividend[..p], &inverse, size, |x| x);
            for (slot, t) in low.iter_mut().zip(top) {
                *slot -= t;
            }
            let product = cyclic.product(&cyclic.prepare(&reversed_divisor), &cyclic.prepare(&low));
            let error = high_error(&reversed_dividend, &product, p, k);
            let mut correction = cyclic.product(&cyclic.prepare(&error), &inverse_values);
            correction.truncate(k - p);
            low.extend(correction);
            low
        }
        None => {
            let mut low = multiply_truncated(&reversed_dividend, &inverse, p, options);
            let product = multiply_truncated(&reversed_divisor, &low, k, options);
            let error: Vec<F> = (p..k).map(|i| reversed_dividend[i] - product[i]).collect();
            low.extend(multiply_truncated(&inverse, &error, k - p, options));
            low
        }
    };
    quotient.reverse();
    quotient
}

/// Coefficients `[p, k)` of `target - product`, with `product` a cyclic product that agrees with
/// `target` below `x^p` (see [`unwrapped_high`]).
fn high_error<F: FiniteField>(target: &[F], product: &[F], p: usize, k: usize) -> Vec<F> {
    unwrapped_high(product, target, p, k)
        .into_iter()
        .zip(&target[p..k])
        .map(|(c, t)| *t - c)
        .collect()
}

/// `1/g mod x^k` by Newton iteration, roughly doubling the precision each step.
///
/// `h <- h - x^p (h * ((g*h - 1) / x^p) mod x^(n - p))` from `h = 1/g(0)`, taking precision `p`
/// to `n <= 2p`. The precisions are `k`, `ceil(k/2)`, ... read from the bottom, so that no step
/// overshoots: a precision one past a power of two would otherwise pay a whole doubling for one
/// coefficient. Each step is two products and the cost telescopes to a constant multiple of
/// `M(k)`.
///
/// Above the transform's crossover both products are cyclic on `N >= n - 1` points (#2567). The
/// first, `g*h`, is known to be 1 below `x^p`, so only `[p, n)` is computed and the wrap lands on
/// the known part (the middle product). The second has `n - 1` points and does not wrap. `h` is
/// transformed once for both.
///
/// # Panics
/// Panics if `k` is zero, or if `g`'s constant term is zero.
fn invert_mod_xk<F: FiniteField>(g: &[F], k: usize, options: ProductOptions) -> Vec<F> {
    assert!(
        k > 0,
        "a power series inverse needs a precision of at least 1"
    );
    assert!(
        !g[0].is_zero(),
        "a power series is invertible only when its constant term is not"
    );

    let mut precisions = Vec::new();
    let mut n = k;
    while n > 1 {
        precisions.push(n);
        n = n.div_ceil(2);
    }
    let mut h = Vec::with_capacity(k);
    h.push(g[0].inverse());
    let one = [F::one()];
    for &n in precisions.iter().rev() {
        let p = h.len();
        let g = &g[..g.len().min(n)];
        let correction = match cyclic_products::<F>(n - 1, options) {
            Some(cyclic) => {
                let h_values = cyclic.prepare(&h);
                let product = cyclic.product(&cyclic.prepare(g), &h_values);
                // The known low part of `g*h` is 1: only its constant term is ever read.
                let error = unwrapped_high(&product, &one, p, n);
                let mut correction = cyclic.product(&cyclic.prepare(&error), &h_values);
                correction.truncate(n - p);
                correction
            }
            None => {
                let product = multiply_truncated(g, &h, n, options);
                multiply_truncated(&h, &product[p..], n - p, options)
            }
        };
        h.extend(correction.into_iter().map(|c| c.neg()));
    }
    h
}

/// Doublings [`invert_mod_xk`] takes to reach precision `k >= 1`: `ceil(log2 k)`.
fn newton_steps(k: usize) -> usize {
    (usize::BITS - (k - 1).leading_zeros()) as usize
}

/// Polynomial products [`invert_mod_xk`] spends on precision `k >= 1`, two per doubling.
pub(crate) fn inversion_products(k: usize) -> usize {
    2 * newton_steps(k)
}

/// `a * b mod x^k`, as a vector of length exactly `k`.
fn multiply_truncated<F: FiniteField>(
    a: &[F],
    b: &[F],
    k: usize,
    options: ProductOptions,
) -> Vec<F> {
    let (a, b) = (&a[..a.len().min(k)], &b[..b.len().min(k)]);
    let mut product = multiply_coefficients_with(a, b, options);
    product.resize(k, F::zero());
    product
}

/// [`div_with_remainder`] forced down the long-division route, so the two can be differentially
/// tested at degrees on both sides of the crossover.
#[doc(hidden)]
pub fn div_with_remainder_long_unstable<F: FiniteField>(
    dividend: &UnivariatePolynomial<F>,
    divisor: &UnivariatePolynomial<F>,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    match reducible(dividend, divisor) {
        None => (UnivariatePolynomial::zero(), dividend.clone()),
        Some((f, g)) => {
            let (q, r) = divide_long(f, g);
            (UnivariatePolynomial::new(&q), UnivariatePolynomial::new(&r))
        }
    }
}

/// [`div_with_remainder`] forced down the Newton route, likewise.
#[doc(hidden)]
pub fn div_with_remainder_newton_unstable<F: FiniteField>(
    dividend: &UnivariatePolynomial<F>,
    divisor: &UnivariatePolynomial<F>,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    match reducible(dividend, divisor) {
        None => (UnivariatePolynomial::zero(), dividend.clone()),
        Some((f, g)) => {
            let (q, r) = divide_newton(f, g, ProductOptions::default());
            (UnivariatePolynomial::new(&q), UnivariatePolynomial::new(&r))
        }
    }
}

/// [`newton_crossover`], reachable from an example binary.
#[doc(hidden)]
pub fn newton_crossover_unstable<F: FiniteField>() -> usize {
    newton_crossover::<F>()
}

/// [`newton_is_cheaper`] with the crossover supplied, so a sweep can report what the shipped
/// constant would have chosen.
#[doc(hidden)]
pub fn newton_is_cheaper_at_unstable(
    quotient_len: usize,
    divisor_len: usize,
    crossover: usize,
) -> bool {
    newton_is_cheaper_at(quotient_len, divisor_len, crossover)
}

/// The shipped rule for `F`, floor included, reachable from an example binary.
///
/// #527 needs this rather than [`newton_is_cheaper_at_unstable`]: that one collapses the floor onto
/// the crossover, which is exactly the thing the floor sweep measures apart from it.
#[doc(hidden)]
pub fn newton_is_cheaper_unstable<F: FiniteField>(quotient_len: usize, divisor_len: usize) -> bool {
    newton_is_cheaper::<F>(quotient_len, divisor_len)
}

/// The shipped floor on the precision, reachable from an example binary.
#[doc(hidden)]
pub fn newton_floor_unstable<F: FiniteField>() -> usize {
    karatsuba_base_case::<F>()
}

#[cfg(test)]
mod tests {
    use crate::poly::univariate::PolynomialParams;
    use proptest::prelude::*;
    use rand::SeedableRng;

    use super::{
        div_with_remainder, div_with_remainder_long_unstable, div_with_remainder_newton_unstable,
        div_with_remainder_with, invert_mod_xk, karatsuba_base_case, multiply_truncated,
        newton_crossover, newton_is_cheaper, newton_is_cheaper_at, newton_is_cheaper_within,
        newton_steps, quotient, PreparedDivisor, KARATSUBA_EXPONENT,
    };
    use crate::ProductOptions;
    use crate::{
        fields::{PrimeFieldElement64, Zp7},
        identities::{One, Zero},
        poly::univariate::{dense_polynomial::DensePolynomial, Polynomial, UnivariatePolynomial},
        FiniteField,
    };

    /// The in-place remainder by a monic divisor is `div_with_remainder`'s, written at `deg g`
    /// coefficients, for dividends carrying high-order zeros and on both sides of the Newton
    /// crossover; and the transform tree's in-place long division agrees with it (#2561).
    #[test]
    fn test_rem_monic_into_agrees_with_div_with_remainder() {
        fn check<F: FiniteField>(dividend_len: usize, divisor_len: usize, seed: u64) {
            let mut rng = rand::prelude::StdRng::seed_from_u64(seed);
            let mut g: Vec<F> = (1..divisor_len).map(|_| F::random(&mut rng)).collect();
            g.push(F::one());
            let mut f: Vec<F> = (0..dividend_len).map(|_| F::random(&mut rng)).collect();
            let expected = div_with_remainder(
                &UnivariatePolynomial::new(&f),
                &UnivariatePolynomial::new(&g),
            )
            .1;
            f.extend([F::zero(); 2]);
            let mut out = vec![F::one(); divisor_len - 1];
            let mut work = Vec::new();
            super::rem_monic_into(&f, &g, &mut out, &mut work);
            assert_eq!(
                UnivariatePolynomial::new(&out),
                expected,
                "{dividend_len} by {divisor_len}"
            );
            if dividend_len >= divisor_len {
                let mut spent = f[..dividend_len].to_vec();
                super::reduce_monic_in_place(&mut spent, &g);
                assert_eq!(
                    spent[..divisor_len - 1],
                    out[..],
                    "{dividend_len} by {divisor_len}"
                );
            }
        }
        type P64m59 = PrimeFieldElement64<18_446_744_073_709_551_557>;
        let c = newton_crossover::<P64m59>();
        for (i, (f, g)) in [(5, 9), (9, 9), (40, 21), (2 * c, c), (4 * c + 2, 2 * c + 1)]
            .into_iter()
            .enumerate()
        {
            check::<P64m59>(f, g, 2561 + i as u64);
        }
        check::<Zp7>(30, 4, 2570);
    }

    /// Division on 1, 2, 4 and 8 workers gives the serial quotient and remainder (#2550): on the
    /// Newton route, whose products reach the in-field transform over Goldilocks and BabyBear and
    /// the multi-modular one over `2^64 - 59`, and on long division below the crossover.
    #[test]
    fn test_division_with_workers_agrees_with_serial() {
        fn check<F: FiniteField>(dividend_len: usize, divisor_len: usize, seed: u64) {
            let mut rng = rand::prelude::StdRng::seed_from_u64(seed);
            let mut draw = |len: usize| {
                let mut c: Vec<F> = (0..len).map(|_| F::random(&mut rng)).collect();
                c[len - 1] = F::one();
                UnivariatePolynomial::new(&c)
            };
            let (f, g) = (draw(dividend_len), draw(divisor_len));
            let serial = div_with_remainder(&f, &g);
            for workers in [1, 2, 4, 8] {
                let options = crate::fft::ProductOptions::default().with_workers(workers);
                assert!(
                    div_with_remainder_with(&f, &g, options) == serial,
                    "{dividend_len} / {divisor_len}, {workers} workers"
                );
            }
        }
        check::<crate::fields::Zp18446744069414584321>(1 << 15, 1 << 14, 2_558);
        check::<crate::fields::BabyBear>(1 << 16, 1 << 15, 2_559);
        check::<crate::fields::Zp18446744073709551557>(1 << 14, 1 << 13, 2_560);
        check::<crate::fields::Zp18446744069414584321>(300, 100, 2_561);
    }

    #[test]
    #[should_panic]
    fn divide_by_zero_should_panic() {
        type F = PrimeFieldElement64<541>;
        type P = DensePolynomial<F>;
        let p = P::try_from("x^2 + 1").unwrap();
        let (_q, _r) = div_with_remainder(&p, &P::zero());
    }

    proptest! {
        #[test]
        // Dividing by 1 should return the dividend with remainder zero.
        fn test_divide_by_1(
            p in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<DensePolynomial<Zp7>>))) {
            let one = DensePolynomial::<Zp7>::one();
            let (q, r) = div_with_remainder(&p, &one);
            assert_eq!(q, p);
            assert_eq!(r, DensePolynomial::<Zp7>::zero());
        }
    }

    #[test]
    // For f = g*q + r, if deg(f) < deg(g), then q = 0 and r = f.
    fn test_divide_quotient_is_zero() {
        type F = PrimeFieldElement64<7>;
        let zero = UnivariatePolynomial::zero();

        // 1 + x
        let dividend = UnivariatePolynomial::new(&[F::one(), F::one()]);

        // x^2
        let divisor = UnivariatePolynomial::new(&[F::zero(), F::zero(), F::one()]);
        let (quotient, remainder) = div_with_remainder(&dividend, &divisor);
        assert_eq!(quotient, zero);
        assert_eq!(remainder, dividend);
    }

    /// For f = g*q + r with deg(f) >= deg(g), the quotient has degree deg(f) - deg(g).
    #[test]
    fn test_degree_of_quotient() {
        type F = Zp7;
        type P = DensePolynomial<F>;

        let dividend = P::new(&[F::new(1), F::new(2), F::new(3), F::new(4), F::new(5)]);
        for divisor in [
            P::new(&[F::new(3)]),                       // degree 0
            P::new(&[F::new(1), F::new(1)]),            // degree 1
            P::new(&[F::new(2), F::new(0), F::new(6)]), // degree 2
        ] {
            let (quotient, remainder) = div_with_remainder(&dividend, &divisor);
            assert_eq!(
                quotient.degree(),
                dividend.degree() - divisor.degree(),
                "divisor {:?}",
                divisor
            );
            // The remainder's degree stays strictly below the divisor's, unless it is zero.
            if !remainder.is_zero() {
                assert!(remainder.degree() < divisor.degree() || divisor.degree() == 0);
            }
            assert_eq!(&(&quotient * &divisor) + &remainder, dividend);
        }
    }

    /// Division at a degree the cubic implementation could not reach.
    ///
    /// The regression guard for the cost of this function, and the closest practical one: the
    /// quantity that changed is the number of field multiplications, which nothing here can
    /// count, and a wall-clock assertion in the test suite would be flaky. What makes this a
    /// guard is the size. Long division of degree 2d by degree d is `d^2` multiplications; the
    /// implementation this replaced was `d^3 / 2`, which at d = 3000 is 1.35e10 and does not
    /// finish in a test run. The measured exponent column of
    /// `cargo run --release --example univariate_scaling` is the direct evidence.
    #[test]
    fn test_division_at_a_degree_the_cubic_implementation_could_not_reach() {
        type F = Zp7;
        type P = DensePolynomial<F>;
        let mut rng = rand::rngs::StdRng::seed_from_u64(20261105);

        let divisor = P::rand(3_000, &mut rng);
        let dividend = P::rand(6_000, &mut rng);
        let (quotient, remainder) = div_with_remainder(&dividend, &divisor);

        assert_eq!(quotient.degree(), 3_000);
        assert!(remainder.is_zero() || remainder.degree() < divisor.degree());
        assert_eq!(&(&quotient * &divisor) + &remainder, dividend);
    }

    /// The two routes, named so a failure says which one disagreed.
    fn assert_routes_agree<F: FiniteField>(
        dividend: &UnivariatePolynomial<F>,
        divisor: &UnivariatePolynomial<F>,
        what: &str,
    ) {
        let long = div_with_remainder_long_unstable(dividend, divisor);
        let newton = div_with_remainder_newton_unstable(dividend, divisor);
        assert_eq!(long.0, newton.0, "quotient disagrees: {}", what);
        assert_eq!(long.1, newton.1, "remainder disagrees: {}", what);
        // Ground truth, so that agreement on a shared mistake cannot pass.
        assert_eq!(
            &(&newton.0 * divisor) + &newton.1,
            *dividend,
            "f = qg + r fails: {}",
            what
        );
        if !newton.1.is_zero() && divisor.degree() > 0 {
            assert!(
                newton.1.degree() < divisor.degree(),
                "remainder too big: {}",
                what
            );
        }
        // And the dispatcher agrees with whichever route it picked.
        assert_eq!(
            div_with_remainder(dividend, divisor),
            long,
            "dispatch: {}",
            what
        );
        assert_eq!(dividend / divisor, long.0, "`/` disagrees: {}", what);
    }

    /// Newton inversion satisfies `g*h = 1 mod x^k` at every precision, including `k = 1`.
    // A prepared divisor reduces every dividend in its precision exactly as `%` does.
    #[test]
    fn test_prepared_divisor_agrees_with_rem() {
        use rand::{rngs::StdRng, SeedableRng};
        type W = crate::fields::Zp2147483647;
        let mut rng = StdRng::seed_from_u64(806);
        for degree in [1usize, 5, 64, 300] {
            let mut g: Vec<W> = (0..degree).map(|_| W::random(&mut rng)).collect();
            g.push(W::random(&mut rng) + W::one());
            let g = UnivariatePolynomial::new(&g);
            let prepared = PreparedDivisor::new(&g, degree);
            for len in [0, 1, degree, degree + 1, 2 * degree] {
                let f: Vec<W> = (0..len).map(|_| W::random(&mut rng)).collect();
                let f = UnivariatePolynomial::new(&f);
                assert_eq!(prepared.rem(&f), &f % &g, "degree {degree}, len {len}");
            }
        }
    }

    #[test]
    fn test_invert_mod_xk_is_the_inverse_to_its_precision() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9300);
        for length in 1..=20usize {
            // A unit of the power series ring: anything with a non-zero constant term.
            let mut g: Vec<F> = (0..length).map(|_| F::random(&mut rng)).collect();
            if g[0].is_zero() {
                g[0] = F::one();
            }
            for k in 1..=24usize {
                let h = invert_mod_xk(&g, k, ProductOptions::default());
                assert_eq!(h.len(), k, "precision, length {} k {}", length, k);
                let product = multiply_truncated(&g, &h, k, ProductOptions::default());
                let mut expected = vec![F::zero(); k];
                expected[0] = F::one();
                assert_eq!(product, expected, "length {} k {}", length, k);
            }
        }
    }

    /// A random polynomial of exactly `len` coefficients, so degree `len - 1`.
    fn exact<F: FiniteField>(len: usize, rng: &mut rand::rngs::StdRng) -> UnivariatePolynomial<F> {
        let mut c: Vec<F> = (0..len).map(|_| F::random(rng)).collect();
        if c[len - 1].is_zero() {
            c[len - 1] = F::one();
        }
        UnivariatePolynomial::new(&c)
    }

    /// Division by the cyclic Newton route (#2567) on quotients of `N - 1`, `N` and `N + 1`
    /// coefficients for cyclic size `N`, against divisors as long as the quotient, a third of it and
    /// twice it, on 1 and 3 workers. The dividend is built as `q g + r`, so the answer is known
    /// without long division at these sizes, and the route is shown to be taken wherever the
    /// dispatcher chooses Newton.
    fn cyclic_route_recovers<F: FiniteField>(size: usize, seed: u64) {
        use crate::poly::univariate::product::{multimodular_products, transform_products};
        let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
        let mut newton_cases = 0;
        let cyclic = crate::fft::cyclic::Cyclic::<F>::past_crossover(size, 1).is_some();
        for k in [size - 1, size, size + 1] {
            for m in [k, k / 3 + 2, 2 * k + 5] {
                let (q, g) = (exact::<F>(k, &mut rng), exact::<F>(m, &mut rng));
                let r = exact::<F>(m - 1, &mut rng);
                let f = &(&q * &g) + &r;
                let (transforms, multimodular) = (transform_products(), multimodular_products());
                for workers in [1, 3] {
                    let options = ProductOptions::default().with_workers(workers);
                    let got = div_with_remainder_with(&f, &g, options);
                    assert!(
                        got == (q.clone(), r.clone()),
                        "k {k}, m {m}, {workers} workers"
                    );
                }
                assert_eq!(quotient(&f, &g), q, "quotient alone, k {k}, m {m}");
                if !newton_is_cheaper::<F>(k, m) || !cyclic {
                    continue;
                }
                newton_cases += 1;
                assert!(
                    transform_products() > transforms,
                    "k {k}, m {m}: no transform"
                );
                if F::transform_root_of_unity(size.trailing_zeros()).is_none() {
                    assert!(
                        multimodular_products() > multimodular,
                        "k {k}, m {m}: no CRT"
                    );
                }
            }
        }
        assert!(
            !cyclic || newton_cases >= 3,
            "{newton_cases} shapes at {size} took Newton"
        );
    }

    #[test]
    fn test_the_cyclic_newton_route_recovers_the_quotient_and_remainder() {
        use crate::fft::fft_multiplication_crossover;
        use crate::fields::{KoalaBear, Zp18446744069414584321 as Goldilocks};
        let at = |c: u32| (c as usize).next_power_of_two();
        let c = at(fft_multiplication_crossover::<Goldilocks>());
        cyclic_route_recovers::<Goldilocks>(c, 1);
        cyclic_route_recovers::<Goldilocks>(4 * c, 2);
        cyclic_route_recovers::<KoalaBear>(2 * at(fft_multiplication_crossover::<KoalaBear>()), 3);
        // Two-adicity 2: the auxiliary primes serve it, from their own crossover.
        cyclic_route_recovers::<crate::fields::Zp18446744073709551557>(4096, 4);
        // Two-adicity 9: in the field at 512 points, the linear product at 1024, where neither
        // cyclic route serves unless the 31-bit primes run (#2578), and the auxiliary primes at
        // 4096.
        type Short = PrimeFieldElement64<7681>;
        let small = crate::fft::multimodular::small_primes_are_packed();
        for (size, seed, cyclic) in [(512, 5, true), (1024, 6, small), (4096, 7, true)] {
            let route = crate::fft::cyclic::Cyclic::<Short>::past_crossover(size, 1);
            assert_eq!(route.is_some(), cyclic, "{size}");
            cyclic_route_recovers::<Short>(size, seed);
        }
    }

    /// The cyclic route agrees with long division and with the linear products alone
    /// (`karatsuba_only`, which also keeps the cyclic products off), either side of the
    /// transform's crossover.
    #[test]
    fn test_the_cyclic_newton_route_agrees_with_long_division_and_the_linear_route() {
        use crate::fft::fft_multiplication_crossover;
        use crate::fields::Zp18446744069414584321 as Goldilocks;
        use crate::poly::univariate::product::{karatsuba_only, transform_products};
        let c = fft_multiplication_crossover::<Goldilocks>() as usize;
        let mut rng = rand::rngs::StdRng::seed_from_u64(2_567);
        for (k, m) in [
            (c - 1, c),
            (c, c + 1),
            (c + 1, c - 3),
            (2 * c + 1, c),
            (c + 1, 3 * c),
        ] {
            let (f, g) = (exact::<Goldilocks>(k + m - 1, &mut rng), exact(m, &mut rng));
            assert_routes_agree(&f, &g, &format!("k {k}, m {m}"));
            let before = transform_products();
            let linear = karatsuba_only(|| div_with_remainder_newton_unstable(&f, &g));
            assert_eq!(transform_products(), before, "the control took a transform");
            assert_eq!(
                div_with_remainder_newton_unstable(&f, &g),
                linear,
                "k {k}, m {m}"
            );
        }
    }

    /// The inverse holds to precisions either side of the powers of two the cyclic products use,
    /// in the field and through the auxiliary primes.
    #[test]
    fn test_invert_mod_xk_is_the_inverse_across_the_cyclic_sizes() {
        fn check<F: FiniteField>(size: usize, seed: u64) {
            let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
            let g = exact::<F>(3 * size, &mut rng);
            let mut g = g.coefficients().to_vec();
            g[0] = F::one();
            for k in [size - 1, size, size + 1, 2 * size + 1] {
                let h = invert_mod_xk(&g, k, ProductOptions::default().with_workers(2));
                assert_eq!(h.len(), k);
                let product = multiply_truncated(&g, &h, k, ProductOptions::default());
                assert!(
                    product[0].is_one() && product[1..].iter().all(Zero::is_zero),
                    "k {k}"
                );
            }
        }
        let c = crate::fft::fft_multiplication_crossover::<crate::fields::Zp18446744069414584321>();
        check::<crate::fields::Zp18446744069414584321>(c as usize, 8);
        check::<crate::fields::Zp18446744073709551557>(4096, 9);
    }

    /// The doubling count is `ceil(log2 k)`, and the iteration lands exactly on `k`.
    #[test]
    fn test_newton_steps_is_the_ceiling_log() {
        for (k, steps) in [
            (1, 0),
            (2, 1),
            (3, 2),
            (4, 2),
            (5, 3),
            (1024, 10),
            (1025, 11),
        ] {
            assert_eq!(newton_steps(k), steps, "k = {k}");
            let reached = (0..steps).fold(1usize, |precision, _| (2 * precision).min(k));
            assert_eq!(reached, k, "k = {k}");
        }
    }

    /// A power series with a zero constant term is rejected deliberately, not silently inverted.
    #[test]
    #[should_panic(expected = "invertible only when its constant term is not")]
    fn test_invert_mod_xk_rejects_a_non_unit() {
        type F = Zp7;
        let _h = invert_mod_xk(&[F::zero(), F::one()], 4, ProductOptions::default());
    }

    /// The Newton route reproduces long division exactly on the degenerate shapes: a dividend of
    /// lower degree than the divisor, a constant divisor, a non-monic divisor, and a zero dividend.
    #[test]
    fn test_the_routes_agree_on_the_degenerate_shapes() {
        type F = Zp7;
        type P = DensePolynomial<F>;

        let f = P::new(&[F::new(1), F::new(2), F::new(3), F::new(4), F::new(5)]);

        // deg(f) < deg(g): the quotient is zero and the dividend is the remainder.
        let bigger = P::new(&[F::new(1); 9]);
        assert_routes_agree(&f, &bigger, "deg(f) < deg(g)");

        // A constant divisor, monic and not. k = deg(f) + 1 here, so the inversion runs to full
        // precision against a single-coefficient series.
        assert_routes_agree(&f, &P::one(), "divisor 1");
        assert_routes_agree(&f, &P::new(&[F::new(5)]), "constant non-monic divisor");

        // Non-monic of positive degree: `rev(g)`'s constant term is the leading coefficient, which
        // is the quantity long division inverts, so the two must agree without a special case.
        assert_routes_agree(
            &f,
            &P::new(&[F::new(1), F::new(1), F::new(3)]),
            "non-monic divisor",
        );

        // Equal degrees, so k = 1 and the inversion does not iterate at all.
        assert_routes_agree(
            &f,
            &P::new(&[F::new(6), F::new(1), F::new(2), F::new(3), F::new(4)]),
            "k = 1",
        );

        // A zero dividend.
        assert_routes_agree(&P::zero(), &f, "zero dividend");

        // A divisor with a zero constant term, which is a unit nowhere but is divided by fine.
        assert_routes_agree(
            &f,
            &P::new(&[F::zero(), F::zero(), F::new(2)]),
            "divisor x^2 * 2",
        );
    }

    /// A zero divisor panics identically on both routes and on the quotient-only path.
    #[test]
    fn test_a_zero_divisor_panics_on_every_route() {
        type F = PrimeFieldElement64<541>;
        type P = DensePolynomial<F>;
        let f = P::try_from("x^2 + 1").unwrap();
        for (route, call) in [
            (
                "dispatch",
                Box::new(|| {
                    div_with_remainder(&f, &P::zero());
                }) as Box<dyn Fn()>,
            ),
            (
                "long",
                Box::new(|| {
                    div_with_remainder_long_unstable(&f, &P::zero());
                }),
            ),
            (
                "newton",
                Box::new(|| {
                    div_with_remainder_newton_unstable(&f, &P::zero());
                }),
            ),
            (
                "quotient",
                Box::new(|| {
                    quotient(&f, &P::zero());
                }),
            ),
        ] {
            let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(call));
            assert!(
                panicked.is_err(),
                "{} did not panic on a zero divisor",
                route
            );
        }
    }

    /// Both routes agree over a narrow 31-bit field, at every degree pair up to 24.
    #[test]
    fn test_the_routes_agree_over_a_narrow_field() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9301);
        for n in 0..24u64 {
            for m in 0..=n {
                let dividend = UnivariatePolynomial::<F>::rand(n, &mut rng);
                let divisor = UnivariatePolynomial::<F>::rand(m, &mut rng);
                if divisor.is_zero() {
                    continue;
                }
                assert_routes_agree(&dividend, &divisor, &format!("n {} m {}", n, m));
            }
        }
    }

    /// Both routes agree over a 64-bit field.
    #[test]
    fn test_the_routes_agree_over_goldilocks() {
        type F = PrimeFieldElement64<18_446_744_069_414_584_321>;
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9302);
        for n in 0..24u64 {
            let dividend = UnivariatePolynomial::<F>::rand(n, &mut rng);
            let divisor = UnivariatePolynomial::<F>::rand(n / 2, &mut rng);
            if divisor.is_zero() {
                continue;
            }
            assert_routes_agree(&dividend, &divisor, &format!("n {}", n));
        }
    }

    /// Both routes agree over the wide BN254 scalar field, where the element is 32 bytes and the
    /// crossover is lowest.
    #[test]
    fn test_the_routes_agree_over_bn254() {
        use crate::fields::Bn254Fr;
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9303);
        for n in 0..24u64 {
            let dividend = UnivariatePolynomial::<Bn254Fr>::rand(n, &mut rng);
            let divisor = UnivariatePolynomial::<Bn254Fr>::rand(n / 3, &mut rng);
            if divisor.is_zero() {
                continue;
            }
            assert_routes_agree(&dividend, &divisor, &format!("n {}", n));
        }
    }

    /// Exhaustive over GF(7): every pair of polynomials of degree at most 3, both routes.
    #[test]
    fn test_the_routes_agree_exhaustively_over_gf7() {
        const Q: u64 = 7;
        let all: Vec<DensePolynomial<Zp7>> = (0..Q.pow(4))
            .map(|code| {
                let c: Vec<Zp7> = (0..4).map(|i| Zp7::new(code / Q.pow(i) % Q)).collect();
                DensePolynomial::new(&c)
            })
            .collect();
        for dividend in &all {
            for divisor in &all {
                if divisor.is_zero() {
                    continue;
                }
                assert_routes_agree(dividend, divisor, "exhaustive gf7");
            }
        }
    }

    /// The dispatcher agrees with long division on both sides of the crossover, so the shipped
    /// constant cannot silently select a wrong route. The degrees are chosen from the crossover
    /// rather than hard-coded, so this keeps testing both sides if the constant is re-measured.
    #[test]
    fn test_the_dispatcher_agrees_either_side_of_the_crossover() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let crossover = newton_crossover::<F>();
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9304);
        // Balanced, so the crossover rule reduces to `min = max > crossover`.
        for degree in [crossover / 2, crossover - 1, crossover + 1, 2 * crossover] {
            let dividend = UnivariatePolynomial::<F>::rand(2 * degree as u64, &mut rng);
            let divisor = UnivariatePolynomial::<F>::rand(degree as u64, &mut rng);
            let chose_newton = newton_is_cheaper::<F>(degree + 1, degree + 1);
            assert_eq!(
                chose_newton,
                degree + 1 > crossover,
                "the balanced rule is not the crossover at degree {}",
                degree
            );
            assert_routes_agree(&dividend, &divisor, &format!("degree {}", degree));
        }
    }

    /// The crossover rule is exactly the measured constant on a balanced division.
    #[test]
    fn test_the_balanced_crossover_is_the_constant() {
        for crossover in [4usize, 16, 96, 384, 512, 1000] {
            assert!(
                !newton_is_cheaper_at(crossover, crossover, crossover),
                "crossover {} should be long division at the constant itself",
                crossover
            );
            assert!(
                newton_is_cheaper_at(crossover + 1, crossover + 1, crossover),
                "crossover {} should be Newton one above it",
                crossover
            );
        }
    }

    /// A long quotient against a short divisor stays on long division — dividing degree 10^6 by
    /// degree 250 is 2.5e8 multiplications long-hand and `M(10^6)` by Newton — while a short
    /// quotient against a long divisor takes Newton, which is the case a `min(k, m)` rule got
    /// wrong and the measurement caught.
    #[test]
    fn test_the_rule_is_asymmetric_in_the_quotient_and_the_divisor() {
        let crossover = 1024;
        // A long quotient against a short divisor: long division, by three orders of magnitude.
        assert!(!newton_is_cheaper_at(1_000_000, 251, crossover));
        assert!(!newton_is_cheaper_at(65_536, 1024, crossover));
        // The same lengths the other way round: Newton, measured at 3.6x on this workstation.
        assert!(newton_is_cheaper_at(1025, 65_536, crossover));
        // Balanced and above the crossover: Newton.
        assert!(newton_is_cheaper_at(4096, 4096, crossover));
        // Balanced and below it: long division.
        assert!(!newton_is_cheaper_at(512, 512, crossover));
    }

    /// The floor on the quotient length is what refuses a tiny precision against a huge divisor,
    /// where the inequality alone would say Newton and the un-amortized fixed cost says otherwise.
    #[test]
    fn test_the_floor_on_the_precision_refuses_a_tiny_quotient() {
        const E: f64 = KARATSUBA_EXPONENT;
        let crossover = 1024;
        // The inequality on its own is satisfied here...
        let c = (crossover as f64).powf(2.0 - E);
        assert!((1_000_000.0_f64) > c * (2.0_f64).powf(E - 1.0));
        // ...and the floor is what declines it anyway.
        assert!(!newton_is_cheaper_at(2, 1_000_000, crossover));
        assert!(!newton_is_cheaper_at(crossover, usize::MAX / 2, crossover));
        // One above the floor, the inequality decides again.
        assert!(newton_is_cheaper_at(
            crossover + 1,
            usize::MAX / 2,
            crossover
        ));
    }

    /// `/` is the quotient of `div_with_remainder` on both routes, which is what makes skipping
    /// the Newton remainder recovery safe rather than merely cheaper.
    #[test]
    fn test_the_quotient_only_path_matches_the_full_division() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let crossover = newton_crossover::<F>();
        let mut rng = rand::rngs::StdRng::seed_from_u64(0x1_9305);
        for degree in [1usize, 7, crossover - 1, crossover + 1] {
            let dividend = UnivariatePolynomial::<F>::rand(2 * degree as u64, &mut rng);
            let divisor = UnivariatePolynomial::<F>::rand(degree as u64, &mut rng);
            assert_eq!(
                quotient(&dividend, &divisor),
                div_with_remainder(&dividend, &divisor).0,
                "degree {}",
                degree
            );
        }
        // And on the shapes with no quotient at all.
        let f = UnivariatePolynomial::<F>::rand(3, &mut rng);
        let g = UnivariatePolynomial::<F>::rand(9, &mut rng);
        assert_eq!(quotient(&f, &g), UnivariatePolynomial::zero());
    }

    proptest! {
        /// Over GF(7), the Newton route is long division's quotient and remainder exactly.
        #[test]
        fn proptest_the_routes_agree_over_gf7(
            p in ((0..=60usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<DensePolynomial<Zp7>>)),
            q in ((0..=60usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<DensePolynomial<Zp7>>)),
        ) {
            if q.is_zero() {
                return Ok(());
            }
            prop_assert_eq!(
                div_with_remainder_newton_unstable(&p, &q),
                div_with_remainder_long_unstable(&p, &q)
            );
        }

        /// The same over a 31-bit field, where the coefficients are not almost all small.
        #[test]
        fn proptest_the_routes_agree_over_mersenne31(seed: u64, n in 0u64..60, m in 0u64..60) {
            type F = PrimeFieldElement64<2_147_483_647>;
            let mut rng = rand::rngs::StdRng::seed_from_u64(seed);
            let dividend = UnivariatePolynomial::<F>::rand(n, &mut rng);
            let divisor = UnivariatePolynomial::<F>::rand(m, &mut rng);
            if divisor.is_zero() {
                return Ok(());
            }
            prop_assert_eq!(
                div_with_remainder_newton_unstable(&dividend, &divisor),
                div_with_remainder_long_unstable(&dividend, &divisor)
            );
        }
    }

    proptest! {
        #[test]
        fn test_recover_dividend(
            p in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<DensePolynomial<Zp7>>)),
            q in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<DensePolynomial<Zp7>>)),
        ) {
            if q.is_zero() {
                return Ok(())
            }
            let (quotient, remainder) = div_with_remainder(&p, &q);
            let recovered = (quotient * q) + remainder;
            prop_assert_eq!(p, recovered)
        }
    }

    /// The floor admits every length #527 measured a win at and excludes every loss.
    ///
    /// The pairs are the measured boundary per element width — long division's last win and
    /// Newton's first win by more than 10%, sweeping `k` down at `m = 65536`. Before #527 the floor
    /// was the balanced crossover, which excluded all four win columns: 16x to 32x too high.
    #[test]
    fn test_the_floor_admits_what_527_measured() {
        const M: usize = 1 << 16;
        // (floor for the width, last measured loss, first measured win by >10%)
        for (floor, loss, win) in [(48usize, 32usize, 64usize), (16, 16, 32), (4, 4, 8)] {
            // `m` is far above the inequality's threshold at every `k` here, so the floor is what
            // decides these rows and the crossover passed in does not matter.
            assert!(
                !newton_is_cheaper_within(loss, M, 1024, floor),
                "the floor {} admits k = {}, which measured a loss",
                floor,
                loss
            );
            assert!(
                newton_is_cheaper_within(win, M, 1024, floor),
                "the floor {} excludes k = {}, which measured a win",
                floor,
                win
            );
        }
    }

    /// The shipped rule now takes Newton across the band #527 found it was forgoing.
    #[test]
    fn test_the_shipped_rule_no_longer_forgoes_the_measured_band() {
        type Narrow = PrimeFieldElement64<2_147_483_647>;
        const M: usize = 1 << 16;
        // An 8-byte element: #527 measured Newton 1.2x-3.7x faster from k = 32 up, and the old
        // floor of 256 refused all of it.
        for k in [32usize, 64, 128, 256] {
            assert!(
                newton_is_cheaper::<Narrow>(k, M),
                "the rule still forgoes k = {} against m = {}",
                k,
                M
            );
        }
        // And still refuses at and below the floor, where the measurement says long division wins.
        let floor = karatsuba_base_case::<Narrow>();
        assert!(!newton_is_cheaper::<Narrow>(floor, M));
        assert!(!newton_is_cheaper::<Narrow>(floor / 2, M));
    }

    /// The balanced case still turns on the crossover, not on the floor.
    ///
    /// Before #527 the two were the same constant and this was automatic; now they differ by 16x,
    /// so the balanced case needs its own integral guard and this pins it.
    #[test]
    fn test_the_balanced_case_still_follows_the_crossover_not_the_floor() {
        type Narrow = PrimeFieldElement64<2_147_483_647>;
        let crossover = newton_crossover::<Narrow>();
        let floor = karatsuba_base_case::<Narrow>();
        assert!(
            floor < crossover,
            "the floor and the crossover should differ after #527"
        );
        assert!(!newton_is_cheaper::<Narrow>(crossover, crossover));
        assert!(newton_is_cheaper::<Narrow>(crossover + 1, crossover + 1));
        // Balanced above the floor but below the crossover: long division, which is the measured
        // balanced result and not what the floor alone would have said.
        assert!(!newton_is_cheaper::<Narrow>(floor + 1, floor + 1));
    }
}
