//! `gcd` dispatches on the smaller operand's degree: classical Euclid below a width-indexed
//! crossover, half-GCD above it (`docs/research/fast-univariate.md` §4.5 has the sweep).

use crate::{
    poly::univariate::{
        karatsuba::karatsuba_base_case,
        product::{sums_of_products_in, ProductCache},
    },
    FiniteField, Polynomial, UnivariatePolynomial,
};

/// Smallest degree at which `gcd` takes half-GCD, by element width: at most 4 bytes, 5 to 8, and
/// wider. On aarch64, #2560 re-swept it after #2549 made half-GCD 1.3–1.5× faster; other targets
/// keep #194's values until the bench host re-reads the sweep
/// (`docs/research/2560-half-gcd-resweep.md`).
#[cfg(target_arch = "aarch64")]
const HALF_GCD_CROSSOVER: [u32; 3] = [1024, 2048, 1024];
#[cfg(not(target_arch = "aarch64"))]
const HALF_GCD_CROSSOVER: [u32; 3] = [6144, 3072, 1536];

/// The degree of the smaller operand from which `gcd` takes half-GCD for `F`.
///
/// Tiered by element width like `karatsuba_base_case`, and for the same reason: half-GCD wins by
/// trading multiplications for Karatsuba products, which pay off sooner the dearer one
/// multiplication is.
pub(crate) fn half_gcd_crossover<F: FiniteField>() -> u32 {
    tier::<F, _>(HALF_GCD_CROSSOVER)
}

/// The monic greatest common divisor of two polynomials: classical Euclid, or half-GCD once the
/// smaller operand reaches a width-indexed crossover (on x86-64, degree 6144, 3072 or 1536 for
/// 4-byte, 8-byte or wider elements; on aarch64, 1024, 2048 or 1024).
pub fn gcd<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    let smaller = signed_degree(a).min(signed_degree(b));
    if smaller >= i64::from(half_gcd_crossover::<F>()) {
        gcd_half_unstable(a, b)
    } else {
        gcd_classical_unstable(a, b)
    }
}

/// The monic GCD by classical Euclid at every degree; [`gcd`]'s route below the crossover.
pub fn gcd_classical_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    // Two buffers for the whole sequence, as half-GCD's base case steps (#2565).
    let mut f = stripped(a);
    let mut g = stripped(b);
    euclid_in_place(&mut f, &mut g, 0, &mut [], None);

    // "The" GCD is chosen to be monic (i.e. the leading coefficient is 1).
    if let Some(&leading) = f.last() {
        if !leading.is_one() {
            let scale = leading.inverse();
            for coefficient in &mut f {
                *coefficient *= scale;
            }
        }
    }
    UnivariatePolynomial::from_coefficients(f)
}

/// The monic least common multiple of two polynomials, or zero if either is zero.
///
/// `a * b / gcd(a, b)`, dividing before the normalization so that the product is formed once.
pub fn lcm<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    // gcd(0, b) is b, so the quotient below would be well defined and equal to zero — but only
    // when b is nonzero too, and gcd(0, 0) is the zero polynomial the division would panic on.
    if a.is_zero() || b.is_zero() {
        return UnivariatePolynomial::zero();
    }

    make_monic(&(&(a * b) / &gcd(a, b)))
}

/// The Euclidean remainder sequence on `(a, b)`, halted at the first remainder of degree below
/// `degree_bound`: the pair `(v, r)` with `r = u*a + v*b` for some `u` and `deg(r) <
/// degree_bound`.
///
/// `a` is expected to have degree at least `degree_bound`, so that the sequence takes at least one
/// step and `v` is nonzero. The Bézout cofactor `u` of `a` is not computed, because the consumers
/// of the halted form do not read it; [`xgcd`] carries it, or recovers it with one division.
///
/// A zero remainder ends the sequence early — `b` divides `a`, and there is nothing of lower
/// degree to reach — so a zero `r` is a possible answer and callers must handle it.
///
/// Reed-Solomon decoding solves the key equation `Λ(x)S(x) ≡ Ω(x) mod x^{2t}` by running this on
/// `(x^{2t}, S(x))` with `degree_bound = t`, which yields `Ω` as the remainder and `Λ` as the
/// cofactor. Rational reconstruction and Padé approximation want the same primitive.
///
/// Classical Euclid, or half-GCD's transition matrix once `min(deg a, deg b) - degree_bound`
/// reaches a width-indexed crossover (on x86-64, 512, 768 or 256 for 4-byte, 8-byte or wider
/// elements; on aarch64, 384, 512 or 192); both return the same pair.
pub fn partial_bezout<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    if spans(a, b, degree_bound, partial_bezout_half_crossover::<F>()) {
        partial_bezout_half_unstable(a, b, degree_bound)
    } else {
        partial_bezout_classical_unstable(a, b, degree_bound)
    }
}

/// [`partial_bezout`] by classical Euclid at every size; its route below the crossover.
pub fn partial_bezout_classical_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    let (_, current) = bezout_rows(a, b, degree_bound);
    (current.cofactor, current.remainder)
}

/// [`partial_bezout`] by half-GCD at every size: the halted pair is `M * (a, b)`, so its
/// cofactor of `b` is the matrix's bottom-right entry.
pub fn partial_bezout_half_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    partial_bezout_half_with_base_case(a, b, degree_bound, half_gcd_base_case::<F>())
}

pub(crate) fn partial_bezout_half_with_base_case<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
    base_case: i64,
) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
    let budget = signed_degree(a) - i64::from(degree_bound);
    let Reduced { matrix, d, .. } = reduce(a, b, budget, base_case.max(1), true);
    let [_, [_, cofactor]] = matrix.expect("the matrix was asked for").rows;
    (cofactor, d)
}

/// The span, in degrees, from which [`partial_bezout`] takes half-GCD, by element width: at
/// most 4 bytes, 5 to 8, and wider. Far below `gcd`'s, because the classical route this replaces
/// carries a cofactor row through every step. `docs/research/certified-wiedemann.md`
/// § Reconstruction has the sweep; on aarch64, `docs/research/2560-half-gcd-resweep.md` has the
/// re-read after #2549, and `docs/research/2565-classical-euclid-buffers.md` the one after the
/// classical route moved into reused buffers too (#2565), which raised the narrow tiers again.
#[cfg(target_arch = "aarch64")]
const PARTIAL_BEZOUT_HALF_CROSSOVER: [u32; 3] = [384, 512, 192];
#[cfg(not(target_arch = "aarch64"))]
const PARTIAL_BEZOUT_HALF_CROSSOVER: [u32; 3] = [512, 768, 256];
/// As [`PARTIAL_BEZOUT_HALF_CROSSOVER`], for [`xgcd`]. On aarch64 below 256 the classical route and
/// half-GCD's base case are the same in-place kernel and tie (#2565), so 64 stands.
#[cfg(target_arch = "aarch64")]
const XGCD_HALF_CROSSOVER: [u32; 3] = [64, 64, 64];
#[cfg(not(target_arch = "aarch64"))]
const XGCD_HALF_CROSSOVER: [u32; 3] = [384, 256, 192];

/// The entry of a width-tiered crossover table for `F`, tiered as [`half_gcd_crossover`] is.
fn tier<F: FiniteField, T: Copy>(table: [T; 3]) -> T {
    match std::mem::size_of::<F>() {
        0..=4 => table[0],
        5..=8 => table[1],
        _ => table[2],
    }
}

pub(crate) fn partial_bezout_half_crossover<F: FiniteField>() -> u32 {
    tier::<F, _>(PARTIAL_BEZOUT_HALF_CROSSOVER)
}

pub(crate) fn xgcd_half_crossover<F: FiniteField>() -> u32 {
    tier::<F, _>(XGCD_HALF_CROSSOVER)
}

/// Whether the sequence from `(a, b)` down to `degree_bound` spans `crossover`: the smaller
/// operand's degree above the bound, which is the degree Euclid has to drop.
fn spans<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
    crossover: u32,
) -> bool {
    let span = signed_degree(a).min(signed_degree(b)) - i64::from(degree_bound);
    span >= i64::from(crossover)
}

/// The monic greatest common divisor of two polynomials together with cofactors witnessing it:
/// `(g, u, v)` with `g = u*a + v*b`.
///
/// Running [`partial_bezout`]'s sequence to completion rather than halting it: the last nonzero
/// remainder is the gcd, and `degree_bound = 0` is what "run to completion" means, since every
/// nonzero remainder has degree at least zero. Half-GCD once the smaller operand reaches a
/// width-indexed degree (on x86-64, 384, 256 or 192 for 4-byte, 8-byte or wider elements; on
/// aarch64, 64), classical Euclid below.
pub fn xgcd<F: FiniteField>(a: &UnivariatePolynomial<F>, b: &UnivariatePolynomial<F>) -> Xgcd<F> {
    if spans(a, b, 0, xgcd_half_crossover::<F>()) {
        xgcd_half_unstable(a, b)
    } else {
        xgcd_classical_unstable(a, b)
    }
}

/// `(g, u, v)` with `g = u*a + v*b`, as [`xgcd`] returns it.
pub type Xgcd<F> = (
    UnivariatePolynomial<F>,
    UnivariatePolynomial<F>,
    UnivariatePolynomial<F>,
);

/// gcd(a, 0) = monic(a), which neither sequence produces: with b zero no step is taken, so the
/// last nonzero remainder is `a` itself, in a row that carries no cofactor. The normalization is
/// the whole content of `u` here. gcd(0, 0) = 0 falls out with zero cofactors.
fn xgcd_with_zero<F: FiniteField>(a: &UnivariatePolynomial<F>) -> Xgcd<F> {
    if a.is_zero() {
        let zero = UnivariatePolynomial::zero();
        return (zero.clone(), zero.clone(), zero);
    }
    let scale = a.coefficients().last().unwrap().inverse();
    (
        a.scale(&scale),
        UnivariatePolynomial::new(&[scale]),
        UnivariatePolynomial::zero(),
    )
}

/// [`xgcd`] by half-GCD at every size. The matrix's top row carries both cofactors of the last
/// nonzero remainder, so `u` costs no division here.
pub fn xgcd_half_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> Xgcd<F> {
    xgcd_half_with_base_case(a, b, half_gcd_base_case::<F>())
}

pub(crate) fn xgcd_half_with_base_case<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    base_case: i64,
) -> Xgcd<F> {
    if b.is_zero() {
        return xgcd_with_zero(a);
    }
    // Target degree zero runs the sequence until `d` is zero, leaving the gcd in `c`.
    let Reduced { matrix, c, .. } = reduce(a, b, signed_degree(a), base_case.max(1), true);
    let [[u, v], _] = matrix.expect("the matrix was asked for").rows;
    let scale = c.coefficients().last().unwrap().inverse();
    (c.scale(&scale), u.scale(&scale), v.scale(&scale))
}

/// [`xgcd`] by classical Euclid at every size; its route below the crossover.
pub fn xgcd_classical_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> Xgcd<F> {
    if b.is_zero() {
        return xgcd_with_zero(a);
    }

    // Below a width-tiered degree both cofactors are carried, as the columns of half-GCD's
    // base-case matrix are: in reused buffers `u` costs one more in-place update per step, which
    // is cheaper than recovering it afterwards as `(g - v*b) / a`. Above it, that product and
    // exact division run subquadratically and win.
    let smaller = signed_degree(a).min(signed_degree(b));
    let carry_u = smaller < i64::from(xgcd_carries_u_below::<F>());
    let mut c = stripped(a);
    let mut d = stripped(b);
    let capacity = c.len().max(d.len()) + 1;
    let entry = |value: Option<F>| {
        let mut v = Vec::with_capacity(capacity);
        v.extend(value);
        v
    };
    let mut columns = [
        [entry(Some(F::one())), entry(None)],
        [entry(None), entry(Some(F::one()))],
    ];
    let carried = if carry_u {
        &mut columns[..]
    } else {
        &mut columns[1..]
    };
    euclid_in_place(&mut c, &mut d, 0, carried, None);

    // `c` holds the last nonzero remainder, which is the gcd up to a constant. Scaling the row
    // (remainder and cofactors together) preserves the identity r = u*a + v*b. With `a` zero the
    // single step leaves `b` with cofactors (0, 1), so a carried `u` is zero as it must be.
    let [[mut u, _], [mut v, _]] = columns;
    let scale = c.last().expect("b is nonzero, so the gcd is").inverse();
    for coefficient in c.iter_mut().chain(&mut v) {
        *coefficient *= scale;
    }
    let g = UnivariatePolynomial::from_coefficients(c);
    let v = UnivariatePolynomial::from_coefficients(v);
    if carry_u {
        for coefficient in &mut u {
            *coefficient *= scale;
        }
        return (g, UnivariatePolynomial::from_coefficients(u), v);
    }

    // `g - v*b` is a multiple of `a` by construction, and `a` is nonzero here: a zero `a` has
    // degree -1, which is below every threshold, so its `u` was carried above.
    let u = &(&g - &(&v * b)) / a;
    (g, u, v)
}

/// The degree of the smaller operand below which classical [`xgcd`] carries the cofactor of `a`
/// through every step rather than dividing it out at the end, by element width as
/// [`half_gcd_crossover`] is (`docs/research/2565-classical-euclid-buffers.md` §3).
const XGCD_CARRIES_U_BELOW: [u32; 3] = [768, 384, 128];

fn xgcd_carries_u_below<F: FiniteField>() -> u32 {
    tier::<F, _>(XGCD_CARRIES_U_BELOW)
}

/// One row of the extended Euclidean sequence: a remainder and its Bézout cofactor against the
/// sequence's second argument.
struct BezoutRow<F: FiniteField> {
    remainder: UnivariatePolynomial<F>,
    cofactor: UnivariatePolynomial<F>,
}

/// The two rows the halt lands between: the last one of degree at least `degree_bound`, and the
/// first one below it (or zero). Only the cofactor of `b` is carried; the invariant maintained is
/// `remainder = u*a + cofactor*b` with `u` never materialized.
fn bezout_rows<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    degree_bound: u32,
) -> (BezoutRow<F>, BezoutRow<F>) {
    let mut c = stripped(a);
    let mut d = stripped(b);
    let capacity = c.len().max(d.len()) + 1;
    let mut cofactors = [Vec::with_capacity(capacity), Vec::with_capacity(capacity)];
    cofactors[1].push(F::one());
    euclid_in_place(
        &mut c,
        &mut d,
        i64::from(degree_bound),
        std::slice::from_mut(&mut cofactors),
        None,
    );
    let [previous, current] = cofactors.map(UnivariatePolynomial::from_coefficients);
    (
        BezoutRow {
            remainder: UnivariatePolynomial::from_coefficients(c),
            cofactor: previous,
        },
        BezoutRow {
            remainder: UnivariatePolynomial::from_coefficients(d),
            cofactor: current,
        },
    )
}

// === half-GCD: the fast Euclidean algorithm ===

/// A `2x2` matrix over `F[x]`, the transition from one pair of the remainder sequence to a later
/// one.
///
/// `(c, d)^T = M * (a, b)^T` where `(c, d)` is a consecutive pair of the Euclidean remainder
/// sequence of `(a, b)`. Every matrix built here is a product of elementary steps
/// `[[0, 1], [1, -q]]`, each of determinant `-1`, so the product is unimodular and the pair it
/// produces really is in the sequence — which is what makes the recursion's output checkable.
#[derive(Clone)]
struct Transition<F: FiniteField> {
    rows: [[UnivariatePolynomial<F>; 2]; 2],
}

impl<F: FiniteField> Transition<F> {
    fn identity() -> Self {
        Transition {
            rows: [
                [UnivariatePolynomial::one(), UnivariatePolynomial::zero()],
                [UnivariatePolynomial::zero(), UnivariatePolynomial::one()],
            ],
        }
    }

    /// One Euclidean step with quotient `q`: `[[0, 1], [1, -q]]`; [`Transition::push_step`]'s
    /// reference.
    #[cfg(test)]
    fn step(quotient: &UnivariatePolynomial<F>) -> Self {
        Transition {
            rows: [
                [UnivariatePolynomial::zero(), UnivariatePolynomial::one()],
                [UnivariatePolynomial::one(), -quotient],
            ],
        }
    }

    /// `step(quotient) * self` in place: the new top row is the old bottom row, and the new
    /// bottom row is `top - quotient * bottom`.
    ///
    /// Two products where composing with [`Transition::step`] spends eight, four of them against
    /// the step's constant zero and one entries. The base case takes one Euclidean step per
    /// degree it drops, so this is the cost that dominates below the recursion.
    ///
    /// A quotient below the Karatsuba base case, which is almost every one, is subtracted in place
    /// by the schoolbook loop that product would take anyway, allocating nothing (#2549).
    fn push_step(&mut self, quotient: &UnivariatePolynomial<F>) {
        let small = quotient.coefficients().len() < karatsuba_base_case::<F>();
        let [top, bottom] = &mut self.rows;
        for (upper, lower) in top.iter_mut().zip(bottom.iter_mut()) {
            if small {
                subtract_product(
                    &mut upper.coefficients,
                    quotient.coefficients(),
                    lower.coefficients(),
                );
                if upper.coefficients.is_empty() {
                    upper.coefficients.push(F::zero());
                }
                std::mem::swap(upper, lower);
            } else {
                let next = &*upper - &(quotient * &*lower);
                *upper = std::mem::replace(lower, next);
            }
        }
    }

    /// `self * other`, so that `other` is applied first.
    #[cfg(test)]
    fn compose(&self, other: &Self) -> Self {
        self.compose_in(other, &mut ProductCache::default())
    }

    /// [`Transition::compose`], its products' domains and arena kept in `cache`.
    fn compose_in(&self, other: &Self, cache: &mut ProductCache<F>) -> Self {
        // Entry `(i, j)` is `self[i][0] * other[0][j] + self[i][1] * other[1][j]`, with both
        // matrices flattened row by row.
        let left: Vec<_> = self.rows.iter().flatten().collect();
        let right: Vec<_> = other.rows.iter().flatten().collect();
        let sums = [(0, 0), (0, 1), (1, 0), (1, 1)].map(|(i, j)| [(2 * i, j), (2 * i + 1, 2 + j)]);
        let mut entries = sums_of_products_in(&left, &right, &sums, cache).into_iter();
        let mut next = || entries.next().expect("one sum per entry");
        Transition {
            rows: [[next(), next()], [next(), next()]],
        }
    }

    /// `M * (a, b)^T`.
    #[cfg(test)]
    fn apply(
        &self,
        a: &UnivariatePolynomial<F>,
        b: &UnivariatePolynomial<F>,
    ) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
        self.apply_in(a, b, &mut ProductCache::default())
    }

    /// [`Transition::apply`], its products' domains and arena kept in `cache`.
    fn apply_in(
        &self,
        a: &UnivariatePolynomial<F>,
        b: &UnivariatePolynomial<F>,
        cache: &mut ProductCache<F>,
    ) -> (UnivariatePolynomial<F>, UnivariatePolynomial<F>) {
        let left: Vec<_> = self.rows.iter().flatten().collect();
        let sums = [[(0, 0), (1, 1)], [(2, 0), (3, 1)]];
        let [c, d]: [UnivariatePolynomial<F>; 2] =
            sums_of_products_in(&left, &[a, b], &sums, cache)
                .try_into()
                .unwrap_or_else(|_| unreachable!("one sum per row"));
        (c, d)
    }
}

/// The degree, with the zero polynomial at `-1` so that comparisons against a bound are total.
///
/// `Polynomial::degree` reports zero for the zero polynomial, which is the right answer for a
/// constant and the wrong one here: the recursion's halting conditions are all of the form
/// "degree below a bound", and a zero remainder has to be below every bound.
fn signed_degree<F: FiniteField>(p: &UnivariatePolynomial<F>) -> i64 {
    if p.is_zero() {
        -1
    } else {
        i64::from(p.degree())
    }
}

/// `floor(p / x^shift)`: the top coefficients, which is what a truncated recursion runs on.
fn drop_low<F: FiniteField>(p: &UnivariatePolynomial<F>, shift: usize) -> UnivariatePolynomial<F> {
    let coefficients = p.coefficients();
    if shift >= coefficients.len() {
        return UnivariatePolynomial::zero();
    }
    UnivariatePolynomial::new(&coefficients[shift..])
}

/// `p mod x^shift`: the coefficients a truncated recursion did not see.
fn low_part<F: FiniteField>(p: &UnivariatePolynomial<F>, shift: usize) -> UnivariatePolynomial<F> {
    let coefficients = p.coefficients();
    UnivariatePolynomial::new(&coefficients[..shift.min(coefficients.len())])
}

/// `high * x^shift + low`, written into the owned `low`.
fn shifted_sum<F: FiniteField>(
    high: &UnivariatePolynomial<F>,
    shift: usize,
    low: UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    let high = high.coefficients();
    let mut out = low.coefficients;
    if out.len() < high.len() + shift {
        out.resize(high.len() + shift, F::zero());
    }
    for (slot, value) in out[shift..].iter_mut().zip(high) {
        *slot += *value;
    }
    UnivariatePolynomial::from_coefficients(out)
}

/// Cutoff for the half-GCD recursion's classical base case where no width tier overrides it, and
/// the value tests pin their boundary cases to.
pub(crate) const HALF_GCD_BASE_CASE: i64 = 64;

/// The base case by element width (at most 4 bytes, 5 to 8, wider). On aarch64 the narrow tiers
/// take 256: #2549's allocation-free base case made classical steps cheap enough that recursing
/// below 256 loses 5–15% on KoalaBear and Goldilocks, while BN254 still wants 64. Other targets
/// keep 64 until the bench host re-reads the sweep. `docs/research/2560-half-gcd-resweep.md`.
#[cfg(target_arch = "aarch64")]
const HALF_GCD_BASE_CASE_BY_WIDTH: [i64; 3] = [256, 256, HALF_GCD_BASE_CASE];
#[cfg(not(target_arch = "aarch64"))]
const HALF_GCD_BASE_CASE_BY_WIDTH: [i64; 3] = [HALF_GCD_BASE_CASE; 3];

/// The classical base case the half-GCD routes use for `F`.
pub(crate) fn half_gcd_base_case<F: FiniteField>() -> i64 {
    tier::<F, _>(HALF_GCD_BASE_CASE_BY_WIDTH)
}

/// A reduction's result: the pair `(c, d) = M * (a, b)` it reached, and `M` when it was asked for.
struct Reduced<F: FiniteField> {
    matrix: Option<Transition<F>>,
    c: UnivariatePolynomial<F>,
    d: UnivariatePolynomial<F>,
    /// Whether `d` is a remainder this reduction produced and did not record in its trace, because
    /// it fell below the reduction's target. The caller records it if it clears the caller's own,
    /// lower target. False when `d` is the input `b`, which whoever produced it already recorded.
    fresh: bool,
}

/// Where a traced reduction writes `(degree, leading coefficient)` of each remainder it produces.
///
/// The degrees are absolute: a truncated recursion works on `p / x^offset`, so it adds `offset`
/// back. A remainder is recorded only by a reduction whose target it clears, which is where its
/// top coefficients are known to be those of the full-length remainder: the lift adds
/// `M * (a_low, b_low)`, whose degree stays below that target.
struct Tracer<'t, F: FiniteField> {
    offset: i64,
    out: &'t mut Vec<(i64, F)>,
}

impl<F: FiniteField> Tracer<'_, F> {
    fn reborrow(&mut self) -> Tracer<'_, F> {
        Tracer {
            offset: self.offset,
            out: &mut *self.out,
        }
    }

    fn shifted(self, by: usize) -> Self {
        Tracer {
            offset: self.offset + by as i64,
            out: self.out,
        }
    }

    fn record(&mut self, p: &UnivariatePolynomial<F>) {
        self.out.push((
            signed_degree(p) + self.offset,
            *p.coefficients().last().unwrap(),
        ));
    }

    /// [`Tracer::record`] for a nonzero stripped coefficient vector.
    fn record_coefficients(&mut self, p: &[F]) {
        self.out
            .push((p.len() as i64 - 1 + self.offset, *p.last().unwrap()));
    }
}

/// `(degree, leading coefficient)` of every nonzero entry of the remainder sequence of `(a, b)`,
/// `a` and `b` included, by half-GCD with a classical base case of `base_case` degrees.
///
/// This is all a resultant needs from the sequence: `Res(a, b)` is a product of powers of those
/// leading coefficients, with exponents and signs given by the degrees.
///
/// # Panics
/// If `a` or `b` is zero, or `deg a < deg b`.
pub(crate) fn remainder_degrees_and_leads<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    base_case: i64,
) -> Vec<(i64, F)> {
    assert!(
        !a.is_zero() && !b.is_zero(),
        "both operands must be nonzero"
    );
    assert!(signed_degree(a) >= signed_degree(b), "deg a < deg b");
    let mut out = Vec::new();
    let mut tracer = Tracer {
        offset: 0,
        out: &mut out,
    };
    tracer.record(a);
    tracer.record(b);
    reduce_traced(
        a,
        b,
        signed_degree(a),
        base_case.max(1),
        false,
        Some(tracer),
        &mut ProductCache::default(),
    );
    out
}

impl<F: FiniteField> Reduced<F> {
    /// The reduction of `(a, b)` from that of its top coefficients `(a, b) / x^shift`.
    ///
    /// `M * (a, b) = x^shift * M * (a_high, b_high) + M * (a_low, b_low)`, and the first term is
    /// the pair the truncated recursion already returned. Only the low `shift` coefficients are
    /// multiplied, where re-applying `M` would multiply all `shift + 2 * budget + 1` of them.
    fn lift(
        self,
        a: &UnivariatePolynomial<F>,
        b: &UnivariatePolynomial<F>,
        shift: usize,
        cache: &mut ProductCache<F>,
    ) -> Self {
        let matrix = self
            .matrix
            .expect("a truncated reduction is always asked for its matrix");
        let (low_c, low_d) = matrix.apply_in(&low_part(a, shift), &low_part(b, shift), cache);
        Reduced {
            c: shifted_sum(&self.c, shift, low_c),
            d: shifted_sum(&self.d, shift, low_d),
            matrix: Some(matrix),
            fresh: self.fresh,
        }
    }
}

/// The transition matrix that drops `budget` degrees from `a`, or as many as the sequence allows.
///
/// Returns `M` such that, with `(c, d) = M * (a, b)`, the pair `(c, d)` is consecutive in the
/// remainder sequence of `(a, b)` and
///
/// ```text
///     deg c >= deg a - budget > deg d
/// ```
///
/// — that is, `M` takes the sequence to the **last** pair whose first entry has not yet dropped
/// `budget` degrees. `budget = deg a` runs to the end and makes `c` the GCD up to a unit.
#[cfg(test)]
fn transition_for<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    budget: i64,
) -> Transition<F> {
    reduce(a, b, budget, HALF_GCD_BASE_CASE, true)
        .matrix
        .expect("the matrix was asked for")
}

/// [`transition_for`]'s pair, with its matrix built only when `want_matrix` is set.
///
/// To recover the first half of the quotient sequence, truncate both inputs by the
/// same number of low coefficients. At a degree drop of at most `half`, the
/// transition entries have degree at most `half`. Thus a discarded coefficient
/// can affect a remainder only below the retained degree boundary if we keep the
/// top `2 * half + 1` coefficients. [`Reduced::lift`] then recovers the full-length pair.
///
/// A caller that reads only the pair skips every composition on the path where nothing was
/// truncated, which with `budget = deg a` is the whole top of the recursion.
fn reduce<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    budget: i64,
    base_case: i64,
    want_matrix: bool,
) -> Reduced<F> {
    reduce_traced(
        a,
        b,
        budget,
        base_case,
        want_matrix,
        None,
        &mut ProductCache::default(),
    )
}

/// [`reduce`], recording each remainder it produces into `trace` when one is given.
fn reduce_traced<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    budget: i64,
    base_case: i64,
    want_matrix: bool,
    mut trace: Option<Tracer<'_, F>>,
    cache: &mut ProductCache<F>,
) -> Reduced<F> {
    let degree = signed_degree(a);
    let target = degree - budget;

    // A zero budget still takes a step when a and b have the same degree.
    if signed_degree(b) < target {
        return Reduced {
            matrix: want_matrix.then(Transition::identity),
            c: a.clone(),
            d: b.clone(),
            fresh: false,
        };
    }

    if budget <= base_case {
        return classical_reduce(a, b, target, want_matrix, trace);
    }

    // The truncation below sizes itself off `deg a`, so it needs `deg a >= deg b`. Otherwise the
    // sequence's first step has quotient zero and only swaps the pair: take it here, as the
    // column swap it is, and reduce `(b, a)` to the same target.
    if signed_degree(b) > degree {
        // The swap is not a remainder step, so a trace would miss `a` as the sequence's third
        // entry. Only the top of a reduction can land here, and the traced entry point orders
        // its operands.
        debug_assert!(trace.is_none(), "a traced reduction needs deg a >= deg b");
        let mut swapped = reduce_traced(
            b,
            a,
            signed_degree(b) - target,
            base_case,
            want_matrix,
            None,
            cache,
        );
        if let Some(matrix) = &mut swapped.matrix {
            for row in &mut matrix.rows {
                row.swap(0, 1);
            }
        }
        return swapped;
    }

    // Rounded up, so that `budget = deg a` (the top of every `gcd`) truncates nothing at odd
    // degree: rounding down leaves a one-coefficient shift, which buys nothing and forces the
    // matrix to be built for the lift.
    let half = (budget + 1) / 2;
    let shift = (degree - 2 * half).max(0) as usize;

    // First half, on the top `2 * half + 1` coefficients.
    let Reduced {
        mut matrix,
        mut c,
        mut d,
        fresh,
    } = reduce_truncated(
        a,
        b,
        shift,
        half,
        base_case,
        want_matrix,
        trace.as_mut().map(Tracer::reborrow),
        cache,
    );
    if !want_matrix {
        matrix = None;
    }
    if signed_degree(&d) < target {
        return Reduced {
            matrix,
            c,
            d,
            fresh,
        };
    }
    if fresh {
        if let Some(trace) = &mut trace {
            trace.record(&d);
        }
    }

    // One full-length division step, to cross the boundary the truncation could not see past.
    let (quotient, remainder) = c.div_with_remainder(&d);
    if let Some(matrix) = &mut matrix {
        matrix.push_step(&quotient);
    }
    c = d;
    d = remainder;
    if signed_degree(&d) < target {
        return Reduced {
            matrix,
            c,
            d,
            fresh: true,
        };
    }
    if let Some(trace) = &mut trace {
        trace.record(&d);
    }

    // Second half, on what is left of the budget after the first half and the step.
    let spent = degree - signed_degree(&c);
    let remaining = budget - spent;
    if remaining <= 0 {
        // Unreachable: control only arrives here with `deg d >= target`, hence
        // `deg c > deg d >= target`, hence `spent = deg a - deg c < budget`. Kept as a guard
        // because the alternative to an impossible branch here is an infinite recursion.
        return Reduced {
            matrix,
            c,
            d,
            fresh: false,
        };
    }
    let shift = (signed_degree(&c) - 2 * remaining).max(0) as usize;
    let tail = reduce_truncated(
        &c,
        &d,
        shift,
        remaining,
        base_case,
        want_matrix,
        trace,
        cache,
    );
    Reduced {
        matrix: matrix.map(|head| {
            tail.matrix
                .as_ref()
                .expect("a reduction that wants its matrix asks its parts for theirs")
                .compose_in(&head, cache)
        }),
        c: tail.c,
        d: tail.d,
        fresh: tail.fresh,
    }
}

/// [`reduce`] on `(a, b) / x^shift`, lifted back to the full-length pair.
#[allow(clippy::too_many_arguments)]
fn reduce_truncated<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    shift: usize,
    budget: i64,
    base_case: i64,
    want_matrix: bool,
    trace: Option<Tracer<'_, F>>,
    cache: &mut ProductCache<F>,
) -> Reduced<F> {
    if shift == 0 {
        return reduce_traced(a, b, budget, base_case, want_matrix, trace, cache);
    }
    reduce_traced(
        &drop_low(a, shift),
        &drop_low(b, shift),
        budget,
        base_case,
        true,
        trace.map(|t| t.shifted(shift)),
        cache,
    )
    .lift(a, b, shift, cache)
}

/// [`reduce`] by classical Euclid, which is the recursion's base case and its reference.
fn classical_reduce<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    target: i64,
    want_matrix: bool,
    trace: Option<Tracer<'_, F>>,
) -> Reduced<F> {
    // The steps run in `euclid_in_place`, in buffers sized once (#2549).
    let mut c = stripped(a);
    let mut d = stripped(b);
    // An entry's degree is at most the degrees dropped, so with `deg a >= deg b` this is enough.
    let capacity = (signed_degree(a) - target).max(0) as usize + 2;
    // The matrix by columns: column `j` holds `[M[0][j], M[1][j]]`, the cofactors of `a`
    // (`j = 0`) and `b` (`j = 1`) in `c` and `d`.
    let mut columns = want_matrix.then(|| {
        let entry = |value: Option<F>| {
            let mut v = Vec::with_capacity(capacity);
            v.extend(value);
            v
        };
        [
            [entry(Some(F::one())), entry(None)],
            [entry(None), entry(Some(F::one()))],
        ]
    });
    let fresh = euclid_in_place(
        &mut c,
        &mut d,
        target,
        match &mut columns {
            Some(columns) => columns,
            None => &mut [],
        },
        trace,
    );
    Reduced {
        matrix: columns.map(|[[top_u, bottom_u], [top_v, bottom_v]]| Transition {
            rows: [[top_u, top_v], [bottom_u, bottom_v]]
                .map(|row| row.map(UnivariatePolynomial::from_coefficients)),
        }),
        c: UnivariatePolynomial::from_coefficients(c),
        d: UnivariatePolynomial::from_coefficients(d),
        fresh,
    }
}

/// Classical Euclid on `(c, d)` in place, until `deg d < target` (or `d` is zero). Each step
/// `(c, d) <- (d, c mod d)` is applied to every column `[upper, lower]` as
/// `(upper, lower) <- (lower, upper - q * lower)`, so a column that starts as the cofactors of one
/// input in `(c, d)` stays so. Each remainder that does not end the sequence goes into `trace`.
/// Returns whether a step was taken.
///
/// Every buffer is reused across the steps: classical Euclid takes one step per degree it
/// drops, and a fresh quotient, remainder and cofactor per step were most of its allocations
/// (#2549, #2565). All buffers are stripped, with the zero polynomial empty, so `len > target`
/// is `degree >= target`.
fn euclid_in_place<F: FiniteField>(
    c: &mut Vec<F>,
    d: &mut Vec<F>,
    target: i64,
    columns: &mut [[Vec<F>; 2]],
    mut trace: Option<Tracer<'_, F>>,
) -> bool {
    let mut quotient = Vec::with_capacity(2);
    let mut fresh = false;
    while d.len() as i64 > target {
        remainder_in_place(c, d, &mut quotient);
        for [upper, lower] in columns.iter_mut() {
            subtract_product(upper, &quotient, lower);
            std::mem::swap(upper, lower);
        }
        std::mem::swap(c, d);
        fresh = true;
        if d.len() as i64 > target {
            if let Some(trace) = &mut trace {
                trace.record_coefficients(d);
            }
        }
    }
    fresh
}

/// `p`'s coefficients with the zero polynomial as the empty vector, so that `len() - 1` is the
/// signed degree.
fn stripped<F: FiniteField>(p: &UnivariatePolynomial<F>) -> Vec<F> {
    if p.is_zero() {
        Vec::new()
    } else {
        p.coefficients().to_vec()
    }
}

/// Drops high-order zeros, down to the empty vector for zero.
fn strip<F: FiniteField>(v: &mut Vec<F>) {
    while v.last().is_some_and(|c| c.is_zero()) {
        v.pop();
    }
}

/// `c <- c mod d` in place, with the quotient written into `quotient`; both stripped. `d` must be
/// nonzero and stripped.
///
/// Long division, which is what [`UnivariatePolynomial::div_with_remainder`] takes at the
/// quotient lengths the base case produces; at a degree drop wide enough for its Newton route,
/// that route is taken instead, through the allocating entry point.
fn remainder_in_place<F: FiniteField>(c: &mut Vec<F>, d: &[F], quotient: &mut Vec<F>) {
    quotient.clear();
    if c.len() < d.len() {
        return;
    }
    let quotient_len = c.len() - d.len() + 1;
    if crate::poly::univariate::div_with_remainder::newton_is_cheaper::<F>(quotient_len, d.len()) {
        let (q, r) = UnivariatePolynomial::new(c).div_with_remainder(&UnivariatePolynomial::new(d));
        *quotient = stripped(&q);
        *c = stripped(&r);
        return;
    }
    let divisor_degree = d.len() - 1;
    let leading_inverse = d[divisor_degree].inverse();
    quotient.resize(quotient_len, F::zero());
    for exponent in (0..quotient_len).rev() {
        let coefficient = c[exponent + divisor_degree] * leading_inverse;
        quotient[exponent] = coefficient;
        if coefficient.is_zero() {
            continue;
        }
        for (slot, value) in c[exponent..].iter_mut().zip(d) {
            *slot -= coefficient * *value;
        }
    }
    c.truncate(divisor_degree);
    strip(c);
    strip(quotient);
}

/// `upper <- upper - quotient * lower` in place, schoolbook, stripped.
///
/// The base case's matrix entries and quotients have degree at most its budget, so the product
/// is small and the schoolbook loop is what the dispatched product would take anyway.
fn subtract_product<F: FiniteField>(upper: &mut Vec<F>, quotient: &[F], lower: &[F]) {
    if quotient.is_empty() || lower.is_empty() {
        return;
    }
    let len = quotient.len() + lower.len() - 1;
    if upper.len() < len {
        upper.resize(len, F::zero());
    }
    for (i, q) in quotient.iter().enumerate() {
        let q = *q;
        for (slot, value) in upper[i..].iter_mut().zip(lower) {
            *slot -= q * *value;
        }
    }
    strip(upper);
}

/// Computes the monic GCD using recursive half-GCD with a classical base case.
///
/// This experimental route is exposed for benchmarking; `docs/research/fast-univariate.md` §4.5
/// records where it crosses [`gcd`].
pub fn gcd_half_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    gcd_half_with_base_case_unstable(a, b, half_gcd_base_case::<F>() as u32)
}

/// [`gcd_half_unstable`] with the classical base case's budget as a parameter, for sweeping it.
pub fn gcd_half_with_base_case_unstable<F: FiniteField>(
    a: &UnivariatePolynomial<F>,
    b: &UnivariatePolynomial<F>,
    base_case: u32,
) -> UnivariatePolynomial<F> {
    let (f, g) = if signed_degree(a) < signed_degree(b) {
        (b, a)
    } else {
        (a, b)
    };
    if g.is_zero() {
        return make_monic(f);
    }
    // `budget = deg f` runs the sequence to its end, leaving the last nonzero remainder in `c`.
    let budget = signed_degree(f);
    make_monic(&reduce(f, g, budget, i64::from(base_case.max(1)), false).c)
}

/// Scale a polynomial to be monic.
fn make_monic<F: FiniteField>(f: &UnivariatePolynomial<F>) -> UnivariatePolynomial<F> {
    let leading_coefficient = f.coefficients().last().unwrap();
    if !leading_coefficient.is_zero() && !leading_coefficient.is_one() {
        f.scale(&leading_coefficient.inverse())
    } else {
        f.clone()
    }
}

#[cfg(test)]
mod tests {
    use crate::poly::univariate::PolynomialParams;
    use proptest::{prelude::*, proptest};

    use crate::{
        fields::{Zp1091, Zp13},
        poly::univariate::gcd::{gcd, lcm, make_monic, partial_bezout, xgcd},
        FiniteField, One, Polynomial, UnivariatePolynomial, Zero,
    };

    /// A polynomial from its coefficients in ascending degree order.
    fn poly<F: FiniteField>(coefficients: &[u64]) -> UnivariatePolynomial<F> {
        let elements: Vec<F> = coefficients.iter().map(|c| F::new(*c)).collect();
        UnivariatePolynomial::new(&elements)
    }

    // The returned pair satisfies r = u*a + v*b for some u, verified as r - v*b being divisible
    // by a, and r's degree is below the requested bound.
    #[test]
    fn test_the_halted_sequence_satisfies_the_bezout_identity() {
        type F = Zp13;
        // a = x^4, b = 1 + 2x + 3x^2 + 4x^3.
        let a = poly::<F>(&[0, 0, 0, 0, 1]);
        let b = poly::<F>(&[1, 2, 3, 4]);
        let (v, r) = partial_bezout(&a, &b, 2);
        assert!(r.degree() < 2);
        let residue = &(&r - &(&v * &b)) % &a;
        assert!(residue.is_zero(), "r - v*b is not a multiple of a");
    }

    // A `b` that already has degree below the bound is returned untouched, with cofactor one.
    #[test]
    fn test_a_remainder_already_below_the_bound_takes_no_steps() {
        type F = Zp13;
        let a = poly::<F>(&[0, 0, 0, 0, 1]);
        let b = poly::<F>(&[7]);
        let (v, r) = partial_bezout(&a, &b, 2);
        assert_eq!(r, b);
        assert_eq!(v, UnivariatePolynomial::<F>::one());
    }

    // A `b` dividing `a` drives the remainder to zero, which halts the loop rather than dividing
    // by the zero polynomial.
    #[test]
    fn test_an_exact_division_halts_at_a_zero_remainder() {
        type F = Zp13;
        // a = x^4, b = x^2, so the first remainder is already zero.
        let a = poly::<F>(&[0, 0, 0, 0, 1]);
        let b = poly::<F>(&[0, 0, 1]);
        let (_v, r) = partial_bezout(&a, &b, 1);
        assert!(r.is_zero());
    }

    // xgcd returns the same monic gcd that `gcd` does, together with cofactors witnessing it.
    #[test]
    fn test_xgcd_agrees_with_gcd_and_witnesses_it() {
        type F = Zp13;
        // a = (x+1)(x+2) = 2 + 3x + x^2, b = (x+1)(x+3) = 3 + 4x + x^2; gcd is x + 1.
        let a = poly::<F>(&[2, 3, 1]);
        let b = poly::<F>(&[3, 4, 1]);
        let (g, u, v) = xgcd(&a, &b);
        assert_eq!(g, gcd(&a, &b));
        assert_eq!(g, poly::<F>(&[1, 1]));
        assert_eq!(&(&u * &a) + &(&v * &b), g);
    }

    // xgcd of a polynomial with zero is that polynomial made monic, with the scaling carried in
    // the cofactor of the nonzero argument and a zero cofactor on the other side.
    #[test]
    fn test_xgcd_with_zero_on_either_side() {
        type F = Zp13;
        // 3 + 6x^2 is not monic, so the normalization is observable in the cofactor.
        let a = poly::<F>(&[3, 0, 6]);
        let zero = UnivariatePolynomial::<F>::zero();

        let (g, u, v) = xgcd(&a, &zero);
        assert_eq!(g, gcd(&a, &zero));
        assert!(v.is_zero());
        assert_eq!(&(&u * &a) + &(&v * &zero), g);

        let (g, u, v) = xgcd(&zero, &a);
        assert_eq!(g, gcd(&zero, &a));
        assert!(u.is_zero());
        assert_eq!(&(&u * &zero) + &(&v * &a), g);
    }

    // xgcd(0, 0) is the zero polynomial with zero cofactors, rather than a division by zero.
    #[test]
    fn test_xgcd_of_zero_and_zero() {
        let zero = UnivariatePolynomial::<Zp13>::zero();
        let (g, u, v) = xgcd(&zero, &zero);
        assert!(g.is_zero());
        assert!(u.is_zero());
        assert!(v.is_zero());
    }

    #[test]
    /// gcd(0, 0) = 0
    fn test_gcd_of_zero_and_zero() {
        let zero = UnivariatePolynomial::<Zp1091>::zero();
        assert_eq!(gcd(&zero, &zero), zero);
    }

    #[test]
    /// lcm(0, 0) = 0
    fn test_lcm_of_zero_and_zero() {
        let zero = UnivariatePolynomial::<Zp1091>::zero();
        assert_eq!(lcm(&zero, &zero), zero);
    }

    proptest! {

        #[test]
        /// gcd(a,b) is a monic polynomial (i.e. the leading coefficient is 1).
        fn test_gcd_is_monic(
            a in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let gcd = gcd(&a, &b);
            prop_assert_eq!(gcd.coefficients().last().unwrap(), &Zp1091::one());
        }

        #[test]
        /// gcd(a, b) divides a and b.
        fn test_gcd_divides_a_and_b(
            a in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let gcd = gcd(&a, &b);
            prop_assert_eq!(&a % &gcd, UnivariatePolynomial::<Zp1091>::zero());
            prop_assert_eq!(&b % &gcd, UnivariatePolynomial::<Zp1091>::zero());
        }

        #[test]
        /// gcd(0, a) = gcd(a, 0) = a, up to a constant factor.
        fn test_gcd_with_zero(
            a in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let zero = UnivariatePolynomial::<Zp1091>::zero();
            let a_monic = make_monic(&a);
            prop_assert_eq!(gcd(&zero, &a), a_monic.clone());
            prop_assert_eq!(gcd(&a, &zero), a_monic.clone());
        }

        #[test]
        /// gcd(1, a) = gcd(a, 1) = 1
        fn test_gcd_with_one(a: UnivariatePolynomial<Zp1091>) {
            let one = UnivariatePolynomial::<Zp1091>::one();
            prop_assert_eq!(gcd(&one, &a), one.clone());
            prop_assert_eq!(gcd(&a, &one), one);
        }

        #[test]
        /// gcd(a, b) = gcd(b, a)
        fn test_gcd_is_symmetric(
            a in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            prop_assert_eq!(gcd(&a, &b), gcd(&b, &a));
        }

        #[test]
        /// lcm(a, b) is monic whenever it is nonzero.
        fn test_lcm_is_monic(
            a in ((0..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let lcm = lcm(&a, &b);
            if !lcm.is_zero() {
                prop_assert_eq!(lcm.coefficients().last().unwrap(), &Zp1091::one());
            }
        }

        #[test]
        /// a and b both divide lcm(a, b).
        fn test_lcm_is_divisible_by_a_and_b(
            a in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            if a.is_zero() || b.is_zero() {
                return Ok(());
            }
            let lcm = lcm(&a, &b);
            prop_assert!((&lcm % &a).is_zero());
            prop_assert!((&lcm % &b).is_zero());
        }

        #[test]
        /// lcm(a, b) * gcd(a, b) = a * b, up to the monic normalization of each side.
        fn test_lcm_times_gcd_is_the_product(
            a in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            if a.is_zero() || b.is_zero() {
                return Ok(());
            }
            prop_assert_eq!(&lcm(&a, &b) * &gcd(&a, &b), make_monic(&(&a * &b)));
        }

        #[test]
        /// lcm(a, a) = a, up to a constant factor.
        fn test_lcm_of_a_with_itself(
            a in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            if a.is_zero() {
                return Ok(());
            }
            prop_assert_eq!(lcm(&a, &a), make_monic(&a));
        }

        #[test]
        /// lcm(1, a) = lcm(a, 1) = a, up to a constant factor.
        fn test_lcm_with_one(
            a in ((1..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            if a.is_zero() {
                return Ok(());
            }
            let one = UnivariatePolynomial::<Zp1091>::one();
            let a_monic = make_monic(&a);
            prop_assert_eq!(lcm(&one, &a), a_monic.clone());
            prop_assert_eq!(lcm(&a, &one), a_monic);
        }

        #[test]
        /// lcm(0, a) = lcm(a, 0) = 0: zero has no nonzero multiple in common with anything.
        fn test_lcm_with_zero(
            a in ((0..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let zero = UnivariatePolynomial::<Zp1091>::zero();
            prop_assert_eq!(lcm(&zero, &a), zero.clone());
            prop_assert_eq!(lcm(&a, &zero), zero);
        }

        #[test]
        /// xgcd(a, b) returns gcd(a, b) with cofactors satisfying u*a + v*b = gcd(a, b).
        fn test_xgcd_cofactors_witness_the_gcd(
            a in ((0..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=50usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let (g, u, v) = xgcd(&a, &b);
            prop_assert_eq!(&g, &gcd(&a, &b));
            prop_assert_eq!(&(&u * &a) + &(&v * &b), g);
        }

        #[test]
        /// The halted sequence's remainder is below the bound and lies in the ideal (a, b).
        fn test_partial_bezout_halts_below_the_bound(
            b in ((0..=20usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            bound in 1..=10u32) {
            // a = x^{2*bound}, the shape the key equation uses, so deg a >= bound holds.
            let mut coefficients = vec![Zp1091::zero(); (2 * bound + 1) as usize];
            coefficients[(2 * bound) as usize] = Zp1091::one();
            let a = UnivariatePolynomial::new(&coefficients);

            let (v, r) = partial_bezout(&a, &b, bound);
            prop_assert!(r.is_zero() || r.degree() < bound);
            prop_assert!((&(&r - &(&v * &b)) % &a).is_zero());
        }

        #[test]
        // gcd(a,b)= gcd(a,b+ra) for any polynomial r.
        fn test_gcd_is_linear_combination(
            a in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            b in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>)),
            r in ((0..=100usize).prop_map(PolynomialParams::from).prop_flat_map(any_with::<UnivariatePolynomial<Zp1091>>))) {
            let gcd_ab = gcd(&a, &b);
            let gcd_a_b_plus_ra = gcd(&a, &(b + &a * &r));
            prop_assert_eq!(gcd_ab, gcd_a_b_plus_ra);
        }
    }

    mod half {
        use super::*;
        use crate::fields::{Bn254Fr, KoalaBear, PrimeFieldElement64, Zp18446744069414584321};
        use crate::poly::univariate::gcd::{
            gcd_classical_unstable, gcd_half_unstable, gcd_half_with_base_case_unstable,
            half_gcd_crossover, reduce, signed_degree, transition_for, Transition,
            HALF_GCD_BASE_CASE,
        };
        use rand::{prelude::StdRng, SeedableRng};

        type Gf2 = PrimeFieldElement64<2>;
        type Gf3 = PrimeFieldElement64<3>;

        /// Every polynomial of degree at most `max_degree` over a field of `order` elements.
        fn all_polynomials<F: FiniteField>(
            max_degree: usize,
            order: u64,
        ) -> Vec<UnivariatePolynomial<F>> {
            let slots = max_degree + 1;
            let total = order.pow(slots as u32);
            let mut out = Vec::with_capacity(total as usize);
            for mut index in 0..total {
                let mut coefficients = Vec::with_capacity(slots);
                for _ in 0..slots {
                    let digit = index % order;
                    index /= order;
                    let mut value = F::zero();
                    for _ in 0..digit {
                        value += F::one();
                    }
                    coefficients.push(value);
                }
                out.push(UnivariatePolynomial::new(&coefficients));
            }
            out
        }

        /// The transition matrix's contract: it lands on a consecutive pair of the remainder
        /// sequence, and it lands on the *last* one above the boundary.
        fn assert_transition_contract<F: FiniteField>(
            a: &UnivariatePolynomial<F>,
            b: &UnivariatePolynomial<F>,
            budget: i64,
        ) {
            let fast = transition_for(a, b, budget);
            let target = signed_degree(a) - budget;
            let (fc, fd) = fast.apply(a, b);
            // The pair the recursion lifts from its truncations is the matrix's pair, with or
            // without the matrix being built.
            for want_matrix in [true, false] {
                let reduced = reduce(a, b, budget, HALF_GCD_BASE_CASE, want_matrix);
                assert_eq!(
                    (&reduced.c, &reduced.d),
                    (&fc, &fd),
                    "the lifted pair is not M * (a, b) on a = {a}, b = {b}, budget = {budget}, \
                     want_matrix = {want_matrix}"
                );
                assert_eq!(reduced.matrix.is_some(), want_matrix);
            }
            let (mut sc, mut sd) = (a.clone(), b.clone());
            while signed_degree(&sd) >= target {
                let remainder = &sc % &sd;
                sc = sd;
                sd = remainder;
            }
            assert_eq!(
                (&fc, &fd),
                (&sc, &sd),
                "the recursion and classical Euclid reached different pairs on \
                 a = {a}, b = {b}, budget = {budget}"
            );
            if signed_degree(b) >= target {
                assert!(
                    signed_degree(&fc) >= target,
                    "the pair overshot: deg c = {} is below the target {target} on a = {a}, b = {b}",
                    signed_degree(&fc)
                );
                assert!(
                    signed_degree(&fd) < target,
                    "the pair undershot: deg d = {} is not below the target {target} on \
                     a = {a}, b = {b}",
                    signed_degree(&fd)
                );
            }
        }

        // Every pair of degree at most five over GF(2) agrees with classical Euclid.
        #[test]
        fn test_half_gcd_agrees_exhaustively_over_gf2() {
            let polynomials = all_polynomials::<Gf2>(5, 2);
            let mut checked = 0;
            for a in &polynomials {
                for b in &polynomials {
                    assert_eq!(
                        gcd_half_unstable(a, b),
                        gcd_classical_unstable(a, b),
                        "half-GCD disagrees on a = {a}, b = {b}"
                    );
                    checked += 1;
                }
            }
            assert_eq!(checked, 64 * 64, "every pair of the enumeration was tried");
        }

        // Every pair of degree at most three over GF(3) agrees with classical Euclid.
        #[test]
        fn test_half_gcd_agrees_exhaustively_over_gf3() {
            let polynomials = all_polynomials::<Gf3>(3, 3);
            for a in &polynomials {
                for b in &polynomials {
                    assert_eq!(
                        gcd_half_unstable(a, b),
                        gcd_classical_unstable(a, b),
                        "half-GCD disagrees on a = {a}, b = {b}"
                    );
                }
            }
        }

        // The transition reaches the last pair above the degree boundary for every small GF(2) pair.
        #[test]
        fn test_the_transition_contract_holds_exhaustively_over_gf2() {
            let polynomials = all_polynomials::<Gf2>(5, 2);
            for a in &polynomials {
                if a.is_zero() {
                    continue;
                }
                for b in &polynomials {
                    for budget in 0..=signed_degree(a) {
                        assert_transition_contract(a, b, budget);
                    }
                }
            }
        }

        // With base cases of one to three degrees, every small GF(2) pair and budget recurses, and
        // both the lifted pair and the matrix land where classical Euclid does.
        #[test]
        fn test_the_recursion_matches_euclid_exhaustively_over_gf2_with_tiny_base_cases() {
            let polynomials = all_polynomials::<Gf2>(6, 2);
            for base_case in 1..=3 {
                for a in &polynomials {
                    for b in &polynomials {
                        assert_eq!(
                            gcd_half_with_base_case_unstable(a, b, base_case as u32),
                            gcd_classical_unstable(a, b),
                            "half-GCD disagrees on a = {a}, b = {b}, base case {base_case}"
                        );
                        if a.is_zero() {
                            continue;
                        }
                        for budget in 0..=signed_degree(a) {
                            let target = signed_degree(a) - budget;
                            let (mut sc, mut sd) = (a.clone(), b.clone());
                            while signed_degree(&sd) >= target {
                                let remainder = &sc % &sd;
                                sc = sd;
                                sd = remainder;
                            }
                            let with = reduce(a, b, budget, base_case, true);
                            let without = reduce(a, b, budget, base_case, false);
                            let context =
                                format!("a = {a}, b = {b}, budget {budget}, base {base_case}");
                            assert_eq!((&with.c, &with.d), (&sc, &sd), "{context}");
                            assert_eq!((&without.c, &without.d), (&sc, &sd), "{context}");
                            let matrix = with.matrix.expect("asked for");
                            assert_eq!(matrix.apply(a, b), (sc, sd), "{context}");
                        }
                    }
                }
            }
        }

        // Stepping a transition in place equals composing it with the elementary step matrix.
        #[test]
        fn test_push_step_equals_composing_with_the_step() {
            let mut rng = StdRng::seed_from_u64(0x194_57e9);
            // The last pair's quotient passes KoalaBear's Karatsuba base case, so it takes the
            // allocating product rather than the in-place schoolbook subtraction.
            for (quotient_degree, entry_degree) in [(0, 0), (1, 5), (3, 2), (8, 40), (60, 70)] {
                let mut matrix = Transition::<KoalaBear>::identity();
                for _ in 0..3 {
                    matrix = Transition::step(&UnivariatePolynomial::rand(entry_degree, &mut rng))
                        .compose(&matrix);
                }
                let quotient = UnivariatePolynomial::rand(quotient_degree, &mut rng);
                let expected = Transition::step(&quotient).compose(&matrix);
                matrix.push_step(&quotient);
                assert_eq!(matrix.rows, expected.rows);
            }
        }

        // The public gcd agrees with classical Euclid on either side of the wide-field crossover,
        // where it switches routes, on coprime pairs and with a planted common factor.
        #[test]
        fn test_gcd_agrees_with_euclid_across_its_dispatch() {
            type F = Bn254Fr;
            let crossover = u64::from(half_gcd_crossover::<F>());
            let mut rng = StdRng::seed_from_u64(0x194_d15);
            let shared = UnivariatePolynomial::<F>::rand(13, &mut rng);
            for degree in [crossover - 1, crossover, crossover + 1] {
                // `b` sets the smaller degree, which is what the dispatch reads.
                let a = UnivariatePolynomial::<F>::rand(degree + 5, &mut rng);
                let b = UnivariatePolynomial::<F>::rand(degree, &mut rng);
                assert_eq!(
                    gcd(&a, &b),
                    gcd_classical_unstable(&a, &b),
                    "degree {degree}"
                );
                let (f, g) = (&a * &shared, &b * &shared);
                assert_eq!(gcd(&f, &g), make_monic(&shared), "degree {degree}, planted");
            }
        }

        // Recursive half-GCD agrees with Euclid across three coefficient widths and degree gaps.
        #[test]
        fn test_half_gcd_agrees_above_the_base_case() {
            check_recursive_pairs::<KoalaBear>();
            check_recursive_pairs::<Zp18446744069414584321>();
            check_recursive_pairs::<Bn254Fr>();
        }

        fn check_recursive_pairs<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(0x194);
            for degree in [
                HALF_GCD_BASE_CASE + 1,
                HALF_GCD_BASE_CASE + 2,
                2 * HALF_GCD_BASE_CASE,
                2 * HALF_GCD_BASE_CASE + 1,
                4 * HALF_GCD_BASE_CASE + 3,
            ] {
                for offset in [0, 1, 7] {
                    let a = UnivariatePolynomial::<F>::rand(degree as u64, &mut rng);
                    let b = UnivariatePolynomial::<F>::rand((degree - offset) as u64, &mut rng);
                    assert_transition_contract(&a, &b, degree / 2);
                    assert_eq!(
                        gcd_half_unstable(&a, &b),
                        gcd_classical_unstable(&a, &b),
                        "half-GCD disagrees at degree {degree} against {}",
                        degree - offset
                    );
                    // And with a planted common factor, so the answer is not almost always one.
                    let shared = UnivariatePolynomial::<F>::rand(11, &mut rng);
                    let f = &a * &shared;
                    let g = &b * &shared;
                    assert_eq!(
                        gcd_half_unstable(&f, &g),
                        gcd_classical_unstable(&f, &g),
                        "half-GCD disagrees with a planted factor at degree {degree}"
                    );
                }
            }
        }

        // Half-GCD matches Euclid for zero, constant, equal, divisible, and repeated-factor inputs.
        #[test]
        fn test_half_gcd_handles_the_degenerate_sequences() {
            let mut rng = StdRng::seed_from_u64(0x194_dead);
            let big = 3 * HALF_GCD_BASE_CASE;
            let a = UnivariatePolynomial::<Zp13>::rand(big as u64, &mut rng);
            let zero = UnivariatePolynomial::<Zp13>::zero();
            let one = UnivariatePolynomial::<Zp13>::one();

            // Zero and constant arguments.
            assert_eq!(
                gcd_half_unstable(&a, &zero),
                gcd_classical_unstable(&a, &zero)
            );
            assert_eq!(
                gcd_half_unstable(&zero, &a),
                gcd_classical_unstable(&zero, &a)
            );
            assert_eq!(gcd_half_unstable(&zero, &zero), zero);
            assert_eq!(gcd_half_unstable(&a, &one), one);

            // Equal arguments, and one a multiple of the other: the quotient sequence is one step.
            assert_eq!(gcd_half_unstable(&a, &a), gcd_classical_unstable(&a, &a));
            let multiple = &a * &UnivariatePolynomial::<Zp13>::rand(17, &mut rng);
            assert_eq!(
                gcd_half_unstable(&multiple, &a),
                gcd_classical_unstable(&multiple, &a)
            );

            // A repeated factor, which makes the sequence degenerate late rather than early.
            let factor = UnivariatePolynomial::<Zp13>::rand(9, &mut rng);
            let squared = &factor * &factor;
            let f = &squared * &UnivariatePolynomial::<Zp13>::rand(big as u64, &mut rng);
            let g = &squared * &UnivariatePolynomial::<Zp13>::rand(big as u64 + 3, &mut rng);
            assert_eq!(gcd_half_unstable(&f, &g), gcd_classical_unstable(&f, &g));

            // Odd and even degrees straddling the base case, where the halving's parity changes.
            for degree in (HALF_GCD_BASE_CASE - 2)..=(HALF_GCD_BASE_CASE + 2) {
                let f = UnivariatePolynomial::<Zp13>::rand(degree as u64, &mut rng);
                let g = UnivariatePolynomial::<Zp13>::rand((degree - 1) as u64, &mut rng);
                assert_eq!(
                    gcd_half_unstable(&f, &g),
                    gcd(&f, &g),
                    "half-GCD disagrees at degree {degree}"
                );
            }
        }
    }

    mod bezout {
        use super::*;
        use crate::fields::{Bn254Fr, KoalaBear, PrimeFieldElement64, Zp18446744069414584321};
        use crate::poly::univariate::gcd::{
            partial_bezout_classical_unstable, partial_bezout_half_crossover,
            partial_bezout_half_unstable, partial_bezout_half_with_base_case, signed_degree,
            xgcd_carries_u_below, xgcd_classical_unstable, xgcd_half_crossover, xgcd_half_unstable,
            xgcd_half_with_base_case, HALF_GCD_BASE_CASE,
        };
        use rand::{prelude::StdRng, SeedableRng};

        type Gf2 = PrimeFieldElement64<2>;

        /// Every polynomial over GF(2) of degree at most `max_degree`.
        fn all_gf2(max_degree: usize) -> Vec<UnivariatePolynomial<Gf2>> {
            (0..1u64 << (max_degree + 1))
                .map(|bits| {
                    let coefficients: Vec<Gf2> = (0..=max_degree)
                        .map(|i| Gf2::new((bits >> i) & 1))
                        .collect();
                    UnivariatePolynomial::new(&coefficients)
                })
                .collect()
        }

        /// Both routes agree exactly, and the half route's cofactors witness its answers.
        fn assert_routes_agree<F: FiniteField>(
            a: &UnivariatePolynomial<F>,
            b: &UnivariatePolynomial<F>,
            bound: u32,
        ) {
            let classical = xgcd_classical_unstable(a, b);
            let half = xgcd_half_unstable(a, b);
            assert_eq!(half, classical, "xgcd routes disagree on a = {a}, b = {b}");
            let (g, u, v) = half;
            assert_eq!(
                &(&u * a) + &(&v * b),
                g,
                "u*a + v*b != g on a = {a}, b = {b}"
            );
            assert_eq!(g, gcd(a, b));

            let classical = partial_bezout_classical_unstable(a, b, bound);
            let half = partial_bezout_half_unstable(a, b, bound);
            assert_eq!(
                half, classical,
                "partial_bezout routes disagree on a = {a}, b = {b}, bound {bound}"
            );
        }

        // Over every GF(2) pair of degree at most four, base cases of one to three make both
        // half-GCD Bezout routes recurse, and each returns exactly what classical Euclid does.
        #[test]
        fn test_bezout_routes_match_euclid_exhaustively_over_gf2_with_tiny_base_cases() {
            let polynomials = all_gf2(4);
            for base_case in 1..=3 {
                for a in &polynomials {
                    for b in &polynomials {
                        let context = format!("a = {a}, b = {b}, base {base_case}");
                        assert_eq!(
                            xgcd_half_with_base_case(a, b, base_case),
                            xgcd_classical_unstable(a, b),
                            "xgcd: {context}"
                        );
                        for bound in 0..=6 {
                            assert_eq!(
                                partial_bezout_half_with_base_case(a, b, bound, base_case),
                                partial_bezout_classical_unstable(a, b, bound),
                                "partial_bezout: {context}, bound {bound}"
                            );
                        }
                    }
                }
            }
        }

        // Above the base case, on three element widths, the half-GCD Bezout routes agree with
        // classical Euclid on coprime pairs, planted common factors and either operand larger.
        #[test]
        fn test_bezout_routes_agree_above_the_base_case() {
            check_recursive_bezout::<KoalaBear>();
            check_recursive_bezout::<Zp18446744069414584321>();
            check_recursive_bezout::<Bn254Fr>();
        }

        // Classical xgcd carries `u` below a width-tiered degree and divides it out above; on
        // either side it returns exactly what half-GCD does, with cofactors that witness the gcd.
        #[test]
        fn test_classical_xgcd_agrees_on_either_side_of_carrying_u() {
            check_carry_boundary::<KoalaBear>();
            check_carry_boundary::<Zp18446744069414584321>();
            check_carry_boundary::<Bn254Fr>();
        }

        fn check_carry_boundary<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(0x2565);
            let threshold = u64::from(xgcd_carries_u_below::<F>());
            for degree in [threshold - 1, threshold, threshold + 1] {
                for offset in [0, 1, 5] {
                    let a = UnivariatePolynomial::<F>::rand(degree + offset, &mut rng);
                    let b = UnivariatePolynomial::<F>::rand(degree, &mut rng);
                    assert_routes_agree(&a, &b, 0);
                    assert_routes_agree(&b, &a, 0);
                }
            }
        }

        fn check_recursive_bezout<F: FiniteField>() {
            let mut rng = StdRng::seed_from_u64(0x815);
            for degree in [
                HALF_GCD_BASE_CASE + 1,
                2 * HALF_GCD_BASE_CASE + 1,
                4 * HALF_GCD_BASE_CASE + 3,
            ] {
                let degree = degree as u64;
                for offset in [0, 1, 7] {
                    let a = UnivariatePolynomial::<F>::rand(degree, &mut rng);
                    let b = UnivariatePolynomial::<F>::rand(degree - offset, &mut rng);
                    for bound in [0, 1, degree as u32 / 3, degree as u32 / 2, degree as u32] {
                        assert_routes_agree(&a, &b, bound);
                        assert_routes_agree(&b, &a, bound);
                    }
                    let shared = UnivariatePolynomial::<F>::rand(23, &mut rng);
                    let (f, g) = (&a * &shared, &b * &shared);
                    assert_routes_agree(&f, &g, degree as u32 / 2);
                }
            }
        }

        // The key-equation shape (x^{2n}, S) halted at n, which is how Berlekamp-Massey and
        // Reed-Solomon decoding call it, agrees with classical Euclid at sizes that recurse.
        #[test]
        fn test_partial_bezout_agrees_on_the_key_equation_shape() {
            type F = Zp18446744069414584321;
            let mut rng = StdRng::seed_from_u64(0x815_4e7);
            for n in [70u32, 129, 300] {
                let mut power = vec![F::zero(); 2 * n as usize + 1];
                power[2 * n as usize] = F::one();
                let a = UnivariatePolynomial::new(&power);
                let s = UnivariatePolynomial::<F>::rand(u64::from(2 * n - 1), &mut rng);
                let (v, r) = partial_bezout_half_unstable(&a, &s, n);
                assert_eq!(
                    (v.clone(), r.clone()),
                    partial_bezout_classical_unstable(&a, &s, n)
                );
                assert!(signed_degree(&r) < i64::from(n));
                assert!((&(&r - &(&v * &s)) % &a).is_zero());
            }
        }

        // Zero, constant, equal and divisible operands take the same degenerate sequences on both
        // routes, including bounds above both degrees.
        #[test]
        fn test_bezout_routes_agree_on_degenerate_inputs() {
            type F = Zp13;
            let mut rng = StdRng::seed_from_u64(0x815_dead);
            let big = 3 * HALF_GCD_BASE_CASE as u64;
            let a = UnivariatePolynomial::<F>::rand(big, &mut rng);
            let zero = UnivariatePolynomial::<F>::zero();
            let seven = UnivariatePolynomial::<F>::new(&[F::new(7)]);
            let multiple = &a * &UnivariatePolynomial::<F>::rand(17, &mut rng);
            let factor = UnivariatePolynomial::<F>::rand(9, &mut rng);
            let squared = &factor * &factor;
            let f = &squared * &UnivariatePolynomial::<F>::rand(big, &mut rng);
            let g = &squared * &UnivariatePolynomial::<F>::rand(big + 3, &mut rng);
            let pairs = [
                (&a, &zero),
                (&zero, &a),
                (&zero, &zero),
                (&a, &seven),
                (&seven, &a),
                (&a, &a),
                (&multiple, &a),
                (&a, &multiple),
                (&f, &g),
            ];
            for (x, y) in pairs {
                for bound in [0, 1, 5, big as u32 / 2, big as u32, big as u32 + 40, 1000] {
                    assert_routes_agree(x, y, bound);
                }
            }
        }

        // The public entry points agree with classical Euclid on either side of their dispatch.
        #[test]
        fn test_bezout_entry_points_agree_across_their_dispatch() {
            type F = Bn254Fr;
            let mut rng = StdRng::seed_from_u64(0x0815_0d15);
            let crossover = u64::from(xgcd_half_crossover::<F>());
            for degree in [crossover - 1, crossover, crossover + 1] {
                // `b` sets the smaller degree, which is what the dispatch reads.
                let a = UnivariatePolynomial::<F>::rand(degree + 3, &mut rng);
                let b = UnivariatePolynomial::<F>::rand(degree, &mut rng);
                assert_eq!(
                    xgcd(&a, &b),
                    xgcd_classical_unstable(&a, &b),
                    "degree {degree}"
                );
            }
            let crossover = u64::from(partial_bezout_half_crossover::<F>());
            for span in [crossover - 1, crossover, crossover + 1] {
                // (x^{2n}, S) halted at n - 1 spans deg S - (n - 1) = n degrees.
                let mut power = vec![F::zero(); 2 * span as usize + 1];
                power[2 * span as usize] = F::one();
                let x_power = UnivariatePolynomial::new(&power);
                let s = UnivariatePolynomial::<F>::rand(2 * span - 1, &mut rng);
                let bound = span as u32 - 1;
                assert_eq!(
                    partial_bezout(&x_power, &s, bound),
                    partial_bezout_classical_unstable(&x_power, &s, bound),
                    "span {span}"
                );
            }
        }
    }
}
