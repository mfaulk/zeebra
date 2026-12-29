//! The balanced product tree of `prod (x - x_i)`, and the two algorithms built on it.
//!
//! #162 stage 2. Stage 1 took arbitrary-point interpolation from `O(n^3)` to `O(n^2)` by building
//! the numerator product once; this takes it below quadratic, and adds the multipoint evaluation
//! that `fft::evaluate` cannot do because its domain must be geometric.
//!
//! # Why this could not be written until #193
//!
//! Multipoint evaluation by simultaneous remaindering costs, summed over the tree's levels,
//!
//! ```text
//!   sum_k 2^k * D(n / 2^k)
//! ```
//!
//! where `D(d)` is the cost of dividing by a modulus of degree `d`. With `D(d) = d^2` that sum is
//! `n^2 * sum_k 2^-k = O(n^2)` — the top level alone is `(n/2)^2` twice — so the tree bought a
//! constant factor of about two over `n` Horner evaluations and **did not move the exponent at
//! all**. The whole construction was asymptotically pointless while division was long division.
//!
//! #193 made division `O(M(d))`, and `M` is Karatsuba since #231, so the sum telescopes to
//! `O(M(n)) = O(n^1.585)`. Every node's division is the balanced shape #193's crossover is read
//! off — a modulus of degree `d` into a remainder of degree below `2d` — so the top levels take the
//! Newton route and the small nodes near the leaves fall back to long division on their own.
//!
//! **The exponent this reaches is the multiplication exponent, not 1.** #162's acceptance asked for
//! "near 1", which needs the transform; the transform needs a `2^k`-th root of unity, hence
//! [`crate::KnownOrder`] and randomness, which the same issue's Scope rules out ("`KnownOrder` is
//! not required ... the bound should stay `FiniteField`"). #559 settled those competing
//! requirements in favour of the bound: the criterion now asks for the multiplication exponent,
//! which the measured ~1.6 meets. Everything here needs nothing of the field but a ring. The
//! transform arm (#606) is [`super::transform_tree`], beside this path rather than replacing it:
//! the public entry points dispatch to it (#783) when the field's
//! [`FiniteField::transform_root_of_unity`] serves the domain, and this tree is the fallback —
//! Mersenne-31 has two-adicity 1, so Karatsuba is the only route that field has.
//!
//! # The three algorithms
//!
//! Writing `M_v` for the product at node `v`:
//!
//! - **Build.** Leaves are `x - x_i`; a node is the product of its children. `sum_k 2^k M(n/2^k)`
//!   is geometric in Karatsuba's exponent, so the whole build is `O(M(n))`.
//! - **Evaluation.** Push `f mod M_v` down: a child's remainder is the parent's remainder modulo
//!   the child's product, because `M_child` divides `M_parent`. At a leaf the modulus is linear, so
//!   the remainder is the constant `f(x_i)`.
//! - **Interpolation**, as the transposed form. With `c_i = y_i / M'(x_i)` — and `M'(x_i)` is
//!   `prod_{j != i} (x_i - x_j)`, so one evaluation of the derivative supplies every denominator —
//!   the interpolant is `sum_i c_i * M/(x - x_i)`, which the tree accumulates upward as
//!   `T_parent = T_left * M_right + T_right * M_left`.
//!
//! The derivative is the **formal** one, which matters when `n` reaches the characteristic: over
//! GF(7) with seven points `M` has degree 7 and `M'` loses its leading term. The identity survives
//! anyway, because `M'(x_i) = prod_{j != i}(x_i - x_j)` holds in any commutative ring — every other
//! term of `M' = sum_k prod_{j != k}(x - x_j)` carries the factor `(x_i - x_i)`.

use crate::{
    fields::batch_invert,
    poly::univariate::{
        div_with_remainder::rem_monic_into,
        product::{multiply_into_in, ProductCache},
        transform_tree::{Entry, Level},
        Polynomial, TransformKernel, TransformTree, UnivariatePolynomial,
    },
    FiniteField,
};

/// Point counts above which [`interpolate`] builds a tree, per element width: at most 4 bytes, 5
/// to 8, wider.
///
/// Measured by `examples/subproduct_crossover.rs`, not derived. #162 read 64 / 128 / 128 off a tree
/// that allocated a polynomial per node, 37 bytes per point against the quadratic form's 5. #2561
/// stored its levels flat, and #2583 re-swept every `n` from 20 to 300 on an M4 Pro: the tree now
/// wins from 29 points over KoalaBear and 38 over Mersenne-31, and from 26 over Goldilocks and 23
/// over `2^64 - 59`, so aarch64 takes 40 and 28, the first sizes past which every field's tree is
/// ahead by more than 3%. x86 keeps #162's values until the bench host re-reads them. The wide
/// tier was not re-swept.
#[cfg(target_arch = "aarch64")]
const TREE_CROSSOVER: [usize; 3] = [40, 28, 128];
#[cfg(not(target_arch = "aarch64"))]
const TREE_CROSSOVER: [usize; 3] = [64, 128, 128];

/// The measured interpolation crossover for `F`, the single source of truth for that dispatch.
///
/// Three tiers for the same reason `karatsuba_base_case` has three. Both arms' cost is field
/// multiplications in roughly the same proportion, so widening the element scales the two sides
/// together and the crossing moves much less than that base case's 12x or #193's 8x.
pub(crate) fn tree_crossover<F: FiniteField>() -> usize {
    TREE_CROSSOVER[width_tier::<F>()]
}

/// Point counts above which [`multipoint_evaluate`] builds a tree instead of running Horner at
/// each point, per element width as [`TREE_CROSSOVER`].
///
/// Separate from interpolation's since #2583: once the tree stopped allocating per node, the two
/// crossings came apart. Interpolation's quadratic form does `n^2` work in two passes; Horner's
/// `n^2` is one tight loop, so the tree has to be larger before it pays — 49 points over
/// Mersenne-31, 41 over KoalaBear, 39 over Goldilocks, 30 over `2^64 - 59` on an M4 Pro. aarch64
/// takes 52 and 40, where every field's tree is ahead by more than 3%; x86 keeps the shared
/// 64 / 128 until the bench host re-reads it.
#[cfg(target_arch = "aarch64")]
const EVALUATION_CROSSOVER: [usize; 3] = [52, 40, 128];
#[cfg(not(target_arch = "aarch64"))]
const EVALUATION_CROSSOVER: [usize; 3] = [64, 128, 128];

/// The measured multipoint-evaluation crossover for `F`.
pub(crate) fn evaluation_crossover<F: FiniteField>() -> usize {
    EVALUATION_CROSSOVER[width_tier::<F>()]
}

/// `0` for an element of at most 4 bytes, `1` for 5 to 8, `2` wider: the index into the tiered
/// crossovers here.
fn width_tier<F>() -> usize {
    match std::mem::size_of::<F>() {
        0..=4 => 0,
        5..=8 => 1,
        _ => 2,
    }
}

/// The balanced binary tree of the products of `x - x_i`.
///
/// Levels are stored leaves-first, each one flat (a [`Level`]: its nodes' coefficients end to end)
/// rather than as nodes with child pointers: both algorithms sweep a whole level at a time, so the
/// structure is the indexing and costs nothing to represent. A level is two allocations; a
/// polynomial per node made the tree allocate about a million times at 2^16 points (#2561).
///
/// The shape is the top-down halving of the leaves, `n` into `ceil(n/2)` and `floor(n/2)` and so
/// on down, so the nodes of one level differ by at most one leaf (#2596). Halving reaches nodes of
/// one or two leaves at the same depth, so every node above level 1 has exactly two children, at
/// `2j` and `2j + 1` of the level below, and level 1 alone pairs some leaves and carries the rest
/// up unchanged; `pairs` records which. A carried leaf keeps every node a product of exactly the
/// leaves beneath it, which is the invariant both algorithms rest on, and its division is a no-op.
/// The shape this replaced carried the odd node up at the end of every level, so at 43 points the
/// root multiplied a 32-leaf node by an 11-leaf one. At a power of two the two shapes coincide.
///
/// Every node is monic, so each is exactly as long as its degree plus one.
pub(crate) struct SubproductTree<F: FiniteField> {
    /// `levels[0]` holds `x - x_i` at node `i`; the last level holds the single node `M`.
    levels: Vec<Level<F>>,
    /// Level 1's node `j` is the product of leaves `pairs[j]..pairs[j + 1]`, one or two of them.
    pairs: Vec<usize>,
}

/// What one sweep's nodes reuse: the product dispatcher's cache and Karatsuba arena, a buffer for
/// `combine`'s second product, and long division's working array.
#[derive(Default)]
struct Scratch<F: FiniteField> {
    cache: ProductCache<F>,
    product: Vec<F>,
    work: Vec<F>,
}

/// The leaf ranges of level 1's nodes, as boundaries: `n` halved top-down, the larger half first,
/// until every range holds one leaf or two. Empty for a single leaf, which is the root itself.
fn leaf_pairs(n: usize) -> Vec<usize> {
    let mut bounds = vec![0, n];
    while bounds.windows(2).any(|range| range[1] - range[0] > 2) {
        bounds = std::iter::once(0)
            .chain(bounds.windows(2).flat_map(|range| {
                let (low, high) = (range[0], range[1]);
                [low + (high - low).div_ceil(2), high]
            }))
            .collect();
    }
    if n == 1 {
        bounds.clear();
    }
    bounds
}

impl<F: FiniteField> SubproductTree<F> {
    /// Build the tree over the given abscissae.
    ///
    /// # Panics
    /// If `points` is empty. Duplicate abscissae are **not** rejected here: the tree is well
    /// defined over them and [`evaluate`](Self::evaluate) is still correct; it is interpolation
    /// that cannot proceed, and [`interpolate`] rejects them before reaching this.
    pub(crate) fn build(points: &[F]) -> Self {
        assert!(
            !points.is_empty(),
            "a subproduct tree needs at least one point"
        );

        let mut leaves = Level::zeroed(std::iter::repeat_n(2, points.len()));
        for (i, x) in points.iter().enumerate() {
            leaves.node_mut(i).copy_from_slice(&[x.neg(), F::one()]);
        }
        let pairs = leaf_pairs(points.len());
        let mut tree = Self {
            levels: vec![leaves],
            pairs,
        };
        let mut scratch = Scratch::default();

        while tree.top().nodes() > 1 {
            let level = tree.levels.len();
            let below = tree.top();
            let nodes = match level {
                1 => tree.pairs.len() - 1,
                _ => below.nodes() / 2,
            };
            let mut above = Level::zeroed((0..nodes).map(|j| {
                tree.children(level, j)
                    .map(|c| below.node_len(c) - 1)
                    .sum::<usize>()
                    + 1
            }));
            for j in 0..nodes {
                let out = above.node_mut(j);
                let children = tree.children(level, j);
                match children.len() {
                    2 => multiply_into_in(
                        below.node(children.start),
                        below.node(children.start + 1),
                        out,
                        &mut scratch.cache,
                    ),
                    _ => out.copy_from_slice(below.node(children.start)),
                }
            }
            tree.levels.push(above);
        }

        tree
    }

    /// The highest level built so far.
    fn top(&self) -> &Level<F> {
        self.levels.last().expect("a tree always has a leaf level")
    }

    /// The children, in level `level - 1`, of node `j` at `level`.
    fn children(&self, level: usize, j: usize) -> std::ops::Range<usize> {
        match level {
            1 => self.pairs[j]..self.pairs[j + 1],
            _ => 2 * j..2 * j + 2,
        }
    }

    /// `M = prod (x - x_i)`, the root, as its coefficients.
    pub(crate) fn root(&self) -> &[F] {
        self.top().node(0)
    }

    /// `f` evaluated at every abscissa, in the order they were supplied.
    ///
    /// Simultaneous remaindering: a child's remainder is the parent's remainder modulo the child's
    /// product, which is sound because `M_child` divides `M_parent`. The initial reduction by `M`
    /// is what bounds every later division's dividend, and is a no-op when `deg f < n`.
    pub(crate) fn evaluate(&self, f: &UnivariatePolynomial<F>) -> Vec<F> {
        let top = self.levels.len() - 1;
        let mut scratch = Scratch::default();
        // A remainder modulo a node has one coefficient fewer than the node, and every remainder
        // is stored at that length, high-order zeros included.
        let mut current = Level::zeroed(std::iter::once(self.root().len() - 1));
        rem_monic_into(
            f.coefficients(),
            self.root(),
            current.node_mut(0),
            &mut scratch.work,
        );

        for level in (0..top).rev() {
            let below = &self.levels[level];
            let mut next = Level::zeroed((0..below.nodes()).map(|j| below.node_len(j) - 1));
            for node in 0..current.nodes() {
                let remainder = current.node(node);
                for child in self.children(level + 1, node) {
                    rem_monic_into(
                        remainder,
                        below.node(child),
                        next.node_mut(child),
                        &mut scratch.work,
                    );
                }
            }
            current = next;
        }

        // Every leaf modulus is linear, so each remainder is the single coefficient `f(x_i)`, and
        // the level is the values.
        current.into_coefficients()
    }

    /// `sum_i c_i * M/(x - x_i)`, accumulated upward.
    ///
    /// `T_parent = T_left * M_right + T_right * M_left`, which at a pair of leaves is
    /// `c_j (x - x_{j+1}) + c_{j+1} (x - x_j)` and at the root is the whole sum. Each `T_v` is
    /// stored at `deg M_v` coefficients, high-order zeros included.
    ///
    /// # Panics
    /// If `scaled` does not have one entry per leaf.
    pub(crate) fn combine(&self, scaled: &[F]) -> UnivariatePolynomial<F> {
        assert_eq!(
            scaled.len(),
            self.levels[0].nodes(),
            "the coefficient vector must have one entry per abscissa"
        );

        let mut current = Level::of_constants(scaled.to_vec());
        let mut scratch = Scratch::default();

        for (level, below) in self.levels[..self.levels.len() - 1].iter().enumerate() {
            let parents = &self.levels[level + 1];
            let mut above = Level::zeroed((0..parents.nodes()).map(|j| parents.node_len(j) - 1));
            for j in 0..parents.nodes() {
                let children = self.children(level + 1, j);
                let (left, right) = (children.start, children.start + 1);
                let out = above.node_mut(j);
                if children.len() == 2 {
                    multiply_into_in(
                        current.node(left),
                        below.node(right),
                        out,
                        &mut scratch.cache,
                    );
                    scratch.product.resize(out.len(), F::zero());
                    multiply_into_in(
                        current.node(right),
                        below.node(left),
                        &mut scratch.product,
                        &mut scratch.cache,
                    );
                    for (slot, value) in out.iter_mut().zip(&scratch.product) {
                        *slot += *value;
                    }
                } else {
                    out.copy_from_slice(current.node(left));
                }
            }
            current = above;
        }

        UnivariatePolynomial::from_coefficients(current.into_coefficients())
    }
}

/// The formal derivative.
///
/// Formal rather than "the derivative over a field of characteristic zero": a term's coefficient is
/// multiplied by its exponent *in `F`*, so over GF(7) the `x^7` term vanishes. That is the right
/// thing here — see the module comment on why `M'(x_i)` is still the product of differences.
pub(crate) fn derivative<F: FiniteField>(
    polynomial: &UnivariatePolynomial<F>,
) -> UnivariatePolynomial<F> {
    let coefficients = polynomial.coefficients();
    if coefficients.len() <= 1 {
        return UnivariatePolynomial::zero();
    }
    let derived: Vec<F> = coefficients
        .iter()
        .enumerate()
        .skip(1)
        .map(|(exponent, coefficient)| *coefficient * F::new(exponent as u64))
        .collect();
    UnivariatePolynomial::new(&derived)
}

/// `f` evaluated at every point of an arbitrary set, in `O(M(n) log n)` rather than `O(n^2)`.
///
/// This is what `fft::evaluate` cannot do: the transform's domain must be the geometric
/// `1, w, w^2, ...`, and an evaluation–interpolation resultant (#82) needs an arbitrary set.
///
/// Dispatches on its own measured crossover, `evaluation_crossover`; below it, Horner at each
/// point.
///
/// # Panics
/// If `points` is empty.
pub fn multipoint_evaluate<F: FiniteField>(f: &UnivariatePolynomial<F>, points: &[F]) -> Vec<F> {
    assert!(!points.is_empty(), "nothing to evaluate at");
    if points.len() <= evaluation_crossover::<F>() {
        return points.iter().map(|x| f.eval(x)).collect();
    }
    evaluate_by_tree(f, points)
}

/// The route [`multipoint_evaluate`] takes above [`evaluation_crossover`]: the transform tree where
/// [`TransformKernel::dispatched`] serves the products, the Karatsuba tree otherwise.
fn evaluate_by_tree<F: FiniteField>(f: &UnivariatePolynomial<F>, points: &[F]) -> Vec<F> {
    // The top remainder's Newton products reach twice `len f` when `f` outgrows the root.
    let f_len = f.coefficients().len();
    let max_len = if f_len <= points.len() + 1 {
        points.len() + 1
    } else {
        2 * f_len
    };
    if let Some(kernel) = TransformKernel::dispatched(Entry::Evaluation, points.len(), max_len) {
        return TransformTree::build(points, &kernel).evaluate(f.coefficients());
    }
    SubproductTree::build(points).evaluate(f)
}

/// Interpolate through `points` using the tree. `O(M(n) log n)`.
///
/// Callers should reach this through [`super::lagrange_interpolation::interpolate`], which
/// dispatches on the measured crossover; this is the arm, exposed so the two can be
/// differentially tested at sizes the shipped dispatch would not send here.
///
/// # Panics
/// If `points` is empty, or if two points share an x coordinate.
pub(crate) fn interpolate<F: FiniteField>(points: &[(F, F)]) -> UnivariatePolynomial<F> {
    assert!(!points.is_empty(), "nothing to interpolate");
    super::lagrange_interpolation::assert_distinct_abscissae(points);

    let abscissae: Vec<F> = points.iter().map(|(x, _y)| *x).collect();
    let tree = SubproductTree::build(&abscissae);

    // One evaluation of M' supplies all n denominators, and `batch_invert` turns n inversions into
    // one — the same reason stage 1 forms the product rather than the quotient.
    let mut denominators = tree.evaluate(&derivative(&UnivariatePolynomial::new(tree.root())));
    // No entry is zero: `assert_distinct_abscissae` ruled that out, which is why `batch_invert`'s
    // leave-zeros-alone behaviour cannot silently produce a wrong answer here.
    batch_invert(&mut denominators);

    let scaled: Vec<F> = points
        .iter()
        .zip(&denominators)
        .map(|((_x, y), inverse)| *y * *inverse)
        .collect();
    tree.combine(&scaled)
}

/// Zeros above which [`product_of_factors`] beats the naive fold, per element width as
/// [`TREE_CROSSOVER`]. Measured by `examples/subproduct_crossover.rs`, not derived.
///
/// Separate from [`tree_crossover`] and not reused from it, because the work is different: this
/// builds the tree and returns the root, where interpolation also evaluates the derivative down it
/// and accumulates the transposed form back up.
///
/// #560 measured 256 / 32 / 8 against the allocating tree, where a single 32 would have made the
/// 4-byte fold 1.6x faster than the tree at 64. Against #2561's flat tree, #2583's sweep of every
/// `n` from 20 to 300 on an M4 Pro puts the 4-byte crossing near 23 points, with one exception: 43
/// zeros, whose odd carries leave an unbalanced root product, still favour the fold by 1.2-1.3x.
/// aarch64 takes 48, past it; every size from there to 256 is 1.1-2.9x faster on the tree. The
/// 8-byte tier crosses between 27 and 32 and keeps 32, and x86 keeps #560's values until the
/// bench host re-reads them.
#[cfg(target_arch = "aarch64")]
const FROM_ZEROS_CROSSOVER: [usize; 3] = [48, 32, 8];
#[cfg(not(target_arch = "aarch64"))]
const FROM_ZEROS_CROSSOVER: [usize; 3] = [256, 32, 8];

/// The measured crossover for `F`, the single source of truth for `from_zeros`'s dispatch.
pub(crate) fn from_zeros_crossover<F: FiniteField>() -> usize {
    FROM_ZEROS_CROSSOVER[width_tier::<F>()]
}

/// `prod (x - z)` as the tree's root and nothing else.
///
/// `sum_k 2^k M(n/2^k)` is geometric in Karatsuba's exponent, so this is `O(M(n))` where the naive
/// fold is `O(n^2)` — the fold multiplies a growing product by a two-coefficient operand, which is
/// below every Karatsuba base-case tier, so every one of its steps is the schoolbook loop however
/// large the product has become (#560).
///
/// # Panics
/// If `zeros` is empty; `DensePolynomial::from_zeros` answers that case before reaching here.
pub(crate) fn product_of_factors<F: FiniteField>(zeros: &[F]) -> UnivariatePolynomial<F> {
    UnivariatePolynomial::new(SubproductTree::build(zeros).root())
}

/// [`product_of_factors`], reachable from an example binary so the crossover can be swept.
#[doc(hidden)]
pub fn product_of_factors_unstable<F: FiniteField>(zeros: &[F]) -> UnivariatePolynomial<F> {
    product_of_factors(zeros)
}

/// [`from_zeros_crossover`], reachable from an example binary.
#[doc(hidden)]
pub fn from_zeros_crossover_unstable<F: FiniteField>() -> usize {
    from_zeros_crossover::<F>()
}

/// [`interpolate`], reachable from an example binary so the crossover can be swept.
#[doc(hidden)]
pub fn subproduct_interpolate_unstable<F: FiniteField>(
    points: &[(F, F)],
) -> UnivariatePolynomial<F> {
    interpolate(points)
}

/// The tree arm of [`multipoint_evaluate`], with no dispatch, so the two routes can be measured
/// and differentially tested against each other at every size.
///
/// # Panics
/// If `points` is empty.
#[doc(hidden)]
pub fn subproduct_evaluate_unstable<F: FiniteField>(
    f: &UnivariatePolynomial<F>,
    points: &[F],
) -> Vec<F> {
    assert!(!points.is_empty(), "nothing to evaluate at");
    SubproductTree::build(points).evaluate(f)
}

/// [`multipoint_evaluate`]'s route above [`evaluation_crossover`], forced at every size, so the sweep
/// in `examples/subproduct_crossover.rs` times what the crossover actually chooses between.
///
/// # Panics
/// If `points` is empty.
#[doc(hidden)]
pub fn tree_evaluate_unstable<F: FiniteField>(f: &UnivariatePolynomial<F>, points: &[F]) -> Vec<F> {
    assert!(!points.is_empty(), "nothing to evaluate at");
    evaluate_by_tree(f, points)
}

/// [`tree_crossover`], reachable from an example binary.
#[doc(hidden)]
pub fn tree_crossover_unstable<F: FiniteField>() -> usize {
    tree_crossover::<F>()
}

/// [`evaluation_crossover`], reachable from an example binary.
#[doc(hidden)]
pub fn evaluation_crossover_unstable<F: FiniteField>() -> usize {
    evaluation_crossover::<F>()
}

#[cfg(test)]
mod tests {
    use super::{
        derivative, evaluation_crossover, interpolate, multipoint_evaluate, tree_crossover,
        SubproductTree,
    };
    use crate::{
        fields::{Bn254Fr, Mersenne31, PrimeFieldElement64, Zp7},
        identities::{One, Zero},
        poly::univariate::{
            lagrange_interpolation::interpolate_quadratic as quadratic, Polynomial,
            UnivariatePolynomial,
        },
        FiniteField,
    };
    use rand::{prelude::StdRng, SeedableRng};

    /// `n` distinct abscissae drawn from `rng`, shuffled out of order, with random ordinates.
    fn random_points<F: FiniteField>(n: usize, rng: &mut StdRng) -> Vec<(F, F)> {
        use rand::seq::SliceRandom;
        let mut xs: Vec<F> = Vec::with_capacity(n);
        let mut seen = std::collections::HashSet::new();
        while xs.len() < n {
            let x = F::random(rng);
            if seen.insert(x) {
                xs.push(x);
            }
        }
        xs.shuffle(rng);
        xs.into_iter().map(|x| (x, F::random(rng))).collect()
    }

    /// The root is the product of the linear factors, against the naive fold.
    ///
    /// Against `test_support::product_of_linear_factors` and **not** `from_zeros`, which since
    /// #560 dispatches to this very tree above a crossover — comparing against it would have been
    /// comparing the tree with itself.
    #[test]
    fn test_the_root_is_the_product_of_the_factors() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let mut rng = StdRng::seed_from_u64(0x0016_2001);
        for n in 1..=40usize {
            let xs: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            assert_eq!(
                UnivariatePolynomial::new(SubproductTree::build(&xs).root()),
                crate::test_support::product_of_linear_factors(&xs),
                "n = {}",
                n
            );
        }
    }

    /// `from_zeros` agrees with the naive fold on both sides of its crossover.
    ///
    /// The sizes are derived from the constant, so this keeps covering both arms if it is
    /// re-measured.
    #[test]
    fn test_from_zeros_agrees_with_the_fold_either_side_of_its_crossover() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let crossover = super::from_zeros_crossover::<F>();
        let mut rng = StdRng::seed_from_u64(0x0056_0001);
        for n in [
            1usize,
            crossover / 2,
            crossover,
            crossover + 1,
            2 * crossover,
        ] {
            let xs: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let expected = crate::test_support::product_of_linear_factors(&xs);
            assert_eq!(
                UnivariatePolynomial::<F>::from_zeros(&xs),
                expected,
                "n = {}",
                n
            );
            assert_eq!(super::product_of_factors(&xs), expected, "n = {}", n);
        }
    }

    /// `from_zeros` of nothing is one, which the tree cannot answer because it has no root.
    #[test]
    fn test_from_zeros_of_an_empty_set_is_one() {
        type F = PrimeFieldElement64<2_147_483_647>;
        assert_eq!(
            UnivariatePolynomial::<F>::from_zeros(&[]),
            UnivariatePolynomial::<F>::one()
        );
    }

    /// Every node is the product of exactly the leaves beneath it, which is the invariant both
    /// algorithms rest on and the thing a carried node could break.
    ///
    /// Read off the shape rather than assuming one: a level's nodes cover the leaves in order, each
    /// as many as its degree, so node `j` covers the leaves after those of nodes `0..j`.
    #[test]
    fn test_every_node_is_the_product_of_its_own_leaves() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let mut rng = StdRng::seed_from_u64(0x0016_2002);
        // Odd sizes at several levels, where the carry happens, and 43 (#2596).
        for n in [1usize, 2, 3, 5, 7, 9, 11, 13, 17, 23, 31, 33, 43] {
            let xs: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let tree = SubproductTree::build(&xs);
            for (level, nodes) in tree.levels.iter().enumerate() {
                let mut start = 0;
                for index in 0..nodes.nodes() {
                    let node = UnivariatePolynomial::new(nodes.node(index));
                    let end = start + nodes.node_len(index) - 1;
                    let expected = crate::test_support::product_of_linear_factors(&xs[start..end]);
                    assert_eq!(node, expected, "n = {}, level {}, node {}", n, level, index);
                    start = end;
                }
                assert_eq!(start, n, "n = {}, level {} covers every leaf", n, level);
            }
        }
    }

    /// The tree is balanced: the nodes of one level differ by at most one leaf, so no product is
    /// a large node by a small one. With the odd node carried up at the end of each level, 43 zeros
    /// left a 32-leaf node beside an 11-leaf one under the root, and the root product lost to the
    /// naive fold (#2596).
    #[test]
    fn test_the_nodes_of_a_level_differ_by_at_most_one_leaf() {
        type F = PrimeFieldElement64<2_147_483_647>;
        for n in 1..=300usize {
            let xs: Vec<F> = (0..n as u64).map(F::new).collect();
            let tree = SubproductTree::build(&xs);
            // Level 1 pairs leaves or carries one, so its nodes cover one or two.
            for (level, nodes) in tree.levels.iter().enumerate().skip(1) {
                let leaves: Vec<usize> =
                    (0..nodes.nodes()).map(|j| nodes.node_len(j) - 1).collect();
                let (low, high) = (leaves.iter().min().unwrap(), leaves.iter().max().unwrap());
                assert!(
                    high - low <= 1,
                    "n = {}, level {}: nodes of {:?} leaves",
                    n,
                    level,
                    leaves
                );
            }
        }
    }

    /// Multipoint evaluation agrees with Horner at every point, over a narrow and a wide field.
    #[test]
    fn test_evaluation_agrees_with_horner() {
        fn check<F: FiniteField>(seed: u64, sizes: &[usize]) {
            let mut rng = StdRng::seed_from_u64(seed);
            for &n in sizes {
                let xs: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
                // Degrees above, at and below the point count, since the initial reduction by M is
                // a no-op in one case and real in another.
                for degree in [0u64, 1, (n as u64) / 2, n as u64, 2 * n as u64 + 3] {
                    let f = UnivariatePolynomial::<F>::rand(degree, &mut rng);
                    let tree = SubproductTree::build(&xs);
                    let actual = tree.evaluate(&f);
                    let expected: Vec<F> = xs.iter().map(|x| f.eval(x)).collect();
                    assert_eq!(actual, expected, "n = {}, degree = {}", n, degree);
                }
            }
        }
        check::<Mersenne31>(0x0016_2003, &[1, 2, 3, 5, 8, 13, 16, 31, 64]);
        check::<Bn254Fr>(0x0016_2004, &[1, 2, 3, 7, 16, 17]);
    }

    /// Evaluation handles repeated abscissae, which the tree is well defined over even though
    /// interpolation is not.
    #[test]
    fn test_evaluation_tolerates_repeated_abscissae() {
        type F = Zp7;
        let mut rng = StdRng::seed_from_u64(0x0016_2005);
        let xs: Vec<F> = vec![F::new(3), F::new(1), F::new(3), F::new(0), F::new(1)];
        let f = UnivariatePolynomial::<F>::rand(6, &mut rng);
        let actual = SubproductTree::build(&xs).evaluate(&f);
        let expected: Vec<F> = xs.iter().map(|x| f.eval(x)).collect();
        assert_eq!(actual, expected);
    }

    /// The formal derivative, against hand-computed cases including one where the characteristic
    /// kills the leading term.
    #[test]
    fn test_the_derivative_is_formal() {
        type F = Zp7;
        // 3 + 2x + 5x^2 -> 2 + 10x = 2 + 3x
        let p = UnivariatePolynomial::<F>::new(&[F::new(3), F::new(2), F::new(5)]);
        assert_eq!(
            derivative(&p),
            UnivariatePolynomial::new(&[F::new(2), F::new(3)])
        );
        // A constant differentiates to zero.
        assert_eq!(
            derivative(&UnivariatePolynomial::<F>::lift(&F::new(4))),
            UnivariatePolynomial::zero()
        );
        // x^7 over GF(7) differentiates to zero: 7 = 0 in F.
        let mut coefficients = vec![F::zero(); 8];
        coefficients[7] = F::one();
        assert_eq!(
            derivative(&UnivariatePolynomial::<F>::new(&coefficients)),
            UnivariatePolynomial::zero()
        );
    }

    /// `M'(x_i)` is the product of differences even when `n` reaches the characteristic, which is
    /// the case the formal derivative would be wrong for if the identity did not hold formally.
    #[test]
    fn test_the_derivative_gives_the_product_of_differences_at_the_characteristic() {
        type F = Zp7;
        // All seven elements of GF(7), so deg M = 7 and M' loses its leading term.
        let xs: Vec<F> = (0..7).map(F::new).collect();
        let tree = SubproductTree::build(&xs);
        let values = tree.evaluate(&derivative(&UnivariatePolynomial::new(tree.root())));
        for (i, x_i) in xs.iter().enumerate() {
            let expected = xs
                .iter()
                .enumerate()
                .filter(|(j, _)| *j != i)
                .fold(F::one(), |acc, (_, x_j)| acc * (*x_i - *x_j));
            assert_eq!(values[i], expected, "i = {}", i);
            assert!(!values[i].is_zero());
        }
    }

    /// The tree interpolation agrees with the shipped quadratic one, point for point, over a
    /// narrow field.
    #[test]
    fn test_agrees_with_the_quadratic_form_over_mersenne31() {
        let mut rng = StdRng::seed_from_u64(0x0016_2006);
        for n in 1..=64usize {
            let points = random_points::<Mersenne31>(n, &mut rng);
            assert_eq!(interpolate(&points), quadratic(points.clone()), "n = {}", n);
        }
    }

    /// And over the wide BN254 scalar field.
    #[test]
    fn test_agrees_with_the_quadratic_form_over_bn254() {
        let mut rng = StdRng::seed_from_u64(0x0016_2007);
        for n in 1..=40usize {
            let points = random_points::<Bn254Fr>(n, &mut rng);
            assert_eq!(interpolate(&points), quadratic(points.clone()), "n = {}", n);
        }
    }

    /// The interpolant passes through its points and has degree below n, which is the property
    /// rather than agreement with another implementation.
    #[test]
    fn test_the_interpolant_passes_through_its_points() {
        type F = PrimeFieldElement64<18_446_744_069_414_584_321>;
        let mut rng = StdRng::seed_from_u64(0x0016_2008);
        for n in 1..=48usize {
            let points = random_points::<F>(n, &mut rng);
            let p = interpolate(&points);
            assert!((p.degree() as usize) < n || p.is_zero(), "n = {}", n);
            for (x, y) in &points {
                assert_eq!(p.eval(x), *y, "n = {}", n);
            }
        }
    }

    /// Exhaustive over GF(7): every abscissa subset of size at most three, every ordinate
    /// assignment, agrees with the quadratic form.
    #[test]
    fn test_exhaustive_over_gf7() {
        const Q: u64 = 7;
        for mask in 1u64..(1 << Q) {
            let xs: Vec<Zp7> = (0..Q)
                .filter(|i| mask >> i & 1 == 1)
                .map(Zp7::new)
                .collect();
            let n = xs.len();
            if n > 3 {
                continue;
            }
            for code in 0..Q.pow(n as u32) {
                let points: Vec<(Zp7, Zp7)> = xs
                    .iter()
                    .enumerate()
                    .map(|(i, x)| (*x, Zp7::new(code / Q.pow(i as u32) % Q)))
                    .collect();
                assert_eq!(
                    interpolate(&points),
                    quadratic(points.clone()),
                    "mask {}, code {}",
                    mask,
                    code
                );
            }
        }
    }

    /// Duplicate abscissae are rejected deliberately, naming the repeated one — the same contract
    /// the quadratic form has, and the acceptance criterion #162 states for this stage.
    #[test]
    #[should_panic(expected = "distinct x coordinates")]
    fn test_interpolate_rejects_duplicate_abscissae() {
        type F = PrimeFieldElement64<13781>;
        let points: Vec<(F, F)> = [(0u64, 87u64), (1, 2), (1, 3)]
            .iter()
            .map(|(x, y)| (F::new(*x), F::new(*y)))
            .collect();
        let _p = interpolate(&points);
    }

    /// Rejected even when the ordinates agree, so the system is consistent and a laxer
    /// implementation would have returned an answer.
    #[test]
    #[should_panic(expected = "distinct x coordinates")]
    fn test_interpolate_rejects_a_consistent_duplicate() {
        type F = PrimeFieldElement64<13781>;
        let points: Vec<(F, F)> = [(0u64, 87u64), (1, 2), (1, 2), (4, 9)]
            .iter()
            .map(|(x, y)| (F::new(*x), F::new(*y)))
            .collect();
        let _p = interpolate(&points);
    }

    /// An empty point set panics rather than returning the zero polynomial.
    #[test]
    #[should_panic(expected = "nothing to interpolate")]
    fn test_interpolate_rejects_an_empty_point_set() {
        type F = Zp7;
        let _p = interpolate::<F>(&[]);
    }

    /// `multipoint_evaluate` agrees with Horner on both sides of its dispatch, at degrees chosen
    /// from the crossover so the test keeps covering both if the constant is re-measured.
    #[test]
    fn test_multipoint_evaluate_dispatches_to_agreeing_routes() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let crossover = evaluation_crossover::<F>();
        let mut rng = StdRng::seed_from_u64(0x0016_2009);
        for n in [4usize, crossover, crossover + 1] {
            let xs: Vec<F> = (0..n).map(|_| F::random(&mut rng)).collect();
            let f = UnivariatePolynomial::<F>::rand(n as u64, &mut rng);
            let expected: Vec<F> = xs.iter().map(|x| f.eval(x)).collect();
            assert_eq!(multipoint_evaluate(&f, &xs), expected, "n = {}", n);
        }
    }

    /// The shipped dispatcher takes the tree above the crossover and the quadratic form below it,
    /// and both return the same interpolant. Degrees are derived from the constant, so this keeps
    /// covering both sides if it is re-measured.
    #[test]
    fn test_the_dispatcher_agrees_either_side_of_the_crossover() {
        use crate::poly::univariate::lagrange_interpolation::interpolate as dispatched;
        type F = PrimeFieldElement64<2_147_483_647>;
        let crossover = tree_crossover::<F>();
        let mut rng = StdRng::seed_from_u64(0x0016_200b);
        for n in [crossover / 2, crossover, crossover + 1, 2 * crossover] {
            let sample = random_points::<F>(n, &mut rng);
            let expected = quadratic(sample.clone());
            assert_eq!(dispatched(sample.clone()), expected, "n = {}", n);
            assert_eq!(interpolate(&sample), expected, "n = {}", n);
        }
    }

    /// All-zero ordinates give the zero polynomial, not a degree-(n-1) polynomial that is zero.
    #[test]
    fn test_all_zero_ordinates_give_the_zero_polynomial() {
        type F = PrimeFieldElement64<13781>;
        for n in 1..=12u64 {
            let points: Vec<(F, F)> = (0..n).map(|x| (F::new(x), F::zero())).collect();
            assert_eq!(interpolate(&points), UnivariatePolynomial::<F>::zero());
        }
    }

    /// A true degree far below n-1 is recovered exactly, not padded out.
    #[test]
    fn test_a_low_degree_interpolant_keeps_its_degree() {
        type F = PrimeFieldElement64<2_147_483_647>;
        let f = UnivariatePolynomial::<F>::new(&[F::new(3), F::zero(), F::new(7)]);
        let points: Vec<(F, F)> = (0..64u64)
            .map(|x| {
                let x = F::new(x);
                (x, f.eval(&x))
            })
            .collect();
        assert_eq!(interpolate(&points), f);
    }

    /// The result does not depend on the order the points are supplied in — which for a tree is a
    /// stronger statement than for the quadratic form, since the order decides the tree's shape.
    #[test]
    fn test_the_result_is_independent_of_input_order() {
        use rand::seq::SliceRandom;
        type F = PrimeFieldElement64<2_147_483_647>;
        let mut rng = StdRng::seed_from_u64(0x0016_200a);
        let mut points: Vec<(F, F)> = (0..41u64)
            .map(|x| (F::new(x), F::random(&mut rng)))
            .collect();
        let expected = interpolate(&points);
        for _ in 0..8 {
            points.shuffle(&mut rng);
            assert_eq!(interpolate(&points), expected);
        }
    }
}
