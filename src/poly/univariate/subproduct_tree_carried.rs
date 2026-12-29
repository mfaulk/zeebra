//! TEMPORARY (#2596): the subproduct tree as it was before the balanced shape, verbatim but for
//! its name, so `examples/subproduct_crossover.rs` can time both shapes in one process. Removed
//! with the A/B.

use crate::{
    fields::batch_invert,
    poly::univariate::{
        div_with_remainder::rem_monic_into,
        product::{multiply_into_in, ProductCache},
        subproduct_tree::derivative,
        transform_tree::Level,
        Polynomial, UnivariatePolynomial,
    },
    FiniteField,
};

/// The balanced binary tree of the products of `x - x_i`.
///
/// Levels are stored leaves-first, each one flat (a [`Level`]: its nodes' coefficients end to end)
/// rather than as nodes with child pointers: both algorithms sweep a whole level at a time, and a
/// node's children are at `2j` and `2j + 1` of the level below, so the structure is the indexing
/// and costs nothing to represent. A level is two allocations; a polynomial per node made the tree
/// allocate about a million times at 2^16 points (#2561).
///
/// An odd node at some level is **carried up unchanged** rather than paired with a padding
/// polynomial. That keeps every node a product of exactly the leaves beneath it, which is the
/// invariant both algorithms rest on; the cost is that such a node's division is a no-op, which is
/// cheaper than multiplying by a padding factor would have been.
///
/// Every node is monic, so each is exactly as long as its degree plus one.
struct CarriedTree<F: FiniteField> {
    /// `levels[0]` holds `x - x_i` at node `i`; the last level holds the single node `M`.
    levels: Vec<Level<F>>,
}

/// What one sweep's nodes reuse: the product dispatcher's cache and Karatsuba arena, a buffer for
/// `combine`'s second product, and long division's working array.
#[derive(Default)]
struct Scratch<F: FiniteField> {
    cache: ProductCache<F>,
    product: Vec<F>,
    work: Vec<F>,
}

impl<F: FiniteField> CarriedTree<F> {
    /// Build the tree over the given abscissae.
    ///
    /// # Panics
    /// If `points` is empty. Duplicate abscissae are **not** rejected here: the tree is well
    /// defined over them and [`evaluate`](Self::evaluate) is still correct; it is interpolation
    /// that cannot proceed, and [`interpolate`] rejects them before reaching this.
    fn build(points: &[F]) -> Self {
        assert!(
            !points.is_empty(),
            "a subproduct tree needs at least one point"
        );

        let mut leaves = Level::zeroed(std::iter::repeat_n(2, points.len()));
        for (i, x) in points.iter().enumerate() {
            leaves.node_mut(i).copy_from_slice(&[x.neg(), F::one()]);
        }
        let mut levels = vec![leaves];
        let mut scratch = Scratch::default();

        while levels
            .last()
            .expect("the leaf level was just pushed")
            .nodes()
            > 1
        {
            let below = levels.last().expect("the loop condition read it");
            let pairs = below.nodes().div_ceil(2);
            let mut above = Level::zeroed((0..pairs).map(|j| match 2 * j + 1 < below.nodes() {
                true => below.node_len(2 * j) + below.node_len(2 * j + 1) - 1,
                false => below.node_len(2 * j),
            }));
            for j in 0..pairs {
                let out = above.node_mut(j);
                if 2 * j + 1 < below.nodes() {
                    multiply_into_in(
                        below.node(2 * j),
                        below.node(2 * j + 1),
                        out,
                        &mut scratch.cache,
                    );
                } else {
                    out.copy_from_slice(below.node(2 * j));
                }
            }
            levels.push(above);
        }

        Self { levels }
    }

    /// `M = prod (x - x_i)`, the root, as its coefficients.
    fn root(&self) -> &[F] {
        self.levels
            .last()
            .expect("a tree always has a leaf level")
            .node(0)
    }

    /// `f` evaluated at every abscissa, in the order they were supplied.
    ///
    /// Simultaneous remaindering: a child's remainder is the parent's remainder modulo the child's
    /// product, which is sound because `M_child` divides `M_parent`. The initial reduction by `M`
    /// is what bounds every later division's dividend, and is a no-op when `deg f < n`.
    fn evaluate(&self, f: &UnivariatePolynomial<F>) -> Vec<F> {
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
                for child in (2 * node..2 * node + 2).take_while(|&c| c < below.nodes()) {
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
    fn combine(&self, scaled: &[F]) -> UnivariatePolynomial<F> {
        assert_eq!(
            scaled.len(),
            self.levels[0].nodes(),
            "the coefficient vector must have one entry per abscissa"
        );

        let mut current = Level::of_constants(scaled.to_vec());
        let mut scratch = Scratch::default();

        for below in &self.levels[..self.levels.len() - 1] {
            let pairs = current.nodes().div_ceil(2);
            let mut above = Level::zeroed((0..pairs).map(|j| match 2 * j + 1 < current.nodes() {
                true => below.node_len(2 * j) + below.node_len(2 * j + 1) - 2,
                false => current.node_len(2 * j),
            }));
            for j in 0..pairs {
                let (left, right) = (2 * j, 2 * j + 1);
                let out = above.node_mut(j);
                if right < current.nodes() {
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

/// The carried tree's root.
#[doc(hidden)]
pub fn carried_product_of_factors_unstable<F: FiniteField>(zeros: &[F]) -> UnivariatePolynomial<F> {
    UnivariatePolynomial::new(CarriedTree::build(zeros).root())
}

/// The carried tree's multipoint evaluation.
#[doc(hidden)]
pub fn carried_evaluate_unstable<F: FiniteField>(
    f: &UnivariatePolynomial<F>,
    points: &[F],
) -> Vec<F> {
    CarriedTree::build(points).evaluate(f)
}

/// The carried tree's interpolation.
#[doc(hidden)]
pub fn carried_interpolate_unstable<F: FiniteField>(points: &[(F, F)]) -> UnivariatePolynomial<F> {
    let abscissae: Vec<F> = points.iter().map(|(x, _y)| *x).collect();
    let tree = CarriedTree::build(&abscissae);
    let mut denominators = tree.evaluate(&derivative(&UnivariatePolynomial::new(tree.root())));
    batch_invert(&mut denominators);
    let scaled: Vec<F> = points
        .iter()
        .zip(&denominators)
        .map(|((_x, y), inverse)| *y * *inverse)
        .collect();
    tree.combine(&scaled)
}
