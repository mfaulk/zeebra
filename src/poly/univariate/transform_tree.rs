//! A research arm for #606: the subproduct tree with its large node products and remainders moved
//! onto a power-of-two transform, kept beside [`super::subproduct_tree`] rather than replacing it.
//!
//! Dispatched to by `multipoint_evaluate` and `lagrange_interpolate` (#783) through
//! [`TransformKernel::dispatched`], which reaches a root through the `FiniteField` capability
//! [`FiniteField::transform_root_of_unity`] rather than an rng. Mersenne-31 (two-adicity 1) and
//! every field that does not override that hook stay on [`super::subproduct_tree`]'s Karatsuba
//! tree, which is also the differential oracle. The A/B in `examples/transform_tree_ab.rs` runs
//! both arithmetics through **one** tree: a
//! [`TransformKernel`] whose threshold is `usize::MAX` takes the Karatsuba / long-division /
//! Karatsuba-Newton route at every node, which is the control arm, and any finite threshold sends
//! products of at least that degree through the transform.
//!
//! Three transform-specific savings are taken, because a specialization would take them and the
//! measurement would otherwise understate the arm:
//!
//! - the twiddle tables are built once, from one root, for every power-of-two size up to the root
//!   product's domain;
//! - a monic product of degree exactly `m = 2^j` is formed cyclically on `m` points and unwrapped,
//!   instead of on `2m`;
//! - `combine`'s two products share one inverse transform.
//!
//! A transform kernel's remainders are the library's own division
//! ([`rem_monic_into`](super::div_with_remainder::rem_monic_into)), the same one
//! [`super::subproduct_tree`]'s tree takes (#2595). Since #2567 that division's Newton route forms
//! its quotient from cyclic products on `k` points with the inverse's transform reused, where
//! [`TransformKernel::rem`]'s Newton iteration takes two linear products per doubling; down the
//! tree over Goldilocks at 16 384 points the library's took `M'`'s evaluation from 28 ms to 18 ms.
//! The control kernel keeps [`TransformKernel::rem`], so the research A/B still has an arm with no
//! transform anywhere.

use rand::{CryptoRng, RngCore};

use crate::{
    fft::transform::transform_in_place,
    fields::{batch_invert, RootOfUnityError},
    poly::univariate::{
        div_with_remainder::{
            divide_long, newton_is_cheaper, reduce_monic_in_place,
            rem_monic_into as library_rem_monic_into,
        },
        karatsuba::{multiply_karatsuba, multiply_karatsuba_into},
        subproduct_tree::derivative,
        Polynomial, UnivariatePolynomial,
    },
    FiniteField, KnownOrder,
};

/// Product degree at and above which a tree node goes through the transform, for an element of
/// at most 4 bytes. Measured by `examples/transform_tree_ab.rs` over KoalaBear at `2ec9d3af` plus #606
/// (`docs/research/fast-univariate.md` §4.3.5): 2048 was fastest at every `n` from 8192 to 65 536,
/// with 1024 and 4096 within 5%. Half #185's standalone 4096, because the tree reuses one
/// twiddle table and takes the cyclic savings a standalone product cannot.
pub(crate) const TRANSFORM_TREE_THRESHOLD_32_BIT: usize = 2048;

/// The same, for an element of 5 to 8 bytes, measured over Goldilocks. The sweep is flat from 32
/// to 256 to within this box's spread; 128 was the fastest at the largest sizes.
pub(crate) const TRANSFORM_TREE_THRESHOLD_64_BIT: usize = 128;

/// The same, for an element wider than 8 bytes, measured over BN254 `Fr`; flat from 32 to 256.
pub(crate) const TRANSFORM_TREE_THRESHOLD_WIDE: usize = 128;

/// The public entry point asking for a dispatch kernel.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Entry {
    /// `lagrange_interpolate`: build, `M'` down the tree, combine.
    Interpolation,
    /// `multipoint_evaluate`: build and the remainders down the tree.
    Evaluation,
}

/// The point count from which `lagrange_interpolate` dispatches to this tree, per element width as
/// the thresholds above; `usize::MAX` for never. The threshold applies as well: a domain no product
/// can take the transform on gets no kernel.
///
/// Not over a 4-byte element on aarch64 (#2583). Once #2561 stopped [`super::subproduct_tree`]'s
/// tree allocating per node, that tree, whose products go through the library's own dispatched
/// multiplication and so through the transform where it pays, beat this one over KoalaBear at
/// every size read on an M4 Pro: 1.5-1.9x faster than the shipped 2048 threshold from 2048 to
/// 65 536 points, and 1.05-1.26x faster than the best threshold tried.
///
/// Over an 8-byte element on aarch64, from 384 points (#2595). With the library's division in
/// place of [`TransformKernel::rem`] this tree builds and combines faster than the flat tree and
/// divides at the same cost, so interpolation over Goldilocks is 1-6% faster from 384 points to
/// 65 536 on an M4 Pro. Below about 360 points the kernel's construction and transforms on
/// products of 129-256 coefficients cost more than they save, up to 1.37x at 129. x86 keeps every
/// tier at its threshold until the bench host re-reads it (#2594).
///
/// Over a wider element on aarch64, from 208 points (#2598, #2616). Over BN254, BLS12-381 and
/// Pallas `Fr` on an M4 Pro this tree is up to 1.06x behind the flat tree from 129 to 200 points,
/// and level with it or up to 7% ahead from 208 to 65 536 once a remnant product past a power of
/// two stays off the transform ([`TransformKernel::uses_transform_for`]).
#[cfg(target_arch = "aarch64")]
const INTERPOLATION_FROM: [usize; 3] = [usize::MAX, 384, 208];
#[cfg(not(target_arch = "aarch64"))]
const INTERPOLATION_FROM: [usize; 3] = [0, 0, 0];

/// [`INTERPOLATION_FROM`] for `multipoint_evaluate`.
///
/// Never over an 8-byte element on aarch64 (#2595). Evaluation has no combine, and with the
/// division shared the faster build does not pay for the kernel: over Goldilocks this tree is 1-4%
/// behind the flat tree from 384 to 1024 points and level with it from 2048 to 8192. Never over a
/// wider element either (#2598): over BN254, BLS12-381 and Pallas `Fr` it is up to 1.23x behind
/// below 336 points and up to 1.07x just past a power of two, and at most 2.5% ahead anywhere up
/// to 65 536.
#[cfg(target_arch = "aarch64")]
const EVALUATION_FROM: [usize; 3] = [usize::MAX, usize::MAX, usize::MAX];
#[cfg(not(target_arch = "aarch64"))]
const EVALUATION_FROM: [usize; 3] = [0, 0, 0];

/// The point count from which `entry` dispatches to this tree over `F`, `usize::MAX` for never.
pub(crate) fn transform_tree_dispatch_from<F: FiniteField>(entry: Entry) -> usize {
    let table = match entry {
        Entry::Interpolation => INTERPOLATION_FROM,
        Entry::Evaluation => EVALUATION_FROM,
    };
    table[match std::mem::size_of::<F>() {
        0..=4 => 0,
        5..=8 => 1,
        _ => 2,
    }]
}

/// The measured threshold for `F`.
pub(crate) fn transform_tree_threshold<F: FiniteField>() -> usize {
    match std::mem::size_of::<F>() {
        0..=4 => TRANSFORM_TREE_THRESHOLD_32_BIT,
        5..=8 => TRANSFORM_TREE_THRESHOLD_64_BIT,
        _ => TRANSFORM_TREE_THRESHOLD_WIDE,
    }
}

/// Twiddles for one power-of-two size.
struct Table<F> {
    forward: Vec<F>,
    inverse: Vec<F>,
    scale: F,
}

/// Products and remainders, through the transform at and above a product degree, Karatsuba below.
#[doc(hidden)]
pub struct TransformKernel<F> {
    /// `tables[j]` serves size `2^j`; empty when the threshold can never be reached.
    tables: Vec<Table<F>>,
    threshold: usize,
}

impl<F: KnownOrder> TransformKernel<F> {
    /// A kernel serving products of up to `max_len` coefficients, sending a product of degree at
    /// least `threshold` through the transform.
    ///
    /// `usize::MAX` builds no tables and samples no root: that kernel is the Karatsuba control.
    ///
    /// # Errors
    /// If the field's two-adicity cannot host a domain of `max_len` points.
    pub fn new<R: RngCore + CryptoRng>(
        max_len: usize,
        threshold: usize,
        rng: &mut R,
    ) -> Result<Self, RootOfUnityError> {
        if threshold >= max_len {
            return Ok(Self {
                tables: Vec::new(),
                threshold: usize::MAX,
            });
        }
        let log = max_len.next_power_of_two().trailing_zeros();
        let root = F::try_two_adic_root_of_unity(log, rng)?;
        Ok(Self::from_root(root, log, threshold))
    }

    /// [`Self::new`] at the measured threshold for `F`'s width.
    ///
    /// # Errors
    /// As [`Self::new`].
    pub fn measured<R: RngCore + CryptoRng>(
        max_len: usize,
        rng: &mut R,
    ) -> Result<Self, RootOfUnityError> {
        Self::new(max_len, transform_tree_threshold::<F>(), rng)
    }
}

#[cfg(test)]
thread_local! {
    /// How many dispatch kernels this thread has built: the tests' proof the public entry points
    /// reached the transform tree, since its output is by design indistinguishable.
    pub(crate) static TRANSFORM_DISPATCHES: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
}

impl<F: FiniteField> TransformKernel<F> {
    /// The kernel `entry` dispatches to over `points` points, for products of up to `max_len`
    /// coefficients, or `None` to keep it on the Karatsuba tree.
    ///
    /// `None` below [`transform_tree_dispatch_from`] for the entry, when no
    /// product could reach the measured threshold — the kernel would be the Karatsuba control,
    /// which the shipped tree already is — or when
    /// [`FiniteField::transform_root_of_unity`] has no root for the domain, which is every field
    /// that does not override it, and Mersenne-31 above order two.
    pub(crate) fn dispatched(entry: Entry, points: usize, max_len: usize) -> Option<Self> {
        let threshold = transform_tree_threshold::<F>();
        if points < transform_tree_dispatch_from::<F>(entry) || threshold >= max_len {
            return None;
        }
        let log = max_len.next_power_of_two().trailing_zeros();
        let root = F::transform_root_of_unity(log)?;
        #[cfg(test)]
        TRANSFORM_DISPATCHES.with(|count| count.set(count.get() + 1));
        Some(Self::from_root(root, log, threshold))
    }

    /// Twiddle tables for every size up to `2^log`, from a primitive `2^log`-th root.
    fn from_root(root: F, log: u32, threshold: usize) -> Self {
        let size = 1usize << log;
        let powers = crate::fft::powers_of(&root, size);
        let tables = (0..=log)
            .map(|j| {
                let m = 1usize << j;
                let stride = size >> j;
                Table {
                    forward: (0..m).map(|i| powers[i * stride]).collect(),
                    inverse: (0..m).map(|i| powers[((m - i) % m) * stride]).collect(),
                    scale: F::new(m as u64).inverse(),
                }
            })
            .collect();
        Self { tables, threshold }
    }
}

impl<F: FiniteField> TransformKernel<F> {
    fn uses_transform(&self, product_len: usize) -> bool {
        product_len > self.threshold
    }

    /// The shortest operand a tree product takes the transform with: half the threshold, past which
    /// the operand's own square reaches it, the rule the library's product dispatch applies
    /// (#2616).
    fn short_floor(&self) -> usize {
        self.threshold / 2 + 1
    }

    /// Whether a tree product of `product_len` coefficients whose shorter operand has `short_len`
    /// goes through the transform.
    ///
    /// Not with a short operand below [`Self::short_floor`], however long the product. Just past
    /// a power of two the tree multiplies a remnant of `r` leaves into a node of `2^k` at the top;
    /// on the product's length alone that paid for a `2^(k+1)`-point transform where Karatsuba
    /// costs about `2^k r^0.58` (#2616).
    fn uses_transform_for(&self, short_len: usize, product_len: usize) -> bool {
        self.uses_transform(product_len) && short_len >= self.short_floor()
    }

    fn table(&self, m: usize) -> &Table<F> {
        &self.tables[m.trailing_zeros() as usize]
    }

    /// `v` reduced modulo `x^m - 1`, zero-padded to `m`, then transformed.
    fn forward(&self, v: &[F], m: usize) -> Vec<F> {
        let mut values = Vec::new();
        self.forward_into(v, m, &mut values);
        values
    }

    /// [`Self::forward`] into `values`, reusing its allocation.
    fn forward_into(&self, v: &[F], m: usize, values: &mut Vec<F>) {
        values.clear();
        values.resize(m, F::zero());
        for (i, c) in v.iter().enumerate() {
            values[i % m] += *c;
        }
        transform_in_place(values, &self.table(m).forward);
    }

    fn inverse(&self, mut values: Vec<F>) -> Vec<F> {
        self.inverse_in_place(&mut values);
        values
    }

    /// [`Self::inverse`] in place.
    fn inverse_in_place(&self, values: &mut [F]) {
        let table = self.table(values.len());
        transform_in_place(values, &table.inverse);
        for c in values.iter_mut() {
            *c *= table.scale;
        }
    }

    /// `a * b`.
    pub fn mul(&self, a: &[F], b: &[F]) -> Vec<F> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let len = a.len() + b.len() - 1;
        if !self.uses_transform(len) {
            return multiply_karatsuba(a, b);
        }
        let m = len.next_power_of_two();
        let mut product = self.forward(a, m);
        for (x, y) in product.iter_mut().zip(self.forward(b, m)) {
            *x *= y;
        }
        let mut product = self.inverse(product);
        product.truncate(len);
        product
    }

    /// `a * b mod x^k`, of length exactly `k`.
    fn mul_truncated(&self, a: &[F], b: &[F], k: usize) -> Vec<F> {
        let mut product = self.mul(&a[..a.len().min(k)], &b[..b.len().min(k)]);
        product.resize(k, F::zero());
        product
    }

    /// `1/g mod x^k` by Newton iteration, the same recurrence as #193's.
    fn invert_mod_xk(&self, g: &[F], k: usize) -> Vec<F> {
        let mut h = vec![g[0].inverse()];
        let mut precision = 1;
        while precision < k {
            let next = (2 * precision).min(k);
            let mut error = self.mul_truncated(g, &h, next);
            for c in error.iter_mut() {
                *c = c.neg();
            }
            error[0] += F::one() + F::one();
            h = self.mul_truncated(&h, &error, next);
            precision = next;
        }
        h
    }

    /// `f mod g`, of length `deg g`, for `g` with a non-zero leading coefficient.
    ///
    /// The route choice is #193's own `newton_is_cheaper`, unchanged, so below the transform
    /// threshold this is exactly the shipped division.
    pub fn rem(&self, f: &[F], g: &[F]) -> Vec<F> {
        let out_len = g.len() - 1;
        if f.len() < g.len() {
            let mut r = f.to_vec();
            r.resize(out_len, F::zero());
            return r;
        }
        let k = f.len() - g.len() + 1;
        if !newton_is_cheaper::<F>(k, g.len()) {
            let (_q, mut r) = divide_long(f, g);
            r.truncate(out_len);
            r.resize(out_len, F::zero());
            return r;
        }

        let reversed_divisor: Vec<F> = g.iter().rev().copied().collect();
        let inverse = self.invert_mod_xk(&reversed_divisor, k);
        let reversed_dividend: Vec<F> = f.iter().rev().take(k).copied().collect();
        let mut q = self.mul_truncated(&reversed_dividend, &inverse, k);
        q.reverse();

        if !self.uses_transform(f.len()) {
            let qg = multiply_karatsuba(&q, g);
            return f[..out_len].iter().zip(&qg).map(|(a, b)| *a - *b).collect();
        }
        // `f - q g` has degree below `deg g`, so it survives reduction mod `x^m - 1` for any
        // `m >= deg g` intact: the product is taken on `m` points rather than on `len f`.
        let m = out_len.next_power_of_two();
        let mut qg = self.forward(&q, m);
        for (x, y) in qg.iter_mut().zip(self.forward(g, m)) {
            *x *= y;
        }
        let qg = self.inverse(qg);
        let mut r = vec![F::zero(); m];
        for (i, c) in f.iter().enumerate() {
            r[i % m] += *c;
        }
        for (slot, c) in r.iter_mut().zip(qg) {
            *slot -= c;
        }
        r.truncate(out_len);
        r
    }
}

/// Reusable buffers for a tree's per-node products and remainders.
///
/// One per sweep, so that a node below the transform threshold allocates nothing: a fresh product,
/// Karatsuba arena and division buffer per node were most of the tree's allocations (#2549).
#[derive(Default)]
struct Scratch<F> {
    arena: Vec<F>,
    product: Vec<F>,
    work: Vec<F>,
    /// Transform buffers for the nodes at and above the threshold.
    values: [Vec<F>; 3],
}

impl<F: FiniteField> TransformKernel<F> {
    /// `a * b` for monic `a` and `b`, written into `out`, which is `a.len() + b.len() - 1` long:
    /// on the transform cyclically on `deg(ab)` points when that is a power of two.
    ///
    /// The product's only coefficient past `x^(m-1)` is its leading 1, which wraps onto the
    /// constant term; subtracting it back out recovers the product exactly.
    fn mul_monic_into(&self, a: &[F], b: &[F], out: &mut [F], scratch: &mut Scratch<F>) {
        if !self.uses_transform_for(a.len().min(b.len()), out.len()) {
            multiply_karatsuba_into(a, b, out, &mut scratch.arena);
            return;
        }
        let degree = out.len() - 1;
        let m = if degree.is_power_of_two() {
            degree
        } else {
            out.len().next_power_of_two()
        };
        let [x, y, _] = &mut scratch.values;
        self.forward_into(a, m, x);
        self.forward_into(b, m, y);
        for (p, q) in x.iter_mut().zip(y.iter()) {
            *p *= *q;
        }
        self.inverse_in_place(x);
        if m == degree {
            out[..m].copy_from_slice(x);
            out[0] -= F::one();
            out[m] = F::one();
        } else {
            out.copy_from_slice(&x[..out.len()]);
        }
    }

    /// `a1 * b1 + a2 * b2` written into `out`, which is as long as the longer product, with one
    /// inverse transform for both.
    fn mul_add_into(&self, [a1, b1, a2, b2]: [&[F]; 4], out: &mut [F], scratch: &mut Scratch<F>) {
        let short = a1.len().min(b1.len()).min(a2.len()).min(b2.len());
        if self.uses_transform_for(short, out.len()) {
            let m = out.len().next_power_of_two();
            let [x, y, z] = &mut scratch.values;
            self.forward_into(a1, m, x);
            self.forward_into(b1, m, y);
            for (p, q) in x.iter_mut().zip(y.iter()) {
                *p *= *q;
            }
            self.forward_into(a2, m, y);
            self.forward_into(b2, m, z);
            for ((p, q), r) in x.iter_mut().zip(y.iter()).zip(z.iter()) {
                *p += *q * *r;
            }
            self.inverse_in_place(x);
            out.copy_from_slice(&x[..out.len()]);
            return;
        }
        let first = a1.len() + b1.len() - 1;
        let second = a2.len() + b2.len() - 1;
        multiply_karatsuba_into(a1, b1, &mut out[..first], &mut scratch.arena);
        out[first..].fill(F::zero());
        scratch.product.resize(second, F::zero());
        multiply_karatsuba_into(a2, b2, &mut scratch.product, &mut scratch.arena);
        for (slot, value) in out.iter_mut().zip(&scratch.product) {
            *slot += *value;
        }
    }

    /// [`Self::rem`] by a monic `g`, written into `out`, which is `deg g` long: the library's
    /// division for a transform kernel, [`Self::rem`]'s route for the control.
    ///
    /// Every tree node is monic, so long division needs no inverse here.
    fn rem_monic_into(&self, f: &[F], g: &[F], out: &mut [F], scratch: &mut Scratch<F>) {
        debug_assert!(g.last().is_some_and(|lead| lead.is_one()));
        if !self.tables.is_empty() {
            library_rem_monic_into(f, g, out, &mut scratch.work);
            return;
        }
        if f.len() < g.len() {
            out[..f.len()].copy_from_slice(f);
            out[f.len()..].fill(F::zero());
            return;
        }
        let k = f.len() - g.len() + 1;
        if newton_is_cheaper::<F>(k, g.len()) {
            out.copy_from_slice(&self.rem(f, g));
            return;
        }
        let work = &mut scratch.work;
        work.clear();
        work.extend_from_slice(f);
        reduce_monic_in_place(work, g);
        out.copy_from_slice(&work[..g.len() - 1]);
    }
}

/// One level of a tree: its nodes' coefficient vectors laid end to end, node `j` at
/// `coefficients[starts[j]..starts[j + 1]]`.
///
/// Two allocations per level where a `Vec` per node made one per node (#2549).
pub(super) struct Level<F> {
    coefficients: Vec<F>,
    starts: Vec<usize>,
}

impl<F: FiniteField> Level<F> {
    /// A level of nodes of the given lengths, zero-filled.
    pub(super) fn zeroed(lengths: impl Iterator<Item = usize>) -> Self {
        let mut starts = vec![0];
        let mut total = 0;
        for length in lengths {
            total += length;
            starts.push(total);
        }
        Self {
            coefficients: vec![F::zero(); total],
            starts,
        }
    }

    /// A level of one-coefficient nodes, `values[j]` at node `j`.
    pub(super) fn of_constants(values: Vec<F>) -> Self {
        Self {
            starts: (0..=values.len()).collect(),
            coefficients: values,
        }
    }

    /// The nodes' coefficients end to end.
    pub(super) fn into_coefficients(self) -> Vec<F> {
        self.coefficients
    }

    pub(super) fn nodes(&self) -> usize {
        self.starts.len() - 1
    }

    pub(super) fn node(&self, j: usize) -> &[F] {
        &self.coefficients[self.starts[j]..self.starts[j + 1]]
    }

    pub(super) fn node_len(&self, j: usize) -> usize {
        self.starts[j + 1] - self.starts[j]
    }

    pub(super) fn node_mut(&mut self, j: usize) -> &mut [F] {
        &mut self.coefficients[self.starts[j]..self.starts[j + 1]]
    }
}

/// The subproduct tree of [`super::subproduct_tree`], over coefficient vectors and a kernel.
#[doc(hidden)]
pub struct TransformTree<'k, F> {
    kernel: &'k TransformKernel<F>,
    levels: Vec<Level<F>>,
}

impl<'k, F: FiniteField> TransformTree<'k, F> {
    /// Build the tree over `points`, which must be non-empty.
    pub fn build(points: &[F], kernel: &'k TransformKernel<F>) -> Self {
        assert!(
            !points.is_empty(),
            "a subproduct tree needs at least one point"
        );
        let mut leaves = Level::zeroed(std::iter::repeat_n(2, points.len()));
        for (slot, x) in leaves
            .coefficients
            .as_chunks_mut::<2>()
            .0
            .iter_mut()
            .zip(points)
        {
            slot[0] = x.neg();
            slot[1] = F::one();
        }
        let mut levels = vec![leaves];
        let mut scratch = Scratch::default();
        while levels.last().expect("pushed above").nodes() > 1 {
            let below = levels.last().expect("pushed above");
            let pairs = below.nodes().div_ceil(2);
            let mut above = Level::zeroed((0..pairs).map(|j| match 2 * j + 1 < below.nodes() {
                true => below.node_len(2 * j) + below.node_len(2 * j + 1) - 1,
                false => below.node_len(2 * j),
            }));
            for j in 0..pairs {
                let out = above.node_mut(j);
                if 2 * j + 1 < below.nodes() {
                    kernel.mul_monic_into(
                        below.node(2 * j),
                        below.node(2 * j + 1),
                        out,
                        &mut scratch,
                    );
                } else {
                    out.copy_from_slice(below.node(2 * j));
                }
            }
            levels.push(above);
        }
        Self { kernel, levels }
    }

    /// `M = prod (x - x_i)`.
    pub fn root(&self) -> &[F] {
        self.levels.last().expect("a tree has a leaf level").node(0)
    }

    /// `f` at every abscissa, for `deg f < n`.
    pub fn evaluate(&self, f: &[F]) -> Vec<F> {
        let top = self.levels.len() - 1;
        let mut scratch = Scratch::default();
        let mut current = Level::zeroed(std::iter::once(self.root().len() - 1));
        self.kernel
            .rem_monic_into(f, self.root(), current.node_mut(0), &mut scratch);
        for level in (0..top).rev() {
            let below = &self.levels[level];
            // A remainder modulo a node has one coefficient fewer than the node.
            let mut next = Level::zeroed((0..below.nodes()).map(|j| below.node_len(j) - 1));
            for node in 0..current.nodes() {
                let remainder = current.node(node);
                for child in (2 * node..2 * node + 2).take_while(|&c| c < below.nodes()) {
                    self.kernel.rem_monic_into(
                        remainder,
                        below.node(child),
                        next.node_mut(child),
                        &mut scratch,
                    );
                }
            }
            current = next;
        }
        // Every leaf remainder is the single coefficient `f(x_i)`, so the level is the values.
        current.coefficients
    }

    /// `sum_i c_i * M/(x - x_i)`.
    pub fn combine(&self, scaled: &[F]) -> Vec<F> {
        assert_eq!(scaled.len(), self.levels[0].nodes());
        let mut current = Level {
            coefficients: scaled.to_vec(),
            starts: (0..=scaled.len()).collect(),
        };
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
                    self.kernel.mul_add_into(
                        [
                            current.node(left),
                            below.node(right),
                            current.node(right),
                            below.node(left),
                        ],
                        out,
                        &mut scratch,
                    );
                } else {
                    out.copy_from_slice(current.node(left));
                }
            }
            current = above;
        }
        current.coefficients
    }

    /// `M'(x_i)` for every abscissa.
    pub fn derivative_values(&self) -> Vec<F> {
        let root = UnivariatePolynomial::new(self.root());
        self.evaluate(derivative(&root).coefficients())
    }
}

/// The interpolant through `points`, which must be non-empty with distinct abscissae.
#[doc(hidden)]
pub fn transform_tree_interpolate_unstable<F: FiniteField>(
    points: &[(F, F)],
    kernel: &TransformKernel<F>,
) -> UnivariatePolynomial<F> {
    super::lagrange_interpolation::assert_distinct_abscissae(points);
    let abscissae: Vec<F> = points.iter().map(|(x, _)| *x).collect();
    let tree = TransformTree::build(&abscissae, kernel);
    let mut denominators = tree.derivative_values();
    batch_invert(&mut denominators);
    let scaled: Vec<F> = points
        .iter()
        .zip(&denominators)
        .map(|((_, y), inverse)| *y * *inverse)
        .collect();
    UnivariatePolynomial::from_coefficients(tree.combine(&scaled))
}

#[cfg(test)]
mod tests {
    use super::{
        transform_tree_dispatch_from, transform_tree_interpolate_unstable,
        transform_tree_threshold, Entry, Scratch, TransformKernel, TransformTree,
        TRANSFORM_DISPATCHES,
    };
    use crate::{
        fields::{Bn254Fr, KoalaBear, Mersenne31, PrimeFieldElement64},
        lagrange_interpolate, multipoint_evaluate,
        poly::univariate::subproduct_tree::{
            evaluation_crossover, interpolate as karatsuba_interpolate, tree_crossover,
        },
        FiniteField, KnownOrder, Polynomial, UnivariatePolynomial, Zero,
    };
    use rand::{prelude::StdRng, SeedableRng};

    type Goldilocks = PrimeFieldElement64<18_446_744_069_414_584_321>;

    fn random_points<F: FiniteField>(n: usize, rng: &mut StdRng) -> Vec<(F, F)> {
        let mut seen = std::collections::HashSet::new();
        let mut points = Vec::with_capacity(n);
        while points.len() < n {
            let x = F::random(rng);
            if seen.insert(x) {
                points.push((x, F::random(rng)));
            }
        }
        points
    }

    /// The transform arm interpolates to the shipped Karatsuba tree's polynomial, at every threshold.
    fn agrees_with_shipped_tree<F: KnownOrder>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        for n in [1usize, 2, 3, 7, 64, 65, 129, 257, 300, 513, 1000] {
            let points = random_points::<F>(n, &mut rng);
            let expected = karatsuba_interpolate(&points);
            for threshold in [0usize, 1, 4, 16, 63, 64, 100, usize::MAX] {
                let kernel = TransformKernel::<F>::new(n + 1, threshold, &mut rng).unwrap();
                assert_eq!(
                    transform_tree_interpolate_unstable(&points, &kernel),
                    expected,
                    "n = {n}, threshold = {threshold}"
                );
            }
        }
    }

    #[test]
    // KoalaBear: the transform tree's interpolant equals the Karatsuba tree's at every threshold.
    fn test_interpolation_agrees_over_koalabear() {
        agrees_with_shipped_tree::<KoalaBear>(606);
    }

    #[test]
    // Goldilocks: the transform tree's interpolant equals the Karatsuba tree's at every threshold.
    fn test_interpolation_agrees_over_goldilocks() {
        agrees_with_shipped_tree::<Goldilocks>(607);
    }

    #[test]
    // BN254 Fr: the transform tree's interpolant equals the Karatsuba tree's at every threshold.
    fn test_interpolation_agrees_over_bn254() {
        agrees_with_shipped_tree::<Bn254Fr>(608);
    }

    #[test]
    // Multipoint evaluation down the transform tree matches the shipped `multipoint_evaluate`.
    fn test_evaluation_agrees_with_multipoint_evaluate() {
        let mut rng = StdRng::seed_from_u64(609);
        for n in [5usize, 200, 777] {
            let xs: Vec<KoalaBear> = random_points::<KoalaBear>(n, &mut rng)
                .into_iter()
                .map(|(x, _)| x)
                .collect();
            let f = UnivariatePolynomial::new(
                &(0..n)
                    .map(|_| KoalaBear::random(&mut rng))
                    .collect::<Vec<_>>(),
            );
            let expected = multipoint_evaluate(&f, &xs);
            for threshold in [0usize, 32, usize::MAX] {
                let kernel = TransformKernel::<KoalaBear>::new(n + 1, threshold, &mut rng).unwrap();
                let tree = TransformTree::build(&xs, &kernel);
                assert_eq!(tree.evaluate(f.coefficients()), expected, "n = {n}");
            }
        }
    }

    #[test]
    // A transform kernel's Newton remainders take the library's division, whose cyclic products are counted, and agree with Horner.
    fn test_transform_kernel_divides_through_the_library() {
        use crate::poly::univariate::product::transform_products;
        let mut rng = StdRng::seed_from_u64(2595);
        let n = 2048;
        let xs: Vec<Goldilocks> = random_points::<Goldilocks>(n, &mut rng)
            .into_iter()
            .map(|(x, _)| x)
            .collect();
        let f: Vec<Goldilocks> = (0..n).map(|_| Goldilocks::random(&mut rng)).collect();
        let expected: Vec<Goldilocks> = {
            let f = UnivariatePolynomial::new(&f);
            xs.iter().map(|x| f.eval(x)).collect()
        };
        let kernel = TransformKernel::<Goldilocks>::new(n + 1, 128, &mut rng).unwrap();
        let tree = TransformTree::build(&xs, &kernel);
        let before = transform_products();
        assert_eq!(tree.evaluate(&f), expected);
        assert!(transform_products() > before);
        // The control kernel keeps its own Karatsuba Newton route, which takes no transform.
        let control = TransformKernel::<Goldilocks>::new(n + 1, usize::MAX, &mut rng).unwrap();
        let tree = TransformTree::build(&xs, &control);
        let before = transform_products();
        assert_eq!(tree.evaluate(&f), expected);
        assert_eq!(transform_products(), before);
    }

    #[test]
    // The cyclic monic product on exactly `deg` points unwraps to the true product.
    fn test_monic_wrapped_product_is_exact() {
        let mut rng = StdRng::seed_from_u64(610);
        let kernel = TransformKernel::<KoalaBear>::new(257, 0, &mut rng).unwrap();
        for (da, db) in [(1usize, 1usize), (3, 5), (64, 64), (100, 156), (128, 128)] {
            let mut a: Vec<KoalaBear> = (0..da).map(|_| KoalaBear::random(&mut rng)).collect();
            a.push(KoalaBear::new(1));
            let mut b: Vec<KoalaBear> = (0..db).map(|_| KoalaBear::random(&mut rng)).collect();
            b.push(KoalaBear::new(1));
            let expected = &UnivariatePolynomial::new(&a) * &UnivariatePolynomial::new(&b);
            let mut product = vec![KoalaBear::zero(); a.len() + b.len() - 1];
            kernel.mul_monic_into(&a, &b, &mut product, &mut Scratch::default());
            assert_eq!(UnivariatePolynomial::new(&product), expected, "{da} x {db}");
        }
    }

    #[test]
    // A product whose shorter operand is below the kernel's short floor stays on Karatsuba, however long the product.
    fn test_a_short_operand_keeps_a_product_off_the_transform() {
        let mut rng = StdRng::seed_from_u64(2616);
        let kernel = TransformKernel::<Bn254Fr>::new(4097, 128, &mut rng).unwrap();
        let floor = kernel.short_floor();
        assert!(floor > 1 && floor <= 128, "floor {floor}");
        // The remnant a `2^k + 1`-point tree multiplies into its `2^k` node at the top.
        assert!(!kernel.uses_transform_for(2, 2049));
        assert!(!kernel.uses_transform_for(floor - 1, 2048 + floor - 1));
        assert!(kernel.uses_transform_for(floor, 2048 + floor));
        // A balanced product past the threshold takes the transform, one below it does not.
        assert!(kernel.uses_transform_for(1025, 2049));
        assert!(!kernel.uses_transform_for(64, 128));
        // The control kernel never does.
        let control = TransformKernel::<Bn254Fr>::new(4097, usize::MAX, &mut rng).unwrap();
        assert!(!control.uses_transform_for(1025, 2049));
    }

    #[test]
    // Just past each power of two the transform tree's interpolant equals the Karatsuba tree's, for small and large remnants.
    fn test_interpolation_agrees_past_each_power_of_two() {
        fn check<F: KnownOrder>(seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            for k in [7u32, 8, 9] {
                for r in [1usize, 2, 3, 31, 63, 64, 65, 80, 127] {
                    let n = (1 << k) + r;
                    let points = random_points::<F>(n, &mut rng);
                    let expected = karatsuba_interpolate(&points);
                    for threshold in [64usize, transform_tree_threshold::<F>()] {
                        let kernel = TransformKernel::<F>::new(n + 1, threshold, &mut rng).unwrap();
                        assert_eq!(
                            transform_tree_interpolate_unstable(&points, &kernel),
                            expected,
                            "n = {n}, threshold = {threshold}"
                        );
                    }
                }
            }
        }
        check::<Goldilocks>(2616);
        check::<Bn254Fr>(2617);
    }

    #[test]
    // The measured-threshold kernel interpolates to the shipped tree's polynomial across each tier's threshold.
    fn test_measured_kernel_agrees_across_its_threshold() {
        fn check<F: KnownOrder>(seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            let t = transform_tree_threshold::<F>();
            for n in [t / 2, t + 1, 2 * t + 3] {
                let points = random_points::<F>(n, &mut rng);
                let kernel = TransformKernel::<F>::measured(n + 1, &mut rng).unwrap();
                assert_eq!(
                    transform_tree_interpolate_unstable(&points, &kernel),
                    karatsuba_interpolate(&points),
                    "n = {n}"
                );
            }
        }
        assert_eq!(transform_tree_threshold::<KoalaBear>(), 2048);
        assert_eq!(transform_tree_threshold::<Goldilocks>(), 128);
        assert_eq!(transform_tree_threshold::<Bn254Fr>(), 128);
        check::<KoalaBear>(612);
        check::<Goldilocks>(613);
        check::<Bn254Fr>(614);
    }

    #[test]
    // A field whose two-adicity cannot host the domain is refused, and the control kernel is not.
    fn test_mersenne31_cannot_host_a_transform_kernel() {
        let mut rng = StdRng::seed_from_u64(611);
        assert!(TransformKernel::<Mersenne31>::new(1024, 0, &mut rng).is_err());
        assert!(TransformKernel::<Mersenne31>::new(1024, usize::MAX, &mut rng).is_ok());
    }

    /// Runs `f` and returns how many times it took the transform tree.
    fn dispatches_during(f: impl FnOnce()) -> usize {
        TRANSFORM_DISPATCHES.with(|count| count.set(0));
        f();
        TRANSFORM_DISPATCHES.with(|count| count.get())
    }

    #[test]
    // The dispatch kernel exists exactly from the entry's point floor, past the threshold, where the field has the root.
    fn test_dispatch_kernel_follows_floor_threshold_and_root() {
        fn check<F: FiniteField>() {
            for entry in [Entry::Interpolation, Entry::Evaluation] {
                let from = transform_tree_dispatch_from::<F>(entry);
                let threshold = transform_tree_threshold::<F>();
                // The smallest point count with both: at least the floor, a domain past the threshold.
                let first = from.max(threshold);
                if first > 1 << 20 {
                    assert!(TransformKernel::<F>::dispatched(entry, 1 << 20, 1 << 21).is_none());
                    continue;
                }
                assert!(
                    TransformKernel::<F>::dispatched(entry, first, first + 1).is_some(),
                    "{entry:?} at {first}"
                );
                assert!(TransformKernel::<F>::dispatched(entry, first - 1, first).is_none());
                // The floor counts points, apart from the domain's length.
                if from > 0 {
                    let below = from - 1;
                    assert!(TransformKernel::<F>::dispatched(entry, below, 4 * from).is_none());
                }
            }
        }
        check::<KoalaBear>();
        check::<Goldilocks>();
        check::<Bn254Fr>();
        for entry in [Entry::Interpolation, Entry::Evaluation] {
            assert!(TransformKernel::<Mersenne31>::dispatched(entry, 1 << 16, 1 << 16).is_none());
            // Beyond the two-adicity (28 for BN254) no domain exists, so there is no kernel either.
            let past = (1 << 28) + 1;
            assert!(TransformKernel::<Bn254Fr>::dispatched(entry, past, past).is_none());
        }
    }

    #[test]
    // Over Goldilocks and BN254 evaluation never dispatches at fewer points than interpolation.
    fn test_no_tier_dispatches_evaluation_below_interpolation() {
        // Evaluation has no combine, which is where this tree gains, so it never dispatches
        // earlier than interpolation does.
        fn check<F: FiniteField>() {
            assert!(
                transform_tree_dispatch_from::<F>(Entry::Evaluation)
                    >= transform_tree_dispatch_from::<F>(Entry::Interpolation)
            );
        }
        check::<Goldilocks>();
        check::<Bn254Fr>();
    }

    /// The smallest point count at which `entry` reaches the transform tree over `F` through its
    /// public function: at least the floor, a domain past the threshold, and past the tree
    /// crossover, below which the public function asks for no tree. `None` for never.
    fn first_dispatch<F: FiniteField>(entry: Entry) -> Option<usize> {
        let from = transform_tree_dispatch_from::<F>(entry);
        let crossover = match entry {
            Entry::Interpolation => tree_crossover::<F>(),
            Entry::Evaluation => evaluation_crossover::<F>(),
        };
        (from != usize::MAX).then(|| from.max(transform_tree_threshold::<F>()).max(crossover + 1))
    }

    #[test]
    // Over BN254 both public entry points take the transform tree exactly from their floors.
    fn test_the_wide_tier_dispatches_from_its_floors() {
        type F = Bn254Fr;
        let mut rng = StdRng::seed_from_u64(2598);
        let interpolations = |n: usize, rng: &mut StdRng| {
            let points = random_points::<F>(n, rng);
            dispatches_during(|| drop(lagrange_interpolate(points)))
        };
        let evaluations = |n: usize, rng: &mut StdRng| {
            let xs: Vec<F> = (0..n).map(|_| F::random(rng)).collect();
            let f = UnivariatePolynomial::new(&(0..n).map(|_| F::random(rng)).collect::<Vec<_>>());
            dispatches_during(|| drop(multipoint_evaluate(&f, &xs)))
        };
        for (entry, count) in [
            (
                Entry::Interpolation,
                &interpolations as &dyn Fn(usize, &mut StdRng) -> usize,
            ),
            (Entry::Evaluation, &evaluations),
        ] {
            match first_dispatch::<F>(entry) {
                Some(first) => {
                    assert_eq!(count(first, &mut rng), 1, "{entry:?} at {first}");
                    assert_eq!(count(first - 1, &mut rng), 0, "{entry:?} at {}", first - 1);
                }
                // Never: not even at twice the largest size the floors are read from here.
                None => assert_eq!(count(1024, &mut rng), 0, "{entry:?} at 1024"),
            }
        }
    }

    #[test]
    // `lagrange_interpolate` takes the transform tree over NTT-friendly fields above threshold only.
    fn test_lagrange_interpolate_reaches_the_transform_tree() {
        let mut rng = StdRng::seed_from_u64(783);
        // From the floor, past the threshold and past the tree crossover (below which
        // `lagrange_interpolate` takes the quadratic form and asks for no tree) the 8-byte tier
        // dispatches, and one point short of the floor it does not.
        let from = transform_tree_dispatch_from::<Goldilocks>(Entry::Interpolation);
        let first = from
            .max(transform_tree_threshold::<Goldilocks>())
            .max(tree_crossover::<Goldilocks>() + 1);
        let goldilocks = random_points::<Goldilocks>(first, &mut rng);
        assert_eq!(
            dispatches_during(|| drop(lagrange_interpolate(goldilocks))),
            1
        );
        if from > transform_tree_threshold::<Goldilocks>() {
            let short = random_points::<Goldilocks>(from - 1, &mut rng);
            assert_eq!(dispatches_during(|| drop(lagrange_interpolate(short))), 0);
        }
        // 100 points are under the transform threshold (and, off aarch64, the tree crossover).
        let small = random_points::<Goldilocks>(100, &mut rng);
        assert_eq!(dispatches_during(|| drop(lagrange_interpolate(small))), 0);
        // KoalaBear's threshold is 2048 where it dispatches at all, so 1000 points stay on the
        // Karatsuba tree.
        let koala = random_points::<KoalaBear>(1000, &mut rng);
        assert_eq!(dispatches_during(|| drop(lagrange_interpolate(koala))), 0);
        // Mersenne-31 has no domain at all.
        let mersenne = random_points::<Mersenne31>(3000, &mut rng);
        assert_eq!(
            dispatches_during(|| drop(lagrange_interpolate(mersenne))),
            0
        );
    }

    #[test]
    // Through the public entry, the interpolant equals the Karatsuba tree's on both sides of dispatch.
    fn test_lagrange_interpolate_agrees_with_karatsuba_tree() {
        fn check<F: KnownOrder>(sizes: &[usize], seed: u64) {
            let mut rng = StdRng::seed_from_u64(seed);
            for &n in sizes {
                let points = random_points::<F>(n, &mut rng);
                assert_eq!(
                    lagrange_interpolate(points.clone()),
                    karatsuba_interpolate(&points),
                    "n = {n}"
                );
            }
        }
        check::<Goldilocks>(&[129, 130, 256, 257, 383, 384, 777], 7830);
        check::<Bn254Fr>(&[129, 300], 7831);
        check::<KoalaBear>(&[2048, 2100], 7832);
        check::<Mersenne31>(&[300], 7833);
    }

    #[test]
    // `multipoint_evaluate` takes the transform tree where its floor says, and matches Horner, for `f` below and above `n` in degree.
    fn test_multipoint_evaluate_agrees_with_horner() {
        let mut rng = StdRng::seed_from_u64(7834);
        let n = 300;
        // Below the evaluation crossover `multipoint_evaluate` runs Horner and asks for no tree.
        let dispatches = usize::from(
            n >= transform_tree_dispatch_from::<Goldilocks>(Entry::Evaluation)
                && n > evaluation_crossover::<Goldilocks>()
                && n + 1 > transform_tree_threshold::<Goldilocks>(),
        );
        let xs: Vec<Goldilocks> = random_points::<Goldilocks>(n, &mut rng)
            .into_iter()
            .map(|(x, _)| x)
            .collect();
        for degree in [0usize, 10, n - 1, n, n + 1, 3 * n] {
            let f = UnivariatePolynomial::new(
                &(0..=degree)
                    .map(|_| Goldilocks::random(&mut rng))
                    .collect::<Vec<_>>(),
            );
            let expected: Vec<Goldilocks> = xs.iter().map(|x| f.eval(x)).collect();
            let mut actual = Vec::new();
            let count = dispatches_during(|| actual = multipoint_evaluate(&f, &xs));
            assert_eq!(count, dispatches, "degree {degree}");
            assert_eq!(actual, expected, "degree {degree}");
        }
        let zero = UnivariatePolynomial::new(&[Goldilocks::zero()]);
        assert_eq!(multipoint_evaluate(&zero, &xs), vec![Goldilocks::zero(); n]);
    }
}
