//! #1184 item 2: an opt-in Monte Carlo zero test for the signature engine's serial cascade.
//!
//! A sketch is a vector `w` over a batch's columns with `⟨w, q⟩ = 0` for every pivot `q` the
//! engine would offer the next row: each reducer of strictly smaller signature, and at a column no
//! such reducer leads, the element an earlier target of the batch left there. That set is
//! triangular, so a row reduces to zero exactly when it lies in its span, and then `⟨w, row⟩ = 0`
//! for every such `w`. `w` is a uniform draw on the columns without a pivot and
//! `w[c] = −⟨tail of the pivot at c, w⟩` on the rest, so it is uniform on the span's annihilator
//! and a row outside the span passes one sketch with probability at most the field's atom
//! (`docs/research/m37-row-zero-test-count.md` §2, `false-zero-bound.md` §8).
//!
//! The pivot set changes between rows. A changed column is recomputed and its difference pushed,
//! rightmost column first, to every pivot with an entry there (the count's eager schedule). The
//! index of pivots by column holds each coefficient beside its pivot and grows as pivots enter:
//! an index of every reducer, read through to the rows, cost more than the products it saved.
//!
//! A row the test rules zero is settled as a zero row without being reduced. **A false pass is
//! not a lost row only:** the engine records the row's signature as a syzygy signature, which
//! prunes later pairs, so the output can be short of a Gröbner basis while every element stays in
//! the ideal. The bound is on that event for the whole call ([`SketchZeros::run_bound`]).

use std::{cmp::Ordering, collections::BinaryHeap};

use rand::{rngs::StdRng, SeedableRng};

use super::signature::Signature;
use crate::{fields::KnownOrder, grobner::SeedSource, poly::MonomialOrder, FiniteField};

const NONE: u32 = u32::MAX;

/// The most sketch vectors a test may read.
pub const MAX_SKETCHES: u32 = 64;

/// The signature engine's Monte Carlo zero test. Read only by
/// [`sig_f4_monte_carlo`](super::sig_f4_monte_carlo); the exact entry points refuse a
/// [`SigF4Options`](super::SigF4Options) that carries one.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct SketchZeros {
    /// The seed. A call is a deterministic function of the input, the options and this seed; batch
    /// `k` draws from a stream derived from `(seed, k)`.
    pub seed: u64,
    /// Where [`Self::seed`] came from, reported in the guarantee.
    pub seed_source: SeedSource,
    /// Sketch vectors a test reads, or `None` for the least `s` whose test passes a nonzero row
    /// with probability at most `2^-31`: 2 at a 31-bit prime, 1 at a 64-bit one.
    pub sketches: Option<u32>,
    /// The cap: nonzero rows the call may test. Each is one chance of a false pass, so the
    /// whole-call bound is this many times one test's. Past it every row is reduced exactly.
    pub max_failures: u64,
    /// The gate. Sketching starts after a batch reduced in full whose zero rows cost at least this
    /// many products for each matrix entry and sketch vector, and stops after a sketched batch
    /// that ruled no row or whose sketch cost more products than its reductions. `0` sketches
    /// every batch, the first included.
    pub min_reuse: u32,
    /// Repetitions of the randomized output check
    /// ([`randomized_output_check`](crate::grobner::randomized_output_check)) after the run, or `0`
    /// for none. A rejection makes the call recompute exactly.
    pub output_check: u32,
    /// Derived state; see [`SketchState`].
    pub state: SketchState,
}

/// What [`sig_f4_monte_carlo`](super::sig_f4_monte_carlo) derives from the field before the run.
/// A caller leaves it at its default.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct SketchState {
    /// `floor(1024 · −log2(atom))`: the evidence one sketch vector gives, in thousandths of a bit.
    pub millibits: u32,
    /// The sketch vectors in use.
    pub sketches: u32,
}

impl SketchZeros {
    /// `-log2` of the bound one test meets when [`Self::sketches`] is `None`.
    pub const TEST_BITS: u32 = 31;
    /// The default cap on tested nonzero rows.
    pub const DEFAULT_MAX_FAILURES: u64 = 1 << 20;
    /// The default gate; see [`Self::min_reuse`] and `docs/research/m37-row-zero-test.md` §3.
    pub const DEFAULT_MIN_REUSE: u32 = 2;

    /// The field's own test strength, a cap of `2^20` tested nonzero rows, the gate at 2, no output
    /// check, and a caller's seed. The bound then holds for inputs chosen independently of the
    /// seed.
    pub const fn new(seed: u64) -> Self {
        Self {
            seed,
            seed_source: SeedSource::Fixed,
            sketches: None,
            max_failures: Self::DEFAULT_MAX_FAILURES,
            min_reuse: Self::DEFAULT_MIN_REUSE,
            output_check: 0,
            state: SketchState {
                millibits: 0,
                sketches: 0,
            },
        }
    }

    /// As [`Self::new`] with a seed drawn from the operating system, so the bound holds for every
    /// input. The seed is recorded in the configuration and in the result.
    pub fn from_entropy() -> Self {
        use rand::RngCore;
        Self {
            seed_source: SeedSource::Entropy,
            ..Self::new(rand::rngs::OsRng.next_u64())
        }
    }

    /// This configuration with the field's evidence and the test strength filled in, or `None`
    /// when the strength is zero or above [`MAX_SKETCHES`].
    pub(super) fn resolved<F: KnownOrder>(self) -> Option<Self> {
        let atom = crate::grobner::f4::monte_carlo::atom::<F>();
        let millibits = (-atom.log2() * 1024.0).floor().clamp(0.0, u32::MAX as f64) as u32;
        let sketches = match self.sketches {
            Some(s) => s,
            None if millibits == 0 => return None,
            None => (Self::TEST_BITS * 1024).div_ceil(millibits),
        };
        (1..=MAX_SKETCHES).contains(&sketches).then_some(Self {
            state: SketchState {
                millibits,
                sketches,
            },
            ..self
        })
    }

    /// The whole-call bound this configuration states once resolved: the cap times one test's
    /// false-pass probability, `max_failures · atom^sketches`, and `1` before it is resolved.
    pub fn run_bound(&self) -> f64 {
        if self.state.sketches == 0 {
            return 1.0;
        }
        let bits = f64::from(self.state.millibits) * f64::from(self.state.sketches) / 1024.0;
        (self.max_failures as f64 * 0.5_f64.powf(bits)).min(1.0)
    }
}

/// What the zero test did. Zero throughout on the exact route.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SketchStatistics {
    /// Batches that kept a sketch.
    pub batches: usize,
    /// Rows tested.
    pub tests: usize,
    /// Rows ruled zero without being reduced.
    pub rows_ruled_zero: usize,
    /// Tests that failed: nonzero rows found, the events the bound counts.
    pub failures: u64,
    /// Coefficient products the sketches cost: recomputing columns, pushing changes and the tests.
    pub products: u64,
    /// Whether the cap stopped the tests before the run ended.
    pub capped: bool,
}

/// SplitMix64's finalizer, to spread `(seed, batch)` over the seed space.
fn split_mix(mut z: u64) -> u64 {
    z = z.wrapping_add(0x9e37_79b9_7f4a_7c15);
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The seed of a stream of the call's seed: batch `index`, or `u64::MAX` for the output check.
pub(super) fn stream(seed: u64, index: u64) -> u64 {
    split_mix(seed ^ split_mix(index))
}

/// One call's zero test: the cap's count, the batch counter and the gate.
pub(super) struct SketchRun {
    config: SketchZeros,
    failures: u64,
    batch: u64,
    /// Whether the gate is open for the next batch.
    on: bool,
    /// The batch just closed, if it was sketched: rows ruled and the sketch's products.
    sketched: Option<(usize, u64)>,
    /// Products the last batch's ruled rows would have cost, estimated at its reduced rows' mean,
    /// so the reuse rules that read a batch's products see about the exact run's figure.
    pub(super) skipped: u64,
}

impl SketchRun {
    pub(super) fn new(config: SketchZeros) -> Self {
        Self {
            config,
            failures: 0,
            batch: 0,
            on: config.min_reuse == 0,
            sketched: None,
            skipped: 0,
        }
    }

    /// Whether the next batch keeps a sketch: the gate is open and the cap is not reached.
    pub(super) fn admits(&self) -> bool {
        self.on && self.failures < self.config.max_failures
    }

    /// Sets the gate from the batch just eliminated: its `products`, those spent on zero rows, and
    /// its matrix `entries`. A sketched batch has no zero-row products to read, so it is judged by
    /// what the sketch did.
    pub(super) fn observe(&mut self, products: u64, zero_products: u64, entries: u64) {
        let sketched = self.sketched.take();
        if self.config.min_reuse == 0 {
            return;
        }
        self.on = match sketched {
            Some((ruled, cost)) => ruled > 0 && cost <= products,
            None => {
                let needed = u128::from(self.config.min_reuse)
                    * u128::from(self.config.state.sketches)
                    * u128::from(entries);
                entries > 0 && u128::from(zero_products) >= needed
            }
        };
    }

    /// The sketch of a batch whose monic reducer rows are `reducers`, with `at[c]` the reducer
    /// leading at column `c`.
    pub(super) fn begin<'a, const N: usize, F: FiniteField>(
        &mut self,
        reducers: &'a [Vec<(u32, F)>],
        sigs: &[Signature<N>],
        at: &[u32],
        order: MonomialOrder,
    ) -> BatchSketch<'a, N, F> {
        let seed = stream(self.config.seed, self.batch);
        self.batch += 1;
        BatchSketch::new(
            reducers,
            sigs,
            at,
            order,
            self.config.state.sketches as usize,
            seed,
            self.config.max_failures - self.failures,
        )
    }

    /// Closes a batch of `rows` rows whose reduced ones cost `products`.
    pub(super) fn end<const N: usize, F>(
        &mut self,
        sketch: &BatchSketch<'_, N, F>,
        stats: &mut SketchStatistics,
        products: u64,
        rows: usize,
    ) {
        self.failures += sketch.failures;
        stats.batches += 1;
        stats.tests += sketch.tests;
        stats.rows_ruled_zero += sketch.ruled;
        stats.failures += sketch.failures;
        stats.products += sketch.products;
        stats.capped = self.failures >= self.config.max_failures;
        self.sketched = Some((sketch.ruled, sketch.products));
        let reduced = rows.saturating_sub(sketch.ruled) as u128;
        let skipped = (u128::from(products) * sketch.ruled as u128).checked_div(reduced);
        self.skipped = skipped.unwrap_or(0).min(u128::from(u64::MAX)) as u64;
    }
}

/// One batch's sketch vectors, kept current as the cascade moves through the batch.
pub(super) struct BatchSketch<'a, const N: usize, F> {
    order: MonomialOrder,
    reducers: &'a [Vec<(u32, F)>],
    s: usize,
    /// The reducers that lead a column, by increasing signature, and how many are admitted.
    queue: Vec<(Signature<N>, u32)>,
    next: usize,
    /// Each reducer's lead column, and this batch's elements as pivot rows (pivot id
    /// `reducers.len() + k`).
    column_of: Vec<u32>,
    elements: Vec<Vec<(u32, F)>>,
    /// The pivot at each column, and by pivot id the column it holds: `NONE` for a reducer not
    /// yet admitted and an element a reducer replaced.
    pivot: Vec<u32>,
    lead_of: Vec<u32>,
    /// By column, the pivots admitted so far with an entry there right of their lead, and the
    /// entry's coefficient.
    users: Vec<Vec<(u32, F)>>,
    /// `s` values a column, for `w` and for the changes waiting to reach a column.
    w: Vec<F>,
    pending: Vec<F>,
    changed: Vec<bool>,
    queued: Vec<bool>,
    heap: BinaryHeap<u32>,
    delta: Vec<F>,
    budget: u64,
    pub(super) failures: u64,
    pub(super) tests: usize,
    pub(super) ruled: usize,
    pub(super) products: u64,
}

impl<'a, const N: usize, F: FiniteField> BatchSketch<'a, N, F> {
    fn new(
        reducers: &'a [Vec<(u32, F)>],
        sigs: &[Signature<N>],
        at: &[u32],
        order: MonomialOrder,
        s: usize,
        seed: u64,
        budget: u64,
    ) -> Self {
        let ncols = at.len();
        let mut column_of = vec![NONE; reducers.len()];
        let mut queue = Vec::new();
        for (c, &r) in at.iter().enumerate() {
            if r != NONE {
                column_of[r as usize] = c as u32;
                queue.push((sigs[r as usize], r));
            }
        }
        queue.sort_by(|a, b| a.0.cmp_in(&b.0, order).then(a.1.cmp(&b.1)));
        let mut rng = StdRng::seed_from_u64(seed);
        Self {
            order,
            reducers,
            s,
            queue,
            next: 0,
            column_of,
            elements: Vec::new(),
            pivot: vec![NONE; ncols],
            lead_of: vec![NONE; reducers.len()],
            users: vec![Vec::new(); ncols],
            w: (0..ncols * s).map(|_| F::random(&mut rng)).collect(),
            pending: vec![F::zero(); ncols * s],
            changed: vec![false; ncols],
            queued: vec![false; ncols],
            heap: BinaryHeap::new(),
            delta: vec![F::zero(); s],
            budget,
            failures: 0,
            tests: 0,
            ruled: 0,
            products: 0,
        }
    }

    fn mark(&mut self, c: usize) {
        self.changed[c] = true;
        if !self.queued[c] {
            self.queued[c] = true;
            self.heap.push(c as u32);
        }
    }

    /// Recomputes the changed columns and pushes each change to the pivots that read it, rightmost
    /// column first: a pivot's tail lies right of its lead.
    fn sweep(&mut self) {
        let Self {
            reducers,
            s,
            elements,
            pivot,
            lead_of,
            users,
            w,
            pending,
            changed,
            queued,
            heap,
            delta,
            products,
            ..
        } = self;
        let s = *s;
        let count = reducers.len();
        while let Some(j) = heap.pop() {
            let j = j as usize;
            queued[j] = false;
            if std::mem::take(&mut changed[j]) {
                let id = pivot[j] as usize;
                let tail = match id.checked_sub(count) {
                    Some(k) => &elements[k][1..],
                    None => &reducers[id][1..],
                };
                delta.fill(F::zero());
                for &(cc, v) in tail {
                    let at = cc as usize * s;
                    for (d, &x) in delta.iter_mut().zip(&w[at..at + s]) {
                        *d -= v * x;
                    }
                }
                *products += (tail.len() * s) as u64;
                for (k, d) in delta.iter_mut().enumerate() {
                    *d -= w[j * s + k];
                    pending[j * s + k] = F::zero();
                }
            } else {
                for (k, d) in delta.iter_mut().enumerate() {
                    *d = std::mem::replace(&mut pending[j * s + k], F::zero());
                }
            }
            if delta.iter().all(F::is_zero) {
                continue;
            }
            for (k, &d) in delta.iter().enumerate() {
                w[j * s + k] += d;
            }
            let mut push = |at: usize, a: F| {
                // A changed column is recomputed whole when the sweep reaches it.
                if changed[at] {
                    return;
                }
                for (k, &d) in delta.iter().enumerate() {
                    pending[at * s + k] -= a * d;
                }
                *products += s as u64;
                if !queued[at] {
                    queued[at] = true;
                    heap.push(at as u32);
                }
            };
            for &(id, a) in &users[j] {
                let at = lead_of[id as usize];
                if at != NONE {
                    push(at as usize, a);
                }
            }
        }
    }

    /// Whether the test rules the row of signature `t`, built as `entries`, zero. Admits the
    /// reducers below `t` and brings the sketches up to date first. Past the cap it tests nothing.
    pub(super) fn rules_zero(&mut self, t: &Signature<N>, entries: &[(u32, F)]) -> bool {
        if self.failures >= self.budget {
            return false;
        }
        while let Some(&(sig, r)) = self.queue.get(self.next) {
            if sig.cmp_in(t, self.order) != Ordering::Less {
                break;
            }
            self.next += 1;
            let c = self.column_of[r as usize] as usize;
            let old = self.pivot[c];
            if old != NONE {
                self.lead_of[old as usize] = NONE;
            }
            self.pivot[c] = r;
            self.lead_of[r as usize] = c as u32;
            for &(cc, v) in &self.reducers[r as usize][1..] {
                self.users[cc as usize].push((r, v));
            }
            self.mark(c);
        }
        if !self.heap.is_empty() {
            self.sweep();
        }
        self.tests += 1;
        self.products += (entries.len() * self.s) as u64;
        let s = self.s;
        self.delta.fill(F::zero());
        for &(c, v) in entries {
            let at = c as usize * s;
            for (d, &x) in self.delta.iter_mut().zip(&self.w[at..at + s]) {
                *d += v * x;
            }
        }
        let zero = self.delta.iter().all(F::is_zero);
        if zero {
            self.ruled += 1;
        } else {
            self.failures += 1;
        }
        zero
    }

    /// A new element's monic row: the pivot at its lead for every later row no reducer serves
    /// there.
    pub(super) fn element(&mut self, row: &[(u32, F)]) {
        if self.failures >= self.budget {
            return;
        }
        let c = row[0].0 as usize;
        debug_assert_eq!(self.pivot[c], NONE);
        let id = (self.reducers.len() + self.elements.len()) as u32;
        self.pivot[c] = id;
        self.lead_of.push(c as u32);
        for &(cc, v) in &row[1..] {
            self.users[cc as usize].push((id, v));
        }
        self.elements.push(row.to_vec());
        self.mark(c);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{PrimeFieldElement64, Zp2147483647, Zp32003},
        grobner::{
            benchmark_systems::{eco, katsura},
            f4::{certify_f4_output, f4, F4Error},
            randomized_output_check,
            sigf4::{
                sig_f4_columns_reported, sig_f4_monte_carlo, sig_f4_reported, SigF4Error,
                SigF4Options,
            },
            OutputCheckOutcome, ProbabilisticRoute,
        },
        Monomial, MultivariatePolynomial,
    };

    type Goldilocks = PrimeFieldElement64<18446744069414584321>;
    type M31 = Zp2147483647;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn sig(d: u32) -> Signature<1> {
        Signature::new(Monomial::new(&[d]), 0)
    }

    fn row(entries: &[(u32, u64)]) -> Vec<(u32, M31)> {
        entries
            .iter()
            .map(|&(c, v)| (c, <M31 as FiniteField>::new(v)))
            .collect()
    }

    fn sketch<'a>(
        reducers: &'a [Vec<(u32, M31)>],
        sigs: &[Signature<1>],
        at: &[u32],
    ) -> BatchSketch<'a, 1, M31> {
        BatchSketch::new(reducers, sigs, at, GREVLEX, 2, 7, u64::MAX)
    }

    /// The field decides the strength: two vectors at a 31-bit prime and one at a 64-bit prime,
    /// and the bound is the cap times one test's false-pass probability.
    #[test]
    fn test_the_field_sets_the_strength_and_the_cap_sets_the_bound() {
        let m31 = SketchZeros::new(1).resolved::<M31>().unwrap();
        let wide = SketchZeros::new(1).resolved::<Goldilocks>().unwrap();
        assert_eq!((m31.state.sketches, wide.state.sketches), (2, 1));
        assert_eq!(SketchZeros::new(1).run_bound(), 1.0);
        assert!(m31.run_bound() <= 0.5_f64.powi(41) && m31.run_bound() > 0.5_f64.powi(43));
        assert!(wide.run_bound() <= 0.5_f64.powi(43) && wide.run_bound() > 0.5_f64.powi(45));
        let three = SketchZeros {
            sketches: Some(3),
            max_failures: 1,
            ..SketchZeros::new(1)
        };
        let three = three.resolved::<Zp32003>().unwrap();
        assert_eq!(three.state.sketches, 3);
        assert!(three.run_bound() <= 32003f64.powi(-3) * 1.01);
        let none = SketchZeros {
            sketches: Some(0),
            ..SketchZeros::new(1)
        };
        assert!(none.resolved::<M31>().is_none());
    }

    /// A reducer is in the sketch only once a row's signature passes its own, so a row equal to a
    /// reducer of larger signature is not ruled zero and a later copy of it is.
    #[test]
    fn test_a_reducer_enters_the_sketch_when_a_signature_passes_it() {
        let reducers = [row(&[(0, 1), (2, 5)]), row(&[(1, 1), (2, 7), (3, 1)])];
        let mut sketch = sketch(&reducers, &[sig(4), sig(2)], &[0, 1, NONE, NONE]);
        assert!(!sketch.rules_zero(&sig(3), &reducers[0]));
        assert!(sketch.rules_zero(&sig(3), &reducers[1]));
        assert!(sketch.rules_zero(&sig(5), &reducers[0]));
        assert_eq!((sketch.tests, sketch.ruled, sketch.failures), (3, 2, 1));
    }

    /// An element is a pivot for the rows after it, through the pivot left of it that reads its
    /// column, until a reducer admitted at its column replaces it.
    #[test]
    fn test_an_element_is_a_pivot_until_a_reducer_takes_its_column() {
        let reducers = [row(&[(0, 1), (1, 3), (3, 2)]), row(&[(1, 1), (2, 4)])];
        let mut sketch = sketch(&reducers, &[sig(1), sig(6)], &[0, 1, NONE, NONE]);
        let element = row(&[(1, 1), (3, 9)]);
        assert!(!sketch.rules_zero(&sig(2), &element));
        sketch.element(&element);
        // 2·(reducer 0) − 6·(the element): in the span only through the element.
        let target = row(&[(0, 2), (3, 2147483647 - 50)]);
        assert!(sketch.rules_zero(&sig(3), &target));
        // Past signature 6 the reducer holds column 1, so the element is no longer in the span.
        assert!(!sketch.rules_zero(&sig(7), &element));
        assert!(sketch.rules_zero(&sig(7), &reducers[1]));
    }

    /// Past its budget of failures a sketch tests nothing and rules nothing.
    #[test]
    fn test_a_spent_budget_stops_the_tests() {
        let reducers = [row(&[(0, 1), (1, 3)])];
        let mut sketch =
            BatchSketch::<1, M31>::new(&reducers, &[sig(1)], &[0, NONE], GREVLEX, 2, 7, 1);
        assert!(!sketch.rules_zero(&sig(2), &row(&[(1, 1)])));
        assert!(!sketch.rules_zero(&sig(2), &reducers[0]));
        assert_eq!((sketch.tests, sketch.failures), (1, 1));
    }

    /// The gate opens after a full batch whose zero rows repay a sketch, stays open while a
    /// sketched batch rules rows for less than its reductions cost, and closes otherwise.
    #[test]
    fn test_the_gate_follows_what_the_last_batch_shows() {
        let config = SketchZeros::new(1).resolved::<M31>().unwrap();
        let mut run = SketchRun::new(config);
        assert!(!run.admits(), "never the first batch");
        run.observe(1000, 399, 100);
        assert!(
            !run.admits(),
            "zero rows below 2 products an entry and vector"
        );
        run.observe(1000, 400, 100);
        assert!(run.admits());
        run.sketched = Some((3, 50));
        run.observe(60, 0, 100);
        assert!(run.admits(), "a sketched batch that ruled rows cheaply");
        run.sketched = Some((3, 61));
        run.observe(60, 0, 100);
        assert!(!run.admits(), "the sketch cost more than the reductions");
        run.observe(1000, 400, 100);
        run.sketched = Some((0, 5));
        run.observe(60, 0, 100);
        assert!(!run.admits(), "a sketched batch that ruled nothing");
        let every = SketchZeros {
            min_reuse: 0,
            ..config
        };
        assert!(SketchRun::new(every).admits());
    }

    fn options(sketch_zeros: SketchZeros, workers: usize) -> SigF4Options {
        SigF4Options {
            sketch_zeros: Some(sketch_zeros),
            workers,
            ..SigF4Options::default()
        }
    }

    /// The Monte Carlo basis is the exact route's at a 31-bit and a 64-bit prime, on 1 and 4
    /// workers and three seeds, with zero rows ruled unreduced and the same batches and rows.
    #[test]
    fn test_the_basis_is_the_exact_routes_across_fields_workers_and_seeds() {
        fn check<const N: usize, F: KnownOrder>(system: &[MultivariatePolynomial<N, F>]) {
            let (exact, plain) = sig_f4_reported(system, GREVLEX, &SigF4Options::default());
            let exact = exact.unwrap();
            assert_eq!(plain.sketch, SketchStatistics::default(), "off by default");
            for workers in [1, 4] {
                for seed in [1, 2, 3] {
                    // The default gate, which rows this small may never open.
                    let gated = options(SketchZeros::new(seed), workers);
                    let run = sig_f4_monte_carlo(system, GREVLEX, &gated).unwrap();
                    assert_eq!(run.basis, exact, "gated, {workers} workers, seed {seed}");
                    let every = SketchZeros {
                        min_reuse: 0,
                        ..SketchZeros::new(seed)
                    };
                    let options = options(every, workers);
                    let run = sig_f4_monte_carlo(system, GREVLEX, &options).unwrap();
                    assert_eq!(run.basis, exact, "{workers} workers, seed {seed}");
                    let (g, st) = (run.guarantee, &run.statistics);
                    assert_eq!(g.route, ProbabilisticRoute::Signature);
                    assert_eq!((g.seed, g.failures), (seed, st.sketch.failures));
                    assert!(g.wrong_output_bound() <= 0.5_f64.powi(41) && !g.is_exact());
                    assert_eq!(
                        (st.batches, st.zero_rows, st.nonzero_rows),
                        (plain.batches, plain.zero_rows, plain.nonzero_rows)
                    );
                    assert!(st.sketch.rows_ruled_zero > 0, "{:?}", st.sketch);
                    assert!(st.sketch.rows_ruled_zero <= st.zero_rows);
                    assert_eq!(
                        st.sketch.tests,
                        st.sketch.rows_ruled_zero + st.sketch.failures as usize
                    );
                    assert!(st.coefficient_products < plain.coefficient_products);
                }
            }
        }
        check(&katsura::<7, M31>());
        check(&eco::<8, Goldilocks>());
    }

    /// With every batch sketched and no cap in reach, the test rules exactly the zero rows.
    #[test]
    fn test_an_ungated_sketch_rules_every_zero_row() {
        let system = katsura::<7, Goldilocks>();
        let all = SketchZeros {
            min_reuse: 0,
            ..SketchZeros::new(5)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(all, 1)).unwrap();
        let st = &run.statistics;
        assert_eq!(st.sketch.batches, st.batches);
        assert_eq!(st.sketch.rows_ruled_zero, st.zero_rows);
        assert_eq!(st.products_on_zero_rows, 0);
        assert_eq!(st.sketch.failures as usize, st.nonzero_rows);
        assert!(st.sketch.products > 0 && !st.sketch.capped);
    }

    /// The gate and the cap turn the test off: a gate no batch meets sketches none, and a cap of
    /// three stops after three nonzero rows and states three tests' bound.
    #[test]
    fn test_the_gate_and_the_cap_turn_the_test_off() {
        let system = katsura::<7, M31>();
        let (exact, plain) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
        let gated = SketchZeros {
            min_reuse: u32::MAX,
            ..SketchZeros::new(5)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(gated, 1)).unwrap();
        assert_eq!(run.statistics.sketch, SketchStatistics::default());
        assert_eq!(
            run.statistics.coefficient_products,
            plain.coefficient_products
        );
        let capped = SketchZeros {
            min_reuse: 0,
            max_failures: 3,
            ..SketchZeros::new(5)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(capped, 1)).unwrap();
        assert_eq!(&run.basis, exact.as_ref().unwrap());
        assert_eq!(
            (run.statistics.sketch.failures, run.guarantee.failures),
            (3, 3)
        );
        assert!(run.statistics.sketch.capped);
        let one = 0.5_f64.powi(62);
        assert!(run.guarantee.run_bound > 2.9 * one && run.guarantee.run_bound < 3.1 * one);
    }

    /// The exact entry points refuse the option, and the Monte Carlo one refuses to run without
    /// it or under the parallel cascade, which settles batches elsewhere.
    #[test]
    fn test_exact_entry_points_refuse_the_option() {
        let system = katsura::<4, M31>();
        let carrying = options(SketchZeros::new(1), 1);
        let (result, _) = sig_f4_reported(&system, GREVLEX, &carrying);
        assert!(matches!(result, Err(SigF4Error::Unsupported { .. })));
        let (columns, _) = sig_f4_columns_reported(&system, GREVLEX, &carrying);
        assert!(matches!(columns, Err(SigF4Error::Unsupported { .. })));
        let missing = sig_f4_monte_carlo(&system, GREVLEX, &SigF4Options::default());
        assert!(matches!(missing, Err(SigF4Error::Unsupported { .. })));
        let cascade = SigF4Options {
            parallel_cascade: true,
            ..carrying
        };
        let refused = sig_f4_monte_carlo(&system, GREVLEX, &cascade);
        assert!(matches!(refused, Err(SigF4Error::Unsupported { .. })));
    }

    /// The handover's signature prefix is an exact entry point too.
    #[cfg(feature = "research-sigf4")]
    #[test]
    fn test_the_handover_refuses_the_option() {
        use crate::grobner::sigf4::handover::{f4_handover, HandoverOptions};
        let handover = HandoverOptions {
            signature: options(SketchZeros::new(1), 1),
            ..HandoverOptions::default()
        };
        assert!(matches!(
            f4_handover(&katsura::<4, M31>(), GREVLEX, &handover),
            Err(SigF4Error::Unsupported { .. })
        ));
    }

    /// A seed from the operating system is recorded as such, and two calls draw different seeds.
    #[test]
    fn test_an_entropy_seed_is_fresh_and_recorded() {
        let (a, b) = (SketchZeros::from_entropy(), SketchZeros::from_entropy());
        assert_ne!(a.seed, b.seed);
        let system = katsura::<4, M31>();
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(a, 1)).unwrap();
        assert_eq!(
            (run.guarantee.seed, run.guarantee.seed_source),
            (a.seed, SeedSource::Entropy)
        );
    }

    /// Fault injection: a row settled falsely as zero leaves every element in the ideal and can
    /// leave the output short of a Gröbner basis, because its signature then prunes later pairs.
    /// The output check rejects such a basis and the call returns the exact one; the exact
    /// certificate refuses it.
    #[test]
    fn test_a_false_zero_loses_the_basis_and_the_checks_catch_it() {
        let system = katsura::<4, Zp32003>();
        let expected = f4(&system, GREVLEX).unwrap();
        let rows = sig_f4_reported(&system, GREVLEX, &SigF4Options::default())
            .1
            .nonzero_rows;
        let faulty = |k: usize, output_check: u32, certify: bool| SigF4Options {
            false_zero: Some(k),
            certify,
            sketch_zeros: Some(SketchZeros {
                output_check,
                ..SketchZeros::new(9)
            }),
            ..SigF4Options::default()
        };
        let mut wrong = 0;
        for k in 0..rows {
            let run = sig_f4_monte_carlo(&system, GREVLEX, &faulty(k, 0, false)).unwrap();
            for g in &run.basis {
                assert!(g.normal_form(&expected, GREVLEX).is_zero(), "row {k}");
            }
            if run.basis == expected {
                continue;
            }
            wrong += 1;
            assert!(!randomized_output_check(&system, &run.basis, GREVLEX, 3, 2).accepted);
            assert!(!certify_f4_output(&system, &run.basis, GREVLEX).checks_passed());
            let checked = sig_f4_monte_carlo(&system, GREVLEX, &faulty(k, 2, false)).unwrap();
            assert_eq!(checked.basis, expected, "row {k}");
            assert_eq!(
                checked.guarantee.output_check,
                OutputCheckOutcome::RejectedThenExact { repetitions: 2 }
            );
            assert!(checked.guarantee.is_exact());
            let certified = sig_f4_monte_carlo(&system, GREVLEX, &faulty(k, 0, true));
            assert!(matches!(
                certified,
                Err(SigF4Error::Budget(F4Error::CertificationFailed { .. }))
            ));
        }
        assert!(wrong > 0, "no false zero of {rows} changed the output");
    }

    /// An accepted output check and a passed certificate are reported, and tighten the bound.
    #[test]
    fn test_the_output_check_and_the_certificate_are_reported() {
        let system = katsura::<5, M31>();
        let checked = SketchZeros {
            output_check: 2,
            ..SketchZeros::new(4)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(checked, 1)).unwrap();
        assert_eq!(
            run.guarantee.output_check,
            OutputCheckOutcome::Accepted { repetitions: 2 }
        );
        assert!(!run.guarantee.certified);
        let certified = SigF4Options {
            certify: true,
            ..options(SketchZeros::new(4), 1)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &certified).unwrap();
        assert!(run.guarantee.certified && run.guarantee.wrong_output_bound() == 0.0);
    }
}
