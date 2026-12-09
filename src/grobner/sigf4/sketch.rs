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
//! rightmost column first, to every pivot with an entry there (the count's eager schedule), in
//! the field's lane form (`src/linalg/lane/annihilator.rs`, #1496).
//!
//! The mode is one worker only (#1496): the test runs in the serial cascade.
//!
//! A row the test rules zero is settled as a zero row without being reduced. **A false pass is
//! not a lost row only:** the engine records the row's signature as a syzygy signature, which
//! prunes later pairs, so the output can be short of a Gröbner basis while every element stays in
//! the ideal. The bound is on that event for the whole call ([`SketchZeros::run_bound`]).

use std::cmp::Ordering;

use rand::{rngs::StdRng, SeedableRng};

use super::signature::Signature;
use crate::{
    fields::KnownOrder,
    grobner::SeedSource,
    linalg::lane::{
        annihilator::{annihilator, Annihilator, RowRef},
        Lane,
    },
    poly::MonomialOrder,
    FiniteField,
};

const NONE: u32 = u32::MAX;

/// The most sketch vectors a test may read: the lane kernel's widest.
pub const MAX_SKETCHES: u32 = 8;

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
    /// The gate. A batch is sketched when its zero rows are predicted to cost at least this many
    /// times the sketch's products, at what the batches before it showed. `0` sketches every
    /// batch, the first included.
    pub min_reuse: u32,
    /// #1496: every `sample`-th ruled row is reduced anyway, so the gate and the engine's reuse
    /// rules read what a ruled row would have cost; `0` for none.
    pub sample: u32,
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
            sample: 32,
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
    /// Ruled rows reduced anyway to price the others.
    pub sampled: usize,
    /// The products those rows cost.
    pub sampled_products: u64,
    /// Times the vectors were brought up to date.
    pub refreshes: usize,
    /// The most bytes one batch's sketch held at its close.
    pub peak_bytes: usize,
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
    /// What the gate reads: the batches so far, each weighing half as much as the one after it.
    rates: Rates,
    /// The batch just closed, if it was sketched: the sketch's products.
    sketched: Option<u64>,
    /// Products a zero row cost in the last batch that showed one.
    price: u64,
    /// That price on the ruled rows not reduced in the batch just closed. The reuse rules that
    /// read a batch's products then see about the exact run's figure.
    pub(super) skipped: u64,
}

/// Sums over the batches so far, halved at each new one, so a small batch moves them little.
#[derive(Clone, Copy, Debug, Default)]
struct Rates {
    /// Products the zero rows cost, or would have.
    worth: f64,
    /// Products the sketch cost, or would have.
    cost: f64,
    targets: f64,
    entries: f64,
}

impl Rates {
    fn add(&mut self, worth: u64, cost: u64, targets: u64, entries: u64) {
        for (sum, x) in [
            (&mut self.worth, worth),
            (&mut self.cost, cost),
            (&mut self.targets, targets),
            (&mut self.entries, entries),
        ] {
            *sum = *sum / 2.0 + x as f64;
        }
    }

    /// Whether zero rows at this worth a target repay a sketch at this cost an entry `times` over.
    fn pay(&self, targets: usize, entries: usize, times: f64) -> bool {
        self.worth > 0.0
            && self.worth * targets as f64 * self.entries
                >= times * self.cost * entries as f64 * self.targets
    }
}

impl SketchRun {
    pub(super) fn new(config: SketchZeros) -> Self {
        Self {
            config,
            failures: 0,
            batch: 0,
            rates: Rates::default(),
            sketched: None,
            price: 0,
            skipped: 0,
        }
    }

    /// Whether a batch of `targets` targets and `entries` matrix entries keeps a sketch.
    pub(super) fn admits(&self, targets: usize, entries: usize) -> bool {
        let reuse = self.config.min_reuse;
        self.failures < self.config.max_failures
            && (reuse == 0 || self.rates.pay(targets, entries, f64::from(reuse)))
    }

    /// Tells the gate of the batch just eliminated: the products and the number of the zero rows
    /// it reduced, its `targets` and its matrix `entries`. An unsketched batch's sketch is priced
    /// at one product an entry and vector.
    pub(super) fn observe(
        &mut self,
        zero_products: u64,
        zero_rows: usize,
        targets: u64,
        entries: u64,
    ) {
        let (worth, cost) = match self.sketched.take() {
            Some(cost) => (self.skipped, cost),
            None => {
                if zero_rows > 0 {
                    self.price = zero_products / zero_rows as u64;
                }
                let sketches = u64::from(self.config.state.sketches);
                (zero_products, entries.saturating_mul(sketches))
            }
        };
        self.rates.add(worth, cost, targets, entries);
    }

    /// The sketch of a batch with reducer signatures `sigs`, `at[c]` the reducer leading at column
    /// `c`. `None` over a field without a lane: every row is then reduced.
    pub(super) fn begin<'a, const N: usize, F: FiniteField + 'a>(
        &mut self,
        sigs: &[Signature<N>],
        at: &[u32],
        order: MonomialOrder,
    ) -> Option<BatchSketch<'a, N, F>> {
        let seed = stream(self.config.seed, self.batch);
        self.batch += 1;
        let budget = self.config.max_failures - self.failures;
        BatchSketch::new(&self.config, sigs, at, order, seed, budget)
    }

    /// Closes a sketched batch.
    pub(super) fn end<const N: usize, F: FiniteField>(
        &mut self,
        sketch: &BatchSketch<'_, N, F>,
        stats: &mut SketchStatistics,
    ) {
        self.failures += sketch.failures;
        stats.batches += 1;
        stats.tests += sketch.tests;
        stats.rows_ruled_zero += sketch.ruled;
        stats.failures += sketch.failures;
        stats.products += sketch.products();
        stats.sampled += sketch.sampled;
        stats.sampled_products += sketch.sampled_products;
        stats.refreshes += sketch.refreshes;
        stats.peak_bytes = stats.peak_bytes.max(sketch.bytes());
        stats.capped = self.failures >= self.config.max_failures;
        self.sketched = Some(sketch.products());
        if let Some(price) = sketch.sampled_products.checked_div(sketch.sampled as u64) {
            self.price = price;
        }
        self.skipped = self
            .price
            .saturating_mul((sketch.ruled - sketch.sampled) as u64);
    }
}

/// Where the engine holds the pivots a sketch reads.
pub(super) trait PivotRows<F> {
    /// The batch's reducer `r`.
    fn reducer(&self, r: usize) -> RowRef<'_, F>;
    /// The element that is the batch's final row `k`.
    fn element(&self, k: usize) -> RowRef<'_, F>;
}

/// One batch's sketch vectors, kept current as the cascade moves through the batch.
pub(super) struct BatchSketch<'a, const N: usize, F> {
    order: MonomialOrder,
    vectors: Box<dyn Annihilator<F> + 'a>,
    /// The reducers that lead a column, by increasing signature: each one's signature, row and
    /// lead. `next` of them are admitted.
    queue: Vec<(Signature<N>, u32, u32)>,
    next: usize,
    /// By column, the element in the sketch that leads there, as a final row.
    held: Vec<u32>,
    /// Elements made since the last refresh: final row and lead.
    made: Vec<(u32, u32)>,
    sample: u32,
    budget: u64,
    pub(super) failures: u64,
    pub(super) tests: usize,
    pub(super) ruled: usize,
    /// Ruled rows reduced anyway, and their products: what a ruled row would have cost.
    pub(super) sampled: usize,
    pub(super) sampled_products: u64,
    pub(super) refreshes: usize,
}

impl<'a, const N: usize, F: FiniteField + 'a> BatchSketch<'a, N, F> {
    fn new(
        config: &SketchZeros,
        sigs: &[Signature<N>],
        at: &[u32],
        order: MonomialOrder,
        seed: u64,
        budget: u64,
    ) -> Option<Self> {
        let mut queue: Vec<(Signature<N>, u32, u32)> = at
            .iter()
            .enumerate()
            .filter(|(_, &r)| r != NONE)
            .map(|(c, &r)| (sigs[r as usize], r, c as u32))
            .collect();
        queue.sort_by(|a, b| a.0.cmp_in(&b.0, order).then(a.1.cmp(&b.1)));
        let mut rng = StdRng::seed_from_u64(seed);
        Some(Self {
            order,
            vectors: annihilator(
                lane::<F>()?,
                at.len(),
                config.state.sketches as usize,
                &mut rng,
            )?,
            queue,
            next: 0,
            held: vec![NONE; at.len()],
            made: Vec::new(),
            sample: config.sample,
            budget,
            failures: 0,
            tests: 0,
            ruled: 0,
            sampled: 0,
            sampled_products: 0,
            refreshes: 0,
        })
    }

    pub(super) fn products(&self) -> u64 {
        self.vectors.products()
    }

    pub(super) fn bytes(&self) -> usize {
        self.vectors.bytes()
            + self.queue.len() * size_of::<(Signature<N>, u32, u32)>()
            + self.held.len() * size_of::<u32>()
    }

    /// Admits every reducer below `t` and every element made since the last refresh, in one sweep.
    fn refresh(&mut self, t: &Signature<N>, rows: &dyn PivotRows<F>) {
        let from = self.next;
        for &(k, lead) in &self.made {
            self.held[lead as usize] = k;
        }
        while let Some((s, _, lead)) = self.queue.get(self.next) {
            if s.cmp_in(t, self.order) != Ordering::Less {
                break;
            }
            let old = std::mem::replace(&mut self.held[*lead as usize], NONE);
            // An element replaced before any refresh read it was never in the vectors.
            if old != NONE && !self.made.iter().any(|&(k, _)| k == old) {
                self.vectors.retire(rows.element(old as usize));
            }
            self.next += 1;
        }
        let elements: Vec<RowRef<'_, F>> = std::mem::take(&mut self.made)
            .into_iter()
            .filter(|&(k, lead)| self.held[lead as usize] == k)
            .map(|(k, _)| rows.element(k as usize))
            .collect();
        if from < self.next || !elements.is_empty() {
            self.refreshes += 1;
            let queue = &self.queue;
            let reducer = |k: usize| rows.reducer(queue[k].1 as usize);
            self.vectors
                .admit(from..self.next, queue.len(), &reducer, &elements);
        }
    }

    /// Whether the test rules the row of signature `t`, built as `entries`, zero. Past the cap it
    /// tests nothing.
    pub(super) fn rules_zero(
        &mut self,
        t: &Signature<N>,
        entries: &[(u32, F)],
        rows: &dyn PivotRows<F>,
    ) -> Verdict {
        if self.failures >= self.budget {
            return Verdict::Reduce;
        }
        self.refresh(t, rows);
        self.tests += 1;
        if !self.vectors.annihilates(entries) {
            self.failures += 1;
            return Verdict::Reduce;
        }
        self.ruled += 1;
        if self.sample > 0 && self.ruled as u32 % self.sample == self.sample / 2 {
            return Verdict::Sample;
        }
        Verdict::Zero
    }

    /// A ruled row reduced anyway, for `products`.
    pub(super) fn sampled(&mut self, products: u64) {
        self.sampled += 1;
        self.sampled_products += products;
    }

    /// A new element, final row `k` with lead column `lead`.
    pub(super) fn element(&mut self, k: usize, lead: u32) {
        self.made.push((k as u32, lead));
    }
}

/// What to do with a row the sketch has read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Verdict {
    Reduce,
    /// Ruled zero.
    Zero,
    /// Ruled zero, and reduced to price the rows that are not.
    Sample,
}

/// The lane the field offers, whatever form the batch reduces in.
fn lane<F: FiniteField>() -> Option<Lane<F>> {
    F::small_prime_lane()
        .or_else(F::prime31_lane)
        .or_else(F::prime64_lane)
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

    /// The rows a test's batch holds: reducers by row, elements by final row.
    struct Rows(Vec<Vec<(u32, M31)>>, Vec<Vec<(u32, M31)>>);

    impl PivotRows<M31> for Rows {
        fn reducer(&self, r: usize) -> RowRef<'_, M31> {
            RowRef::Field(&self.0[r])
        }
        fn element(&self, k: usize) -> RowRef<'_, M31> {
            RowRef::Field(&self.1[k])
        }
    }

    fn config() -> SketchZeros {
        SketchZeros {
            sample: 0,
            ..SketchZeros::new(1)
        }
        .resolved::<M31>()
        .unwrap()
    }

    fn sketch(
        config: &SketchZeros,
        sigs: &[Signature<1>],
        at: &[u32],
        budget: u64,
    ) -> BatchSketch<'static, 1, M31> {
        BatchSketch::new(config, sigs, at, GREVLEX, 7, budget).unwrap()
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
        // The kernel holds at most eight vectors, so more is refused, not run exactly.
        let nine = SketchZeros {
            sketches: Some(9),
            ..SketchZeros::new(1)
        };
        assert!(nine.resolved::<M31>().is_none());
    }

    /// A reducer is in the sketch only once a row's signature passes its own, so a row equal to a
    /// reducer of larger signature is not ruled zero and a later copy of it is.
    #[test]
    fn test_a_reducer_enters_the_sketch_when_a_signature_passes_it() {
        let rows = Rows(
            vec![row(&[(0, 1), (2, 5)]), row(&[(1, 1), (2, 7), (3, 1)])],
            Vec::new(),
        );
        let mut z = sketch(&config(), &[sig(4), sig(2)], &[0, 1, NONE, NONE], u64::MAX);
        assert_eq!(z.rules_zero(&sig(3), &rows.0[0], &rows), Verdict::Reduce);
        assert_eq!(z.rules_zero(&sig(3), &rows.0[1], &rows), Verdict::Zero);
        assert_eq!(z.rules_zero(&sig(5), &rows.0[0], &rows), Verdict::Zero);
        assert_eq!((z.tests, z.ruled, z.failures), (3, 2, 1));
    }

    /// An element is a pivot for the rows after it, through the pivot left of it that reads its
    /// column, until a reducer admitted at its column replaces it.
    #[test]
    fn test_an_element_is_a_pivot_until_a_reducer_takes_its_column() {
        let element = row(&[(1, 1), (3, 9)]);
        let rows = Rows(
            vec![
                row(&[(0, 1), (1, 3), (3, 2)]),
                row(&[(1, 1), (2, 4)]),
                row(&[(4, 1), (5, 1)]),
            ],
            vec![element.clone()],
        );
        let at = [0, 1, NONE, NONE, 2, NONE];
        let mut z = sketch(&config(), &[sig(1), sig(6), sig(9)], &at, u64::MAX);
        assert_eq!(z.rules_zero(&sig(2), &element, &rows), Verdict::Reduce);
        z.element(0, 1);
        // 2·(reducer 0) − 6·(the element): in the span only through the element.
        let target = row(&[(0, 2), (3, 2147483647 - 50)]);
        assert_eq!(z.rules_zero(&sig(4), &target, &rows), Verdict::Zero);
        // Past signature 6 the reducer holds column 1, so the element has left the span.
        assert_eq!(z.rules_zero(&sig(7), &element, &rows), Verdict::Reduce);
        assert_eq!(z.rules_zero(&sig(8), &rows.0[1], &rows), Verdict::Zero);
    }

    /// Past its budget of failures a sketch tests nothing and rules nothing.
    #[test]
    fn test_a_spent_budget_stops_the_tests() {
        let rows = Rows(vec![row(&[(0, 1), (1, 3)])], Vec::new());
        let mut z = sketch(&config(), &[sig(1)], &[0, NONE], 1);
        let other = row(&[(1, 1)]);
        assert_eq!(z.rules_zero(&sig(2), &other, &rows), Verdict::Reduce);
        assert_eq!(z.rules_zero(&sig(2), &rows.0[0], &rows), Verdict::Reduce);
        assert_eq!((z.tests, z.failures), (1, 1));
    }

    /// The gate predicts from running rates and the batch's own size: a tiny batch that repaid
    /// nothing does not close it, and one too small to repay its own sketch is passed over.
    #[test]
    fn test_the_gate_follows_what_the_batches_show() {
        let config = SketchZeros::new(1).resolved::<M31>().unwrap();
        let mut run = SketchRun::new(config);
        assert!(!run.admits(10, 100), "never the first batch");
        run.observe(399, 3, 10, 100);
        assert!(!run.admits(10, 100), "below 2 products an entry and vector");
        let mut run = SketchRun::new(config);
        run.observe(400, 4, 10, 100);
        assert!(run.admits(10, 100) && !run.admits(10, 101));
        assert_eq!(run.price, 100);
        // Cheap reductions beside dear ruled rows keep the gate open, as Eco needs.
        (run.sketched, run.skipped) = (Some(5_000), 1_000_000);
        run.observe(0, 0, 100, 5_000);
        assert!(run.admits(100, 5_000));
        (run.sketched, run.skipped) = (Some(100), 0);
        run.observe(0, 0, 1, 100);
        assert!(run.admits(100, 5_000), "a tiny batch closed the gate");
        assert!(!run.admits(1, 50_000), "one row cannot repay this sketch");
        let every = SketchZeros {
            min_reuse: 0,
            ..config
        };
        assert!(SketchRun::new(every).admits(0, 0));
    }

    /// Every sampled row reduces to zero, and sampling does not change the basis.
    #[test]
    fn test_the_basis_does_not_depend_on_sample() {
        let system = katsura::<7, M31>();
        let (exact, plain) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
        let exact = exact.unwrap();
        let zeros = SketchZeros {
            min_reuse: 0,
            sample: 2,
            ..SketchZeros::new(3)
        };
        let run = sig_f4_monte_carlo(&system, GREVLEX, &options(zeros, 1)).unwrap();
        let st = &run.statistics;
        assert_eq!(run.basis, exact);
        assert_eq!(st.zero_rows, plain.zero_rows);
        assert_eq!(st.sketch.rows_ruled_zero, plain.zero_rows);
        assert!(st.sketch.sampled > 0 && st.sketch.sampled_products > 0);
    }

    fn options(sketch_zeros: SketchZeros, workers: usize) -> SigF4Options {
        SigF4Options {
            sketch_zeros: Some(sketch_zeros),
            workers,
            ..SigF4Options::default()
        }
    }

    /// The Monte Carlo basis is the exact route's at a 31-bit and a 64-bit prime and three seeds,
    /// with zero rows ruled unreduced and the same batches and rows.
    #[test]
    fn test_the_basis_is_the_exact_routes_across_fields_and_seeds() {
        fn check<const N: usize, F: KnownOrder>(system: &[MultivariatePolynomial<N, F>]) {
            let (exact, plain) = sig_f4_reported(system, GREVLEX, &SigF4Options::default());
            let exact = exact.unwrap();
            assert_eq!(plain.sketch, SketchStatistics::default(), "off by default");
            for seed in [1, 2, 3] {
                // The default gate, which rows this small may never open.
                let gated = options(SketchZeros::new(seed), 1);
                let run = sig_f4_monte_carlo(system, GREVLEX, &gated).unwrap();
                assert_eq!(run.basis, exact, "gated, seed {seed}");
                let every = SketchZeros {
                    min_reuse: 0,
                    ..SketchZeros::new(seed)
                };
                let options = options(every, 1);
                let run = sig_f4_monte_carlo(system, GREVLEX, &options).unwrap();
                assert_eq!(run.basis, exact, "seed {seed}");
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
        check(&katsura::<7, M31>());
        check(&eco::<8, Goldilocks>());
    }

    /// With every batch sketched and no cap in reach, the test rules exactly the zero rows.
    #[test]
    fn test_an_ungated_sketch_rules_every_zero_row() {
        let system = katsura::<7, Goldilocks>();
        let all = SketchZeros {
            min_reuse: 0,
            sample: 0,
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

    /// Under two-byte reducer columns (#1542) the sketch reads the narrowed rows: the basis, the
    /// batches and every ruled zero row are the ones it gives with four-byte columns.
    #[test]
    fn test_narrow_columns_rule_the_same_rows() {
        fn check<const N: usize, F: KnownOrder>(system: &[MultivariatePolynomial<N, F>]) {
            let (exact, plain) = sig_f4_reported(system, GREVLEX, &SigF4Options::default());
            let all = SketchZeros {
                min_reuse: 0,
                sample: 0,
                ..SketchZeros::new(5)
            };
            let wide = sig_f4_monte_carlo(system, GREVLEX, &options(all, 1)).unwrap();
            let narrow = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    narrow_columns: true,
                    ..(options(all, 1)).tuning
                },
                ..options(all, 1)
            };
            let run = sig_f4_monte_carlo(system, GREVLEX, &narrow).unwrap();
            assert_eq!(&run.basis, exact.as_ref().unwrap());
            assert_eq!(run.statistics.batches, plain.batches);
            assert_eq!(run.statistics.sketch, wide.statistics.sketch);
            assert_eq!(run.statistics.sketch.rows_ruled_zero, plain.zero_rows);
        }
        check(&katsura::<7, Goldilocks>());
        check(&eco::<8, Goldilocks>());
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

    /// #1496: the mode is one worker only. Above one it refuses, and says so, rather than run the
    /// exact engine in its place.
    #[test]
    fn test_more_than_one_worker_is_refused() {
        let system = katsura::<4, M31>();
        for workers in [2, 16] {
            let refused =
                sig_f4_monte_carlo(&system, GREVLEX, &options(SketchZeros::new(1), workers));
            let Err(SigF4Error::Unsupported { reason }) = refused else {
                panic!("{workers} workers ran");
            };
            assert!(reason.contains("one worker"), "{reason}");
        }
        for workers in [0, 1] {
            assert!(
                sig_f4_monte_carlo(&system, GREVLEX, &options(SketchZeros::new(1), workers))
                    .is_ok()
            );
        }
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
            research: crate::grobner::sigf4::SignatureResearch {
                false_zero: Some(k),
                ..(SigF4Options::default()).research
            },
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
