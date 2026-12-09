//! #1296's count: how much of the signature engine's zero-row work a run test would skip, what a
//! speculative schedule would waste, and what a randomized check of the output costs.
//!
//! A *run* is a stretch of a batch's targets, in signature order, that no reducer signature
//! interrupts: every target in it admits the same reducer rows (`docs/research/signature-zero-tests.md`
//! §5.1). Inside a run a random combination of rows reduces to zero, with error at most `p^-1`,
//! exactly when every row of it does (§3). The census reduces every row as the engine does, so the
//! basis is unchanged, and beside each test it reduces the test's combinations for real against the
//! pivots in place at that moment, charging their products.
//!
//! - **Sequential** is grobx's policy (`src/matrix.rs`, `test_groups`, v0.155.1 `8005a2a`): after
//!   [`STREAK`] targets of a run reduce to zero one after another, `s` combinations of the rest of the
//!   run are tested; after a failure, later tests take blocks of [`FIRST`] rows, doubling while they
//!   pass, up to [`BLOCK`]. A group of fewer than `2s` rows takes no test. A failed combination is
//!   charged up to its first column with no pivot, where a zero test can stop.
//! - **Speculative** tests every run of at least `2s + 2` targets once, up front, as a parallel
//!   schedule must before any streak is known (`claim.rs`, phase A). All `s` combinations are charged
//!   in full, and a run whose test fails is reduced as today.
//!
//! Promoted reducer rows (#961) sit at a reducer signature, after every target of their run; they are
//! counted but never tested. Only the serial cascade is counted, without lanes.

use std::{cmp::Ordering, collections::HashMap, ops::Range};

use super::{
    claim::Kind,
    engine::{PivotRow, Workspace},
    signature::Signature,
};
use crate::{poly::MonomialOrder, util::Json, FiniteField, Monomial, MultivariatePolynomial};

/// Zero rows one after another that start a test (grobx's `STREAK`).
pub const STREAK: usize = 2;
/// The first block after a failed test, and the largest block (grobx's `FIRST`, `BLOCK`).
pub const FIRST: usize = 8;
pub const BLOCK: usize = 64;

/// grobx's `zero_combinations`: the least `s` with `(p − 1)^s ≥ 2^31`, `None` at `p ≤ 3`.
pub fn combinations(p: u64) -> Option<usize> {
    if p <= 3 {
        return None;
    }
    let (mut s, mut reach) = (1usize, u128::from(p - 1));
    while reach < 1 << 31 {
        reach *= u128::from(p - 1);
        s += 1;
    }
    Some(s)
}

/// Run lengths by power of two: 1, 2–3, 4–7, …, 64 and more.
pub const BUCKETS: usize = 7;

fn bucket(len: usize) -> usize {
    (usize::BITS - 1 - len.leading_zeros()).min(BUCKETS as u32 - 1) as usize
}

/// One batch of the census. Products are the engine's coefficient products.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RunTestBatch {
    pub batch: usize,
    pub targets: usize,
    pub runs: usize,
    pub longest_run: usize,
    /// Runs, and the products their zero rows took, by run length: 1, 2–3, 4–7, …, 64 and more.
    pub runs_by_length: [usize; BUCKETS],
    pub zero_products_by_length: [u64; BUCKETS],
    /// Targets by outcome, and their products. Promoted rows included.
    pub zero_rows: usize,
    pub singular_rows: usize,
    pub element_rows: usize,
    pub zero_products: u64,
    pub singular_products: u64,
    pub element_products: u64,
    pub promoted_rows: usize,
    /// Runs every target of which ended zero, and those runs' products: what any run test could
    /// skip at most.
    pub all_zero_runs: usize,
    pub all_zero_run_products: u64,
    /// Sequential: tests, those that passed, the rows they ruled zero and those rows' products.
    pub tests: usize,
    pub tests_passed: usize,
    pub rows_ruled: usize,
    pub products_skipped: u64,
    /// Sequential: what the tests cost, combinations built and reduced, passing or failing.
    pub test_products: u64,
    /// Ruled rows that did not end zero: a test's false pass. Expected zero.
    pub false_zeros: usize,
    /// Of `false_zeros`, rows the engine made elements of and rows it found singular. Zero under
    /// the in-run policy; under the cross-reducer policy they are #1319's divergences.
    pub ruled_elements: usize,
    pub ruled_singular: usize,
    /// Products the engine spent on those rows.
    pub ruled_nonzero_products: u64,
    /// Speculative: runs tested, passed, their rows and products, and what the tests cost.
    pub spec_tests: usize,
    pub spec_passed: usize,
    pub spec_rows_ruled: usize,
    pub spec_products_skipped: u64,
    pub spec_products_passed: u64,
    pub spec_products_wasted: u64,
    pub spec_false_zeros: usize,
}

impl RunTestBatch {
    /// Adds `other`'s counts to this one's; `batch` and `longest_run` become the latest and largest.
    pub fn add(&mut self, other: &Self) {
        self.batch = other.batch;
        self.longest_run = self.longest_run.max(other.longest_run);
        for k in 0..BUCKETS {
            self.runs_by_length[k] += other.runs_by_length[k];
            self.zero_products_by_length[k] += other.zero_products_by_length[k];
        }
        macro_rules! sum {
            ($($f:ident)*) => { $(self.$f += other.$f;)* };
        }
        sum!(targets runs zero_rows singular_rows element_rows zero_products singular_products
            element_products promoted_rows all_zero_runs all_zero_run_products tests tests_passed
            rows_ruled products_skipped test_products false_zeros ruled_elements ruled_singular
            ruled_nonzero_products spec_tests spec_passed
            spec_rows_ruled spec_products_skipped spec_products_passed spec_products_wasted
            spec_false_zeros);
    }

    pub fn json(&self) -> Json {
        let n = Json::size;
        let u = |v: u64| Json::int(v);
        Json::object([
            ("batch", n(self.batch)),
            ("targets", n(self.targets)),
            ("runs", n(self.runs)),
            ("longest_run", n(self.longest_run)),
            (
                "runs_by_length",
                Json::Array(self.runs_by_length.iter().map(|&v| n(v)).collect()),
            ),
            (
                "zero_products_by_length",
                Json::Array(self.zero_products_by_length.iter().map(|&v| u(v)).collect()),
            ),
            ("zero_rows", n(self.zero_rows)),
            ("singular_rows", n(self.singular_rows)),
            ("element_rows", n(self.element_rows)),
            ("zero_products", u(self.zero_products)),
            ("singular_products", u(self.singular_products)),
            ("element_products", u(self.element_products)),
            ("promoted_rows", n(self.promoted_rows)),
            ("all_zero_runs", n(self.all_zero_runs)),
            ("all_zero_run_products", u(self.all_zero_run_products)),
            ("tests", n(self.tests)),
            ("tests_passed", n(self.tests_passed)),
            ("rows_ruled", n(self.rows_ruled)),
            ("products_skipped", u(self.products_skipped)),
            ("test_products", u(self.test_products)),
            ("false_zeros", n(self.false_zeros)),
            ("ruled_elements", n(self.ruled_elements)),
            ("ruled_singular", n(self.ruled_singular)),
            ("ruled_nonzero_products", u(self.ruled_nonzero_products)),
            ("spec_tests", n(self.spec_tests)),
            ("spec_passed", n(self.spec_passed)),
            ("spec_rows_ruled", n(self.spec_rows_ruled)),
            ("spec_products_skipped", u(self.spec_products_skipped)),
            ("spec_products_passed", u(self.spec_products_passed)),
            ("spec_products_wasted", u(self.spec_products_wasted)),
            ("spec_false_zeros", n(self.spec_false_zeros)),
        ])
    }
}

/// grobx's `test_groups` over `rest` rows: groups from the start, the first the whole rest unless
/// an earlier test of the run `failed`, each tested by `test`. The rows ruled zero, a prefix of
/// `rest`, and whether a test of the run has now failed.
pub fn groups(
    rest: usize,
    failed: bool,
    s: usize,
    mut test: impl FnMut(Range<usize>) -> bool,
) -> (usize, bool) {
    let (mut ruled, mut failed_now) = (0, failed);
    let mut block = if failed { FIRST } else { usize::MAX };
    loop {
        let len = block.min(rest - ruled);
        if len < 2 * s {
            break;
        }
        if !test(ruled..ruled + len) {
            failed_now = true;
            break;
        }
        ruled += len;
        block = (2 * len).min(BLOCK);
    }
    (ruled, failed_now)
}

/// The runs of one batch: each target's run, and each run's range of targets. `targets` and
/// `reducers` are signatures; `targets` is in increasing order.
pub fn runs<const N: usize>(
    targets: &[Signature<N>],
    reducers: &[Signature<N>],
    order: MonomialOrder,
) -> (Vec<usize>, Vec<Range<usize>>) {
    let mut sorted: Vec<Signature<N>> = reducers.to_vec();
    sorted.sort_by(|a, b| a.cmp_in(b, order));
    let key = |t: &Signature<N>| sorted.partition_point(|r| r.cmp_in(t, order) == Ordering::Less);
    let mut run_of = Vec::with_capacity(targets.len());
    let mut ranges: Vec<Range<usize>> = Vec::new();
    let mut last = None;
    for (i, t) in targets.iter().enumerate() {
        let k = key(t);
        if last != Some(k) {
            ranges.push(i..i);
            last = Some(k);
        }
        ranges.last_mut().expect("pushed above").end = i + 1;
        run_of.push(ranges.len() - 1);
    }
    (run_of, ranges)
}

/// How a test's combinations are charged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Charge {
    /// Stop at the first combination that is not zero, charged to its first column without a pivot.
    Sequential,
    /// Every combination, in full.
    Speculative,
}

/// splitmix64, so a run's combinations depend on nothing but the batch.
pub(super) fn next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

fn coefficient<F: FiniteField>(state: &mut u64) -> F {
    loop {
        let c = F::new(next(state));
        if !c.is_zero() {
            return c;
        }
    }
}

/// One batch's census, fed by the serial cascade.
pub(super) struct RunCensus<F> {
    s: usize,
    cross: bool,
    run_of: Vec<usize>,
    ranges: Vec<Range<usize>>,
    /// Whether each run's speculative test passed, and whether every row of it ended zero.
    spec_ruled: Vec<bool>,
    all_zero: Vec<bool>,
    run_products: Vec<u64>,
    current: Option<usize>,
    streak: usize,
    failed: bool,
    ruled_until: usize,
    rng: u64,
    workspace: Workspace<F>,
    pub(super) record: RunTestBatch,
}

impl<F: FiniteField> RunCensus<F> {
    /// With `cross` (#1319) the whole batch is one run: groups ignore reducer signatures, and a
    /// test's pivots are those admissible for its first target. No speculative test is made.
    pub(super) fn new<const N: usize>(
        s: usize,
        batch: usize,
        targets: &[Signature<N>],
        reducers: &[Signature<N>],
        order: MonomialOrder,
        ncols: usize,
        cross: bool,
    ) -> Self {
        let (run_of, ranges) = runs(targets, if cross { &[] } else { reducers }, order);
        let mut record = RunTestBatch {
            batch,
            targets: targets.len(),
            runs: ranges.len(),
            longest_run: ranges.iter().map(ExactSizeIterator::len).max().unwrap_or(0),
            ..RunTestBatch::default()
        };
        for r in &ranges {
            record.runs_by_length[bucket(r.len())] += 1;
        }
        let runs = ranges.len();
        Self {
            s,
            run_of,
            ranges,
            cross,
            spec_ruled: vec![false; runs],
            all_zero: vec![true; runs],
            run_products: vec![0; runs],
            current: None,
            streak: 0,
            failed: false,
            ruled_until: 0,
            rng: (batch as u64 + 1).wrapping_mul(0x2545_f491_4f6c_dd1d),
            workspace: Workspace::new(ncols),
            record,
        }
    }

    /// Before target `i` is reduced: start its run, and test where the policies would. `rows(k)`
    /// is target `k`'s row as built; `pivot` is what the engine would offer target `i` now.
    pub(super) fn before<'p, 'r>(
        &mut self,
        i: usize,
        rows: impl Fn(usize) -> &'r [(u32, F)],
        mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
    ) where
        F: 'p + 'r,
    {
        let r = self.run_of[i];
        if self.current != Some(r) {
            self.current = Some(r);
            (self.streak, self.failed, self.ruled_until) = (0, false, i);
            let range = self.ranges[r].clone();
            if !self.cross && range.len() >= 2 * self.s + 2 {
                let (zero, cost) = self.test(range, &rows, &mut pivot, Charge::Speculative);
                self.record.spec_tests += 1;
                if zero {
                    self.record.spec_passed += 1;
                    self.record.spec_products_passed += cost;
                    self.spec_ruled[r] = true;
                } else {
                    self.record.spec_products_wasted += cost;
                }
            }
        }
        if i < self.ruled_until || self.streak < STREAK {
            return;
        }
        self.streak = 0;
        let end = self.ranges[r].end;
        let (s, failed) = (self.s, self.failed);
        let (ruled, failed) = groups(end - i, failed, s, |g| {
            let (zero, cost) = self.test(
                i + g.start..i + g.end,
                &rows,
                &mut pivot,
                Charge::Sequential,
            );
            self.record.tests += 1;
            self.record.tests_passed += usize::from(zero);
            self.record.test_products += cost;
            zero
        });
        self.failed = failed;
        self.ruled_until = i + ruled;
    }

    /// After a row is reduced: target `i`, or a promoted reducer row at `None`.
    pub(super) fn after(&mut self, i: Option<usize>, kind: Kind, products: u64) {
        let r = &mut self.record;
        match kind {
            Kind::Zero => {
                r.zero_rows += 1;
                r.zero_products += products;
            }
            Kind::Singular => {
                r.singular_rows += 1;
                r.singular_products += products;
            }
            Kind::Element => {
                r.element_rows += 1;
                r.element_products += products;
            }
        }
        let Some(i) = i else {
            r.promoted_rows += 1;
            return;
        };
        let run = self.run_of[i];
        self.all_zero[run] &= kind == Kind::Zero;
        self.run_products[run] += products;
        if kind == Kind::Zero {
            r.zero_products_by_length[bucket(self.ranges[run].len())] += products;
        }
        if self.spec_ruled[run] {
            r.spec_rows_ruled += 1;
            r.spec_products_skipped += products;
            r.spec_false_zeros += usize::from(kind != Kind::Zero);
        }
        if i < self.ruled_until {
            r.rows_ruled += 1;
            r.products_skipped += products;
            r.false_zeros += usize::from(kind != Kind::Zero);
            r.ruled_elements += usize::from(kind == Kind::Element);
            r.ruled_singular += usize::from(kind == Kind::Singular);
            if kind != Kind::Zero {
                r.ruled_nonzero_products += products;
            }
        } else if kind == Kind::Zero {
            self.streak += 1;
        } else {
            self.streak = 0;
        }
    }

    /// The batch's record, once every row is reduced.
    pub(super) fn finish(mut self) -> RunTestBatch {
        for (run, &zero) in self.all_zero.iter().enumerate() {
            if zero && !self.ranges[run].is_empty() {
                self.record.all_zero_runs += 1;
                self.record.all_zero_run_products += self.run_products[run];
            }
        }
        self.record
    }

    /// `s` random combinations of targets `group`, each reduced by `pivot`: whether all were zero,
    /// and the products spent building and reducing them under `charge`.
    fn test<'p, 'r>(
        &mut self,
        group: Range<usize>,
        rows: &impl Fn(usize) -> &'r [(u32, F)],
        pivot: &mut impl FnMut(usize) -> Option<PivotRow<'p, F>>,
        charge: Charge,
    ) -> (bool, u64)
    where
        F: 'p + 'r,
    {
        let mut cost = 0u64;
        let mut zero = true;
        for _ in 0..self.s {
            let mut sum: HashMap<u32, F> = HashMap::new();
            for k in group.clone() {
                let c: F = coefficient(&mut self.rng);
                for &(col, v) in rows(k) {
                    *sum.entry(col).or_insert_with(F::zero) += c * v;
                }
                cost += rows(k).len() as u64;
            }
            let mut combination: Vec<(u32, F)> =
                sum.into_iter().filter(|(_, v)| !v.is_zero()).collect();
            combination.sort_unstable_by_key(|e| e.0);
            let (mut spent, mut early) = (0u64, None);
            let (out, products) = self.workspace.reduce_pivots(&combination, |c| {
                let p = pivot(c);
                match &p {
                    Some(row) => spent += row.products(),
                    None => early = early.or(Some(spent)),
                }
                p
            });
            debug_assert_eq!(spent, products);
            let this = out.is_empty();
            zero &= this;
            cost += match (charge, early) {
                (Charge::Sequential, Some(early)) => early,
                _ => products,
            };
            if !this && charge == Charge::Sequential {
                break;
            }
        }
        (zero, cost)
    }
}

/// Item 3: one random combination of the S-polynomials of `basis`, reduced by `basis`, as
/// Groebner.jl's randomized `isgroebner` checks an output. Counts only.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OutputCheck {
    pub elements: usize,
    /// All pairs, those the product criterion keeps, and those the strict chain criterion then
    /// keeps (Buchberger's second criterion, as Gebauer–Möller apply it): the combination's terms.
    pub pairs: u64,
    pub pairs_after_product: u64,
    pub pairs_kept: u64,
    /// Products building the combination (two scaled multiples a pair), and reducing it.
    pub build_products: u64,
    pub reduce_products: u64,
    /// Terms of the combination, and the reducer multiples and columns its reduction reached: the
    /// S-pair matrix's size after symbolic preprocessing.
    pub combination_terms: usize,
    pub reducer_rows: usize,
    pub columns: usize,
    /// Terms left: zero for a Gröbner basis, with error at most `p^-1` otherwise.
    pub remainder_terms: usize,
}

impl OutputCheck {
    pub fn json(&self) -> Json {
        let u = |v: u64| Json::int(v);
        let n = Json::size;
        Json::object([
            ("elements", n(self.elements)),
            ("pairs", u(self.pairs)),
            ("pairs_after_product", u(self.pairs_after_product)),
            ("pairs_kept", u(self.pairs_kept)),
            ("build_products", u(self.build_products)),
            ("reduce_products", u(self.reduce_products)),
            ("combination_terms", n(self.combination_terms)),
            ("reducer_rows", n(self.reducer_rows)),
            ("columns", n(self.columns)),
            ("remainder_terms", n(self.remainder_terms)),
        ])
    }
}

/// A monomial ordered by `order`, for the reduction's heap.
struct Ordered<const N: usize>(Monomial<N>, MonomialOrder);

impl<const N: usize> PartialEq for Ordered<N> {
    fn eq(&self, other: &Self) -> bool {
        self.0 == other.0
    }
}
impl<const N: usize> Eq for Ordered<N> {}
impl<const N: usize> PartialOrd for Ordered<N> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl<const N: usize> Ord for Ordered<N> {
    fn cmp(&self, other: &Self) -> Ordering {
        self.1.cmp(&self.0, &other.0)
    }
}

/// [`OutputCheck`] of `basis` under `order`, its multipliers drawn from `seed`.
pub fn output_check<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    seed: u64,
) -> OutputCheck {
    let monic: Vec<Vec<(Monomial<N>, F)>> = basis
        .iter()
        .map(|g| {
            let mut terms: Vec<(Monomial<N>, F)> =
                g.terms().iter().map(|(m, c)| (*m, *c)).collect();
            terms.sort_by(|a, b| order.cmp(&b.0, &a.0));
            let inverse = terms[0].1.inverse();
            for (_, c) in &mut terms {
                *c *= inverse;
            }
            terms
        })
        .collect();
    let leads: Vec<Monomial<N>> = monic.iter().map(|g| g[0].0).collect();
    let mut check = OutputCheck {
        elements: basis.len(),
        ..OutputCheck::default()
    };
    let divides = |a: &Monomial<N>, b: &Monomial<N>| {
        a.exponents().iter().zip(b.exponents()).all(|(x, y)| x <= y)
    };
    let mut rng = seed;
    let mut sum: HashMap<Monomial<N>, F> = HashMap::new();
    for i in 0..monic.len() {
        for j in i + 1..monic.len() {
            check.pairs += 1;
            let (a, b) = (leads[i], leads[j]);
            if a.exponents()
                .iter()
                .zip(b.exponents())
                .all(|(x, y)| *x == 0 || *y == 0)
            {
                continue;
            }
            check.pairs_after_product += 1;
            let lcm = Monomial::lcm(&a, &b);
            // The strict chain criterion: a lead dividing the lcm whose pairs with both have a
            // strictly smaller lcm. Those pairs are checked or dropped by the same rule, by
            // induction on the lcm, so this pair's S-polynomial needs no check of its own.
            let chained = leads.iter().enumerate().any(|(k, c)| {
                k != i
                    && k != j
                    && divides(c, &lcm)
                    && Monomial::lcm(&a, c) != lcm
                    && Monomial::lcm(&b, c) != lcm
            });
            if chained {
                continue;
            }
            check.pairs_kept += 1;
            let c: F = coefficient(&mut rng);
            for (g, sign) in [(&monic[i], c), (&monic[j], -c)] {
                let mult = lcm.checked_div(&g[0].0).expect("a lead divides the lcm");
                // The leads cancel: the combination starts below each pair's lcm.
                for &(m, v) in &g[1..] {
                    *sum.entry(m * mult).or_insert_with(F::zero) += sign * v;
                }
                check.build_products += g.len() as u64;
            }
        }
    }
    sum.retain(|_, v| !v.is_zero());
    check.combination_terms = sum.len();
    let mut heap: std::collections::BinaryHeap<Ordered<N>> =
        sum.keys().map(|&m| Ordered(m, order)).collect();
    let mut seen: std::collections::HashSet<Monomial<N>> = sum.keys().copied().collect();
    while let Some(Ordered(m, _)) = heap.pop() {
        let Some(c) = sum.remove(&m).filter(|c| !c.is_zero()) else {
            continue;
        };
        let Some((g, mult)) = monic
            .iter()
            .zip(&leads)
            .find_map(|(g, lead)| m.checked_div(lead).map(|q| (g, q)))
        else {
            check.remainder_terms += 1;
            continue;
        };
        check.reducer_rows += 1;
        check.reduce_products += g.len() as u64 - 1;
        for &(t, v) in &g[1..] {
            let tm = t * mult;
            *sum.entry(tm).or_insert_with(F::zero) -= c * v;
            // Every term reached is below `m`, and everything popped so far is at or above it,
            // so a monomial seen before is still on the heap.
            if seen.insert(tm) {
                heap.push(Ordered(tm, order));
            }
        }
    }
    check.columns = seen.len();
    check
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{PrimeFieldElement64, Zp2147483647},
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics},
        },
    };

    type Goldilocks = PrimeFieldElement64<18446744069414584321>;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    #[test]
    fn test_combinations_match_grobx() {
        assert_eq!(combinations(2), None);
        assert_eq!(combinations(3), None);
        assert_eq!(combinations(32003), Some(3));
        assert_eq!(combinations(2147483647), Some(2));
        assert_eq!(combinations(18446744069414584321), Some(1));
    }

    #[test]
    fn test_buckets_are_powers_of_two() {
        let got = [1, 2, 3, 4, 7, 8, 63, 64, 1000].map(bucket);
        assert_eq!(got, [0, 1, 1, 2, 2, 3, 5, 6, 6]);
    }

    /// grobx's `test_groups`: the first test takes the whole rest; after a failure blocks of 8,
    /// doubling while they pass, capped at 64; a group under `2s` rows is not tested.
    #[test]
    fn test_groups_follow_grobx() {
        let mut seen = Vec::new();
        let mut pass = |g: Range<usize>| {
            seen.push(g);
            true
        };
        assert_eq!(groups(10, false, 2, &mut pass), (10, false));
        assert_eq!(seen, vec![(0..10)]);

        seen.clear();
        let fail = |g: Range<usize>| {
            seen.push(g);
            false
        };
        assert_eq!(groups(10, false, 2, fail), (0, true));
        assert_eq!(seen, vec![(0..10)]);

        seen.clear();
        let pass = |g: Range<usize>| {
            seen.push(g);
            true
        };
        assert_eq!(groups(200, true, 2, pass), (200, true));
        assert_eq!(seen, [0..8, 8..24, 24..56, 56..120, 120..184, 184..200]);

        seen.clear();
        let until_24 = |g: Range<usize>| {
            let pass = g.start < 24;
            seen.push(g);
            pass
        };
        assert_eq!(groups(200, true, 2, until_24), (24, true));
        assert_eq!(seen, [0..8, 8..24, 24..56]);

        seen.clear();
        let pass = |g: Range<usize>| {
            seen.push(g);
            true
        };
        assert_eq!(groups(3, false, 2, pass), (0, false));
        assert!(seen.is_empty(), "fewer than 2s rows take no test");
    }

    #[test]
    fn test_runs_split_at_each_reducer_signature() {
        let sig = |d: u32| Signature::<1>::new(Monomial::new(&[d]), 0);
        let targets = [sig(1), sig(2), sig(4), sig(5), sig(6), sig(9)];
        let reducers = [sig(8), sig(3), sig(5)];
        let (run_of, ranges) = runs(&targets, &reducers, GREVLEX);
        // The target at 5 admits the reducer at 3 only, as the one at 4 does; the one at 6 also
        // admits the reducer at 5.
        assert_eq!(ranges, [0..2, 2..4, 4..5, 5..6]);
        assert_eq!(run_of, [0, 0, 1, 1, 2, 3]);
    }

    fn census<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        s: usize,
    ) -> (Vec<MultivariatePolynomial<N, F>>, SigF4Statistics) {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                run_test: Some(s),
                ..(SigF4Options::default()).research
            },
            ..SigF4Options::default()
        };
        let (basis, stats) = sig_f4_reported(system, GREVLEX, &options);
        (basis.expect("the census run completes"), stats)
    }

    /// #1319: the cross-reducer census sees the same rows as one run a batch, rules at least the
    /// rows the in-run policy rules on Katsura, and splits what it rules falsely by kind.
    #[test]
    fn test_cross_reducer_census_counts_the_same_rows_in_one_run_a_batch() {
        let (_, stats) = census(&katsura::<8, Goldilocks>(), 1);
        let t = total(&stats);
        let mut cross = RunTestBatch::default();
        for batch in &stats.run_test_cross {
            assert!(batch.runs <= 1, "{batch:?}");
            assert_eq!(batch.spec_tests, 0);
            cross.add(batch);
        }
        assert_eq!(stats.run_test_cross.len(), stats.batches);
        assert_eq!(
            (cross.targets, cross.zero_rows, cross.zero_products),
            (t.targets, t.zero_rows, t.zero_products)
        );
        assert!(cross.products_skipped >= t.products_skipped, "{cross:?}");
        assert_eq!(
            cross.false_zeros,
            cross.ruled_elements + cross.ruled_singular
        );
        assert!(cross.products_skipped - cross.ruled_nonzero_products <= cross.zero_products);
    }

    fn total(stats: &SigF4Statistics) -> RunTestBatch {
        let mut total = RunTestBatch::default();
        for batch in &stats.run_test {
            total.add(batch);
        }
        total
    }

    /// The census reduces every row as the engine does: the basis and the engine's own counts are
    /// unchanged, and its tallies agree with them.
    #[test]
    fn test_census_leaves_the_run_unchanged_and_agrees_with_its_counts() {
        fn check<const N: usize>(system: &[MultivariatePolynomial<N, Zp2147483647>]) {
            let (plain, plain_stats) = sig_f4_reported(system, GREVLEX, &SigF4Options::default());
            let (basis, stats) = census(system, 2);
            assert_eq!(plain.unwrap(), basis);
            assert_eq!(plain_stats.coefficient_products, stats.coefficient_products);
            assert!(plain_stats.run_test.is_empty(), "off by default");
            let t = total(&stats);
            assert_eq!(stats.run_test.len(), stats.batches);
            assert_eq!(t.zero_rows, stats.zero_rows);
            assert_eq!(t.zero_products, stats.products_on_zero_rows);
            assert_eq!(t.singular_products, stats.products_on_singular_rows);
            assert_eq!(
                t.zero_products + t.singular_products + t.element_products,
                stats.coefficient_products
            );
            assert_eq!(t.promoted_rows, stats.promoted_reducers);
            assert!(t.zero_rows > 0, "the census has zero rows to rule");
            assert_eq!((t.false_zeros, t.spec_false_zeros), (0, 0));
            assert!(t.products_skipped <= t.zero_products);
            assert!(t.spec_products_skipped <= t.all_zero_run_products);
            assert!(t.all_zero_run_products <= t.zero_products);
            assert!(t.tests_passed <= t.tests);
            assert_eq!(t.runs_by_length.iter().sum::<usize>(), t.runs);
            // Promoted rows belong to no run, so their zero products are in no bucket.
            assert!(t.zero_products_by_length.iter().sum::<u64>() <= t.zero_products);
        }
        check(&katsura::<6, Zp2147483647>());
        check(&eco::<7, Zp2147483647>());
    }

    /// Tests pass and rule zero rows; at Goldilocks a false pass has probability about 2^-64 a
    /// test, so a passing test here is a true one.
    #[test]
    fn test_census_tests_pass_and_rule_zero_rows() {
        let (_, stats) = census(&katsura::<8, Goldilocks>(), 1);
        let t = total(&stats);
        assert!(t.tests_passed > 0, "{t:?}");
        assert!(t.rows_ruled > 0 && t.products_skipped > 0);
        assert_eq!(t.false_zeros, 0);
    }

    /// One run of six targets over two pivots, driven as the serial cascade drives the census.
    /// `nonzero` is the target, if any, that leaves the pivots' span.
    fn drive(nonzero: Option<usize>) -> RunTestBatch {
        type F = Goldilocks;
        let f = |v: u64| F::new(v);
        let pivots: [Vec<(u32, F)>; 2] = [vec![(0, f(1)), (2, f(3))], vec![(1, f(1)), (3, f(5))]];
        let rows: Vec<Vec<(u32, F)>> = (0..6u64)
            .map(|k| match nonzero {
                Some(z) if z as u64 == k => vec![(0, f(1)), (2, f(3)), (3, f(1))],
                _ => vec![(0, f(k + 1)), (1, f(2)), (2, f(3 * (k + 1))), (3, f(10))],
            })
            .collect();
        let sigs: Vec<Signature<1>> = (0..6)
            .map(|d| Signature::new(Monomial::new(&[d]), 0))
            .collect();
        let mut census = RunCensus::<F>::new(1, 0, &sigs, &[], GREVLEX, 4, false);
        for i in 0..6 {
            census.before(
                i,
                |k| rows[k].as_slice(),
                |c| pivots.get(c).map(|p| PivotRow::Field(p.as_slice())),
            );
            let kind = if nonzero == Some(i) {
                Kind::Element
            } else {
                Kind::Zero
            };
            census.after(Some(i), kind, 3);
        }
        census.finish()
    }

    #[test]
    fn test_a_zero_run_is_ruled_by_both_policies() {
        let r = drive(None);
        assert_eq!((r.runs, r.longest_run, r.all_zero_runs), (1, 6, 1));
        // Two zeros, then one test of the remaining four rows, which passes.
        assert_eq!((r.tests, r.tests_passed, r.rows_ruled), (1, 1, 4));
        assert_eq!(r.products_skipped, 12);
        // One combination of four rows: 16 entries built, then two pivots of one product each.
        assert_eq!(r.test_products, 16 + 2);
        assert_eq!((r.spec_tests, r.spec_passed, r.spec_rows_ruled), (1, 1, 6));
        assert_eq!(r.spec_products_skipped, 18);
        assert_eq!(
            (r.spec_products_passed, r.spec_products_wasted),
            (24 + 2, 0)
        );
        assert_eq!((r.false_zeros, r.spec_false_zeros), (0, 0));
    }

    #[test]
    fn test_a_run_with_a_nonzero_row_fails_its_tests() {
        let r = drive(Some(4));
        assert_eq!(r.all_zero_runs, 0);
        // The test of rows 2..6 fails; rows 2 and 3 are reduced as zeros, and the test of the
        // block 4..6 that follows fails too.
        assert_eq!((r.tests, r.tests_passed, r.rows_ruled), (2, 0, 0));
        assert_eq!((r.spec_tests, r.spec_passed, r.spec_rows_ruled), (1, 0, 0));
        assert!(r.spec_products_wasted > 0);
        assert_eq!((r.zero_rows, r.element_rows), (5, 1));
    }

    #[test]
    fn test_output_check_is_zero_on_a_basis_and_not_on_a_non_basis() {
        let system = katsura::<5, Goldilocks>();
        let (basis, _) = census(&system, 1);
        let check = output_check(&basis, GREVLEX, 7);
        assert_eq!(check.elements, basis.len());
        assert_eq!(check.pairs, (basis.len() * (basis.len() - 1) / 2) as u64);
        assert!(check.pairs_kept > 0 && check.reduce_products > 0);
        assert!(
            check.pairs_kept < check.pairs_after_product,
            "the chain criterion drops some"
        );
        assert!(check.pairs_after_product < check.pairs);
        assert_eq!(check.remainder_terms, 0, "{check:?}");

        // The input is not a Gröbner basis of its ideal: a random S-pair combination survives.
        let check = output_check(&system, GREVLEX, 7);
        assert!(check.remainder_terms > 0, "{check:?}");
    }
}
