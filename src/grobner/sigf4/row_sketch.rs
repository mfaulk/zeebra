//! #1184 item 2's count: a per-row zero test that does not depend on run length, and what keeping
//! its sketch current costs (`docs/research/m37-row-zero-test-count.md`).
//!
//! A sketch is a vector `w` over the batch's columns with `⟨w, q⟩ = 0` for every pivot `q` the
//! engine would offer the next row: the reducers of strictly smaller signature and, at a column
//! none of them holds, the element an earlier target left there. That set is triangular, so a row
//! reduces to zero exactly when it lies in its span, and `⟨w, row⟩ = 0` then holds for every `w`.
//! `w` is free on the columns without a pivot and determined on the rest, last column first, by
//! `w[c] = −⟨tail of the pivot at c, w⟩`; a row outside the span passes with probability `1/p`.
//!
//! The pivot set changes between rows: a reducer becomes admissible when a row's signature passes
//! its own, and each new element is a pivot for every later row. Two ways of following it are
//! counted, in the engine's coefficient products:
//!
//! - **Eager.** `w` is kept exact. A column whose pivot is new or replaced is recomputed, and its
//!   change is pushed, column by column from the right, to every pivot with an entry there. Done
//!   for real on [`SKETCHES`] vectors, so the verdicts can be checked against the engine's.
//! - **Lazy.** A changed column marks every pivot above it stale; a row's test recomputes only the
//!   stale pivots its own support reaches. Counted from the structure alone.
//!
//! Every row is reduced as the engine reduces it, so the basis is unchanged. Serial cascade only,
//! without lanes.

use std::{cmp::Ordering, collections::BinaryHeap};

use super::{claim::Kind, run_test::next, signature::Signature};
use crate::{poly::MonomialOrder, util::Json, FiniteField};

/// Sketch vectors kept: the first is the `s = 1` test, both together the `s = 2` test.
pub const SKETCHES: usize = 2;

const NONE: u32 = u32::MAX;

/// One batch of the count. Products are the engine's coefficient products; arrays over sketches
/// are per vector, arrays over tests are `s = 1` then `s = 2`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RowSketchBatch {
    pub batch: usize,
    pub columns: usize,
    /// Rows reduced, promoted reducer rows included, and the entries they were built with: what
    /// one sketch's tests multiply.
    pub rows: usize,
    pub row_entries: u64,
    pub promoted_rows: usize,
    /// Rows by outcome, and the products the engine spent on them.
    pub zero_rows: usize,
    pub singular_rows: usize,
    pub element_rows: usize,
    pub zero_products: u64,
    pub singular_products: u64,
    pub element_products: u64,
    /// Zero rows no earlier target's element reduced: what a sketch of the reducers alone rules.
    pub zero_reducer_only_rows: usize,
    pub zero_reducer_only_products: u64,
    /// Pivots the sketch followed: reducers admitted, elements added, elements a reducer later
    /// replaced, and the entries right of their leads.
    pub admitted: usize,
    pub admitted_entries: u64,
    pub element_pivots: usize,
    pub element_entries: u64,
    pub replaced: usize,
    /// Eager: updates made, columns they visited, and each vector's products recomputing changed
    /// columns and pushing the changes on.
    pub sweeps: usize,
    pub sweep_columns: u64,
    pub refresh_products: [u64; SKETCHES],
    pub propagate_products: [u64; SKETCHES],
    /// Lazy: index entries walked marking pivots stale, and one vector's products recomputing the
    /// stale pivots the tests reached.
    pub lazy_marks: u64,
    pub lazy_products: u64,
    /// Rows each test ruled zero, their products, the ruled rows that did not end zero, and the
    /// zero rows not ruled. The last two are expected zero.
    pub ruled: [usize; SKETCHES],
    pub saved_products: [u64; SKETCHES],
    pub false_zeros: [usize; SKETCHES],
    pub missed_zeros: [usize; SKETCHES],
}

impl RowSketchBatch {
    /// Adds `other`'s counts to this one's; `batch` becomes the latest and `columns` the largest.
    pub fn add(&mut self, other: &Self) {
        self.batch = other.batch;
        self.columns = self.columns.max(other.columns);
        macro_rules! sum {
            ($($f:ident)*) => { $(self.$f += other.$f;)* };
        }
        sum!(rows row_entries promoted_rows zero_rows singular_rows element_rows zero_products
            singular_products element_products zero_reducer_only_rows zero_reducer_only_products
            admitted admitted_entries element_pivots element_entries replaced sweeps sweep_columns
            lazy_marks lazy_products);
        for k in 0..SKETCHES {
            self.refresh_products[k] += other.refresh_products[k];
            self.propagate_products[k] += other.propagate_products[k];
            self.ruled[k] += other.ruled[k];
            self.saved_products[k] += other.saved_products[k];
            self.false_zeros[k] += other.false_zeros[k];
            self.missed_zeros[k] += other.missed_zeros[k];
        }
    }

    /// What the eager schedule costs at `s` vectors: the updates and the tests.
    pub fn eager_cost(&self, s: usize) -> u64 {
        (0..s)
            .map(|k| self.refresh_products[k] + self.propagate_products[k] + self.row_entries)
            .sum()
    }

    /// What the lazy schedule costs at `s` vectors.
    pub fn lazy_cost(&self, s: usize) -> u64 {
        s as u64 * (self.lazy_products + self.row_entries)
    }

    pub fn json(&self) -> Json {
        let n = Json::size;
        let u = |v: u64| Json::int(v);
        let sizes = |v: &[usize]| Json::Array(v.iter().map(|&x| n(x)).collect());
        let ints = |v: &[u64]| Json::Array(v.iter().map(|&x| u(x)).collect());
        Json::object([
            ("batch", n(self.batch)),
            ("columns", n(self.columns)),
            ("rows", n(self.rows)),
            ("row_entries", u(self.row_entries)),
            ("promoted_rows", n(self.promoted_rows)),
            ("zero_rows", n(self.zero_rows)),
            ("singular_rows", n(self.singular_rows)),
            ("element_rows", n(self.element_rows)),
            ("zero_products", u(self.zero_products)),
            ("singular_products", u(self.singular_products)),
            ("element_products", u(self.element_products)),
            ("zero_reducer_only_rows", n(self.zero_reducer_only_rows)),
            (
                "zero_reducer_only_products",
                u(self.zero_reducer_only_products),
            ),
            ("admitted", n(self.admitted)),
            ("admitted_entries", u(self.admitted_entries)),
            ("element_pivots", n(self.element_pivots)),
            ("element_entries", u(self.element_entries)),
            ("replaced", n(self.replaced)),
            ("sweeps", n(self.sweeps)),
            ("sweep_columns", u(self.sweep_columns)),
            ("refresh_products", ints(&self.refresh_products)),
            ("propagate_products", ints(&self.propagate_products)),
            ("lazy_marks", u(self.lazy_marks)),
            ("lazy_products", u(self.lazy_products)),
            ("ruled", sizes(&self.ruled)),
            ("saved_products", ints(&self.saved_products)),
            ("false_zeros", sizes(&self.false_zeros)),
            ("missed_zeros", sizes(&self.missed_zeros)),
        ])
    }
}

/// One batch's sketches, fed by the serial cascade.
pub(super) struct RowSketch<'a, const N: usize, F> {
    order: MonomialOrder,
    reducers: &'a [Vec<(u32, F)>],
    /// The reducers that hold a column, by increasing signature, and how many are admitted.
    queue: Vec<(Signature<N>, u32)>,
    admitted: usize,
    /// Elements of this batch, as pivot rows: row id `reducers.len() + k`.
    elements: Vec<Vec<(u32, F)>>,
    /// The pivot row at each column, and each row's lead column and whether it is still a pivot.
    pivot: Vec<u32>,
    lead: Vec<u32>,
    live: Vec<bool>,
    /// Per column, the pivot rows with an entry there right of their lead: `(row, position)`.
    users: Vec<Vec<(u32, u32)>>,
    w: [Vec<F>; SKETCHES],
    pending: [Vec<F>; SKETCHES],
    changed: Vec<bool>,
    queued: Vec<bool>,
    heap: BinaryHeap<u32>,
    stale: Vec<bool>,
    stack: Vec<u32>,
    verdict: [bool; SKETCHES],
    pub(super) record: RowSketchBatch,
}

impl<'a, const N: usize, F: FiniteField> RowSketch<'a, N, F> {
    /// `reducers` are monic, lead first; `at[c]` is the reducer whose lead is column `c`.
    pub(super) fn new(
        batch: usize,
        reducers: &'a [Vec<(u32, F)>],
        sigs: &[Signature<N>],
        at: &[u32],
        order: MonomialOrder,
    ) -> Self {
        let ncols = at.len();
        let mut queue: Vec<(Signature<N>, u32)> = at
            .iter()
            .filter(|&&r| r != NONE)
            .map(|&r| (sigs[r as usize], r))
            .collect();
        queue.sort_by(|a, b| a.0.cmp_in(&b.0, order).then(a.1.cmp(&b.1)));
        let mut rng = (batch as u64 + 1).wrapping_mul(0x9fb2_1c65_1e98_df25);
        let w = std::array::from_fn(|_| (0..ncols).map(|_| F::new(next(&mut rng))).collect());
        let mut lead = vec![NONE; reducers.len()];
        for (c, &r) in at.iter().enumerate() {
            if r != NONE {
                debug_assert_eq!(reducers[r as usize][0].0 as usize, c);
                lead[r as usize] = c as u32;
            }
        }
        Self {
            order,
            reducers,
            queue,
            admitted: 0,
            elements: Vec::new(),
            pivot: vec![NONE; ncols],
            lead,
            live: vec![false; reducers.len()],
            users: vec![Vec::new(); ncols],
            w,
            pending: std::array::from_fn(|_| vec![F::zero(); ncols]),
            changed: vec![false; ncols],
            queued: vec![false; ncols],
            heap: BinaryHeap::new(),
            stale: vec![false; ncols],
            stack: Vec::new(),
            verdict: [false; SKETCHES],
            record: RowSketchBatch {
                batch,
                columns: ncols,
                ..RowSketchBatch::default()
            },
        }
    }

    /// Makes row `id`, whose entries are `row`, the pivot at its lead column.
    fn install(&mut self, id: u32, row: &[(u32, F)]) {
        let c = row[0].0 as usize;
        let old = self.pivot[c];
        if old != NONE {
            self.live[old as usize] = false;
            self.record.replaced += 1;
        }
        self.pivot[c] = id;
        self.live[id as usize] = true;
        for (position, &(cc, _)) in row.iter().enumerate().skip(1) {
            self.users[cc as usize].push((id, position as u32));
        }
        self.changed[c] = true;
        if !self.queued[c] {
            self.queued[c] = true;
            self.heap.push(c as u32);
        }
        // Lazy: every pivot that reaches column `c` is stale. A stale pivot's dependents are
        // stale already, so the walk stops at one.
        if !self.stale[c] {
            self.stale[c] = true;
            self.stack.push(c as u32);
            while let Some(j) = self.stack.pop() {
                for &(user, _) in &self.users[j as usize] {
                    self.record.lazy_marks += 1;
                    let at = self.lead[user as usize] as usize;
                    if self.live[user as usize] && !self.stale[at] {
                        self.stale[at] = true;
                        self.stack.push(at as u32);
                    }
                }
            }
        }
    }

    /// Eager: recomputes the changed columns and pushes each change to the pivots that read it,
    /// rightmost column first, since a pivot's tail lies right of its lead.
    fn sweep(&mut self) {
        let Self {
            reducers,
            elements,
            pivot,
            lead,
            live,
            users,
            w,
            pending,
            changed,
            queued,
            heap,
            record,
            ..
        } = self;
        let row = |id: u32| -> &[(u32, F)] {
            match (id as usize).checked_sub(reducers.len()) {
                Some(k) => &elements[k],
                None => &reducers[id as usize],
            }
        };
        record.sweeps += 1;
        while let Some(j) = heap.pop() {
            let j = j as usize;
            queued[j] = false;
            record.sweep_columns += 1;
            let mut delta = [F::zero(); SKETCHES];
            if std::mem::take(&mut changed[j]) {
                let tail = &row(pivot[j])[1..];
                for k in 0..SKETCHES {
                    let mut fresh = F::zero();
                    for &(cc, v) in tail {
                        fresh -= v * w[k][cc as usize];
                    }
                    delta[k] = fresh - w[k][j];
                    pending[k][j] = F::zero();
                    record.refresh_products[k] += tail.len() as u64;
                }
            } else {
                for k in 0..SKETCHES {
                    delta[k] = std::mem::replace(&mut pending[k][j], F::zero());
                }
            }
            if delta.iter().all(F::is_zero) {
                continue;
            }
            for k in 0..SKETCHES {
                w[k][j] += delta[k];
            }
            for &(user, position) in &users[j] {
                let at = lead[user as usize] as usize;
                // A changed column is recomputed whole when the sweep reaches it.
                if !live[user as usize] || changed[at] {
                    continue;
                }
                let a = row(user)[position as usize].1;
                for k in 0..SKETCHES {
                    if !delta[k].is_zero() {
                        pending[k][at] -= a * delta[k];
                        record.propagate_products[k] += 1;
                    }
                }
                if !queued[at] {
                    queued[at] = true;
                    heap.push(at as u32);
                }
            }
        }
    }

    /// Before a row of signature `t` built as `entries` is reduced: admits the reducers below
    /// `t`, brings the sketches up to date and tests the row.
    pub(super) fn before(&mut self, t: &Signature<N>, entries: &[(u32, F)]) {
        let reducers = self.reducers;
        while let Some(&(s, r)) = self.queue.get(self.admitted) {
            if s.cmp_in(t, self.order) != Ordering::Less {
                break;
            }
            self.admitted += 1;
            let row = &reducers[r as usize];
            self.record.admitted += 1;
            self.record.admitted_entries += row.len() as u64 - 1;
            self.install(r, row);
        }
        if !self.heap.is_empty() {
            self.sweep();
        }
        self.record.rows += 1;
        self.record.row_entries += entries.len() as u64;
        for k in 0..SKETCHES {
            let mut dot = F::zero();
            for &(c, v) in entries {
                dot += v * self.w[k][c as usize];
            }
            self.verdict[k] = dot.is_zero();
        }
        self.stack.extend(entries.iter().map(|e| e.0));
        while let Some(j) = self.stack.pop() {
            let j = j as usize;
            if self.pivot[j] == NONE || !std::mem::take(&mut self.stale[j]) {
                continue;
            }
            let id = self.pivot[j] as usize;
            let row: &[(u32, F)] = match id.checked_sub(reducers.len()) {
                Some(k) => &self.elements[k],
                None => &reducers[id],
            };
            self.record.lazy_products += row.len() as u64 - 1;
            self.stack.extend(row[1..].iter().map(|e| e.0));
        }
    }

    /// After the row is reduced: how it ended, the products the engine spent on it, whether an
    /// earlier target's element reduced it, and whether it was a promoted reducer row.
    pub(super) fn after(&mut self, kind: Kind, products: u64, cascaded: bool, promoted: bool) {
        let r = &mut self.record;
        r.promoted_rows += usize::from(promoted);
        match kind {
            Kind::Zero => {
                r.zero_rows += 1;
                r.zero_products += products;
                if !cascaded {
                    r.zero_reducer_only_rows += 1;
                    r.zero_reducer_only_products += products;
                }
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
        let passes = [self.verdict[0], self.verdict.iter().all(|&v| v)];
        for (test, pass) in passes.into_iter().enumerate() {
            if pass {
                r.ruled[test] += 1;
                r.saved_products[test] += products;
                r.false_zeros[test] += usize::from(kind != Kind::Zero);
            } else {
                r.missed_zeros[test] += usize::from(kind == Kind::Zero);
            }
        }
    }

    /// A new element's monic row: a pivot at its lead for every later row no reducer serves there.
    pub(super) fn element(&mut self, row: &[(u32, F)]) {
        debug_assert_eq!(self.pivot[row[0].0 as usize], NONE);
        let id = (self.reducers.len() + self.elements.len()) as u32;
        self.lead.push(row[0].0);
        self.live.push(false);
        self.record.element_pivots += 1;
        self.record.element_entries += row.len() as u64 - 1;
        self.install(id, row);
        self.elements.push(row.to_vec());
    }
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
        Monomial, MultivariatePolynomial,
    };

    type Goldilocks = PrimeFieldElement64<18446744069414584321>;
    type F = Zp2147483647;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn sig(d: u32) -> Signature<1> {
        Signature::new(Monomial::new(&[d]), 0)
    }

    fn row(entries: &[(u32, u64)]) -> Vec<(u32, F)> {
        entries.iter().map(|&(c, v)| (c, F::new(v))).collect()
    }

    fn annihilates<K: FiniteField>(sketch: &RowSketch<'_, 1, K>, pivot: &[(u32, K)]) -> bool {
        (0..SKETCHES).all(|k| {
            let mut dot = K::zero();
            for &(c, v) in pivot {
                dot += v * sketch.w[k][c as usize];
            }
            dot.is_zero()
        })
    }

    /// A reducer is in the sketch only once a row's signature passes its own, so a row equal to a
    /// reducer of larger signature is not ruled zero and a later copy of it is.
    #[test]
    fn test_a_reducer_enters_the_sketch_when_a_signature_passes_it() {
        let reducers = [row(&[(0, 1), (2, 5)]), row(&[(1, 1), (2, 7), (3, 1)])];
        let sigs = [sig(4), sig(2)];
        let at = [0, 1, NONE, NONE];
        let mut sketch = RowSketch::<1, F>::new(0, &reducers, &sigs, &at, GREVLEX);
        sketch.before(&sig(3), &reducers[0]);
        assert_eq!(sketch.record.admitted, 1);
        assert!(annihilates(&sketch, &reducers[1]));
        assert_eq!(sketch.verdict, [false; SKETCHES]);
        sketch.after(Kind::Element, 0, false, false);
        sketch.before(&sig(5), &reducers[0]);
        assert_eq!(sketch.record.admitted, 2);
        assert_eq!(sketch.verdict, [true; SKETCHES]);
        sketch.after(Kind::Zero, 3, false, false);
        let r = &sketch.record;
        assert_eq!((r.ruled, r.saved_products), ([1; SKETCHES], [3; SKETCHES]));
        assert_eq!((r.false_zeros, r.missed_zeros), ([0; 2], [0; 2]));
        assert_eq!(r.row_entries, 4);
    }

    /// An element is a pivot for the rows after it, the eager update reaches the pivot left of it
    /// that reads its column, and a reducer admitted at its column replaces it.
    #[test]
    fn test_an_element_is_a_pivot_until_a_reducer_takes_its_column() {
        let reducers = [row(&[(0, 1), (1, 3), (3, 2)]), row(&[(1, 1), (2, 4)])];
        let sigs = [sig(1), sig(6)];
        let at = [0, 1, NONE, NONE];
        let mut sketch = RowSketch::<1, F>::new(0, &reducers, &sigs, &at, GREVLEX);
        let element = row(&[(1, 1), (3, 9)]);
        sketch.before(&sig(2), &element);
        assert_eq!(sketch.verdict, [false; SKETCHES]);
        sketch.after(Kind::Element, 0, false, false);
        sketch.element(&element);
        // 2·(reducer 0) − 6·(the element): in the span only through the element.
        let target = row(&[(0, 2), (3, 2147483647 - 50)]);
        sketch.before(&sig(3), &target);
        assert!(annihilates(&sketch, &reducers[0]) && annihilates(&sketch, &element));
        assert_eq!(sketch.verdict, [true; SKETCHES]);
        assert_eq!(sketch.record.propagate_products, [1; SKETCHES]);
        sketch.after(Kind::Zero, 3, true, false);
        assert_eq!(sketch.record.zero_reducer_only_rows, 0);
        // Past signature 6 the reducer holds column 1, so the element is no longer in the span.
        sketch.before(&sig(7), &element);
        assert_eq!((sketch.record.replaced, sketch.record.admitted), (1, 2));
        assert!(annihilates(&sketch, &reducers[0]) && annihilates(&sketch, &reducers[1]));
        assert_eq!(sketch.verdict, [false; SKETCHES]);
    }

    /// The lazy schedule recomputes a stale pivot once, when a row's support first reaches it.
    #[test]
    fn test_lazy_recomputes_a_stale_pivot_once() {
        let reducers = [row(&[(0, 1), (1, 3)]), row(&[(1, 1), (2, 4), (3, 1)])];
        let sigs = [sig(1), sig(1)];
        let at = [0, 1, NONE, NONE];
        let mut sketch = RowSketch::<1, F>::new(0, &reducers, &sigs, &at, GREVLEX);
        sketch.before(&sig(2), &row(&[(3, 1)]));
        assert_eq!(sketch.record.lazy_products, 0);
        sketch.before(&sig(2), &row(&[(0, 1)]));
        assert_eq!(sketch.record.lazy_products, 3);
        sketch.before(&sig(2), &row(&[(0, 1), (1, 1)]));
        assert_eq!(sketch.record.lazy_products, 3);
        assert_eq!(sketch.record.refresh_products, [3; SKETCHES]);
    }

    fn count<const N: usize, K: FiniteField>(
        system: &[MultivariatePolynomial<N, K>],
    ) -> (Vec<MultivariatePolynomial<N, K>>, SigF4Statistics) {
        let options = SigF4Options {
            research: crate::grobner::sigf4::SignatureResearch {
                row_sketch: true,
                ..(SigF4Options::default()).research
            },
            ..SigF4Options::default()
        };
        let (basis, stats) = sig_f4_reported(system, GREVLEX, &options);
        (basis.expect("the counted run completes"), stats)
    }

    fn total(stats: &SigF4Statistics) -> RowSketchBatch {
        let mut total = RowSketchBatch::default();
        for batch in &stats.row_sketch {
            total.add(batch);
        }
        total
    }

    /// The count leaves the basis and the engine's own counts unchanged, its split of the products
    /// is the engine's, and the sketch rules exactly the rows the engine reduces to zero.
    #[test]
    fn test_count_leaves_the_run_unchanged_and_rules_exactly_the_zero_rows() {
        fn check<const N: usize>(system: &[MultivariatePolynomial<N, Goldilocks>]) {
            let (plain, plain_stats) = sig_f4_reported(system, GREVLEX, &SigF4Options::default());
            let (basis, stats) = count(system);
            assert_eq!(plain.unwrap(), basis);
            assert_eq!(plain_stats.coefficient_products, stats.coefficient_products);
            assert!(plain_stats.row_sketch.is_empty(), "off by default");
            let t = total(&stats);
            assert_eq!(stats.row_sketch.len(), stats.batches);
            assert_eq!(t.zero_rows, stats.zero_rows);
            assert_eq!(t.zero_products, stats.products_on_zero_rows);
            assert_eq!(t.singular_products, stats.products_on_singular_rows);
            assert_eq!(
                t.zero_products + t.singular_products + t.element_products,
                stats.coefficient_products
            );
            assert_eq!(t.promoted_rows, stats.promoted_reducers);
            assert!(t.zero_rows > 0, "there are zero rows to rule");
            // At Goldilocks a false pass has probability about 2^-64 a row.
            assert_eq!(t.ruled, [t.zero_rows; SKETCHES]);
            assert_eq!(t.saved_products, [t.zero_products; SKETCHES]);
            assert_eq!((t.false_zeros, t.missed_zeros), ([0; 2], [0; 2]));
            assert!(t.zero_reducer_only_products <= t.zero_products);
            assert_eq!(t.element_pivots, t.element_rows);
            assert!(t.eager_cost(2) > t.eager_cost(1) && t.lazy_cost(2) == 2 * t.lazy_cost(1));
        }
        check(&katsura::<7, Goldilocks>());
        check(&eco::<8, Goldilocks>());
    }
}
