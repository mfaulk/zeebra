//! Vectors kept in the annihilator of a growing set of monic pivot rows, in lane form (#1496).
//!
//! `w[c]` is canonical and a row's values are raw, so a product is a raw representative and sums
//! are deferred in the lane's own cells. Each `w` is uniform on the annihilator of the span of the
//! pivots it holds: admitting pivots recomputes `w` at their leads and pushes the changes to the
//! pivots left of them, and the columns without a pivot keep their uniform values.

use rand::rngs::StdRng;

use super::{Body, Byte, Byte16, Kind, Lane, LaneRow, Long, Pivot, Small, Wide, Word};
use crate::FiniteField;

/// A monic row, its unit lead first, as its batch holds it.
pub(crate) enum RowRef<'r, F> {
    Field(&'r [(u32, F)]),
    /// #1415: a field row as its columns and its coefficients apart.
    Shared(&'r [u32], &'r [F]),
    /// #1542: the same with two-byte columns.
    Narrow(&'r [u16], &'r [F]),
    Lane(&'r LaneRow<F>),
}

/// Calls `$body` for each entry right of the lead, column ascending.
macro_rules! for_tail {
    ($W:ty, $lane:expr, $row:expr, |$c:ident, $v:ident| $body:expr) => {
        match $row {
            RowRef::Field(row) => {
                for (c, v) in &row[1..] {
                    let ($c, $v) = (*c as usize, <$W>::value(<$W>::raw($lane, v)));
                    $body;
                }
            }
            RowRef::Shared(columns, values) => {
                for (c, v) in columns[1..].iter().zip(&values[1..]) {
                    let ($c, $v) = (*c as usize, <$W>::value(<$W>::raw($lane, v)));
                    $body;
                }
            }
            RowRef::Narrow(columns, values) => {
                for (c, v) in columns[1..].iter().zip(&values[1..]) {
                    let ($c, $v) = (*c as usize, <$W>::value(<$W>::raw($lane, v)));
                    $body;
                }
            }
            RowRef::Lane(row) if matches!(&row.body, Body::Shared31(_)) => {
                let Body::Shared31(shared) = &row.body else {
                    unreachable!()
                };
                shared.for_each(|$c, value| {
                    let $v = <$W>::value(<$W>::raw($lane, value));
                    $body;
                });
            }
            RowRef::Lane(row) => match <$W>::unwrap(&row.body) {
                Pivot::Sparse { columns, values } => {
                    for (&c, &v) in columns.iter().zip(values) {
                        let ($c, $v) = (c as usize, v);
                        $body;
                    }
                }
                Pivot::Dense { start, values } => {
                    for (k, &v) in values.iter().enumerate() {
                        if v != Default::default() {
                            let ($c, $v) = (*start as usize + k, v);
                            $body;
                        }
                    }
                }
            },
        }
    };
}

/// One batch's sketch vectors. Columns are the batch's; `reducer(k)` is the `k`-th reducer in the
/// order they will be admitted.
pub(crate) trait Annihilator<F> {
    /// Admits reducers `from..to`, with `lead(k)` each one's lead, and the `elements` with theirs.
    /// No admitted row may lead at a column that already has a pivot, unless it was retired.
    fn admit<'r>(
        &mut self,
        reducers: std::ops::Range<usize>,
        total: usize,
        reducer: &dyn Fn(usize) -> RowRef<'r, F>,
        elements: &[RowRef<'r, F>],
    );
    /// The element at this lead is no pivot any more; another row is about to be admitted there.
    fn retire(&mut self, row: RowRef<'_, F>);
    /// Whether every vector annihilates `entries`.
    fn annihilates(&mut self, entries: &[(u32, F)]) -> bool;
    /// Coefficient products spent since the start.
    fn products(&self) -> u64;
    /// Bytes held.
    fn bytes(&self) -> usize;
}

/// At least `s` vectors over `columns` columns, drawn from `rng`: 1, 2, 4 or 8, or `None` above.
pub(crate) fn annihilator<'a, F: FiniteField + 'a>(
    lane: Lane<F>,
    columns: usize,
    s: usize,
    rng: &mut StdRng,
) -> Option<Box<dyn Annihilator<F> + 'a>> {
    match lane.kind {
        Kind::Small => sized::<Small, F>(lane, columns, s, rng),
        Kind::ThirtyOne => sized::<Wide, F>(lane, columns, s, rng),
        Kind::SixtyFour => sized::<Long, F>(lane, columns, s, rng),
        Kind::Byte => sized::<Byte, F>(lane, columns, s, rng),
        Kind::Byte16 => sized::<Byte16, F>(lane, columns, s, rng),
    }
}

fn sized<'a, W: Word + 'a, F: FiniteField + 'a>(
    lane: Lane<F>,
    columns: usize,
    s: usize,
    rng: &mut StdRng,
) -> Option<Box<dyn Annihilator<F> + 'a>> {
    Some(match s {
        1 => Box::new(Vectors::<W, F, 1>::new(lane, columns, rng)),
        2 => Box::new(Vectors::<W, F, 2>::new(lane, columns, rng)),
        3..=4 => Box::new(Vectors::<W, F, 4>::new(lane, columns, rng)),
        5..=8 => Box::new(Vectors::<W, F, 8>::new(lane, columns, rng)),
        _ => return None,
    })
}

/// The reducers' entries by column, each column's in admission order: `(lead, value)`.
struct Index<V> {
    starts: Vec<usize>,
    leads: Vec<u32>,
    values: Vec<V>,
}

struct Vectors<W: Word, F, const S: usize> {
    lane: Lane<F>,
    w: Vec<[W::Residue; S]>,
    /// Changes waiting to reach a column, raw and deferred; `waiting` marks the columns.
    pending: Vec<[W::Cell; S]>,
    waiting: Vec<u64>,
    /// By column, how many admitted reducers have an entry there right of their lead: the length
    /// of the index's admitted prefix.
    admitted: Vec<u32>,
    /// Built when a change first has an admitted reducer to reach.
    index: Option<Index<W::Value>>,
    /// By column, the elements' entries there.
    elements: Vec<Vec<(u32, W::Value)>>,
    products: u64,
}

impl<W: Word, F: FiniteField, const S: usize> Vectors<W, F, S> {
    fn new(lane: Lane<F>, columns: usize, rng: &mut StdRng) -> Self {
        let w = (0..columns)
            .map(|_| std::array::from_fn(|_| W::canonical(&lane, &F::random(rng))))
            .collect();
        Self {
            lane,
            w,
            pending: vec![[W::Cell::default(); S]; columns],
            waiting: vec![0; columns.div_ceil(64)],
            admitted: vec![0; columns],
            index: None,
            elements: vec![Vec::new(); columns],
            products: 0,
        }
    }

    /// `<tail of row, w>`, raw, and the entries it read. Four accumulators a vector keep the
    /// deferred additions from waiting on each other.
    fn dot(&self, row: &RowRef<'_, F>) -> ([W::Residue; S], u64) {
        let (lane, w) = (&self.lane, self.w.as_slice());
        let bound = W::bound(lane);
        let mut acc = [[W::Cell::default(); S]; 4];
        let mut entries = 0u64;
        match row {
            RowRef::Field(_) | RowRef::Shared(..) | RowRef::Narrow(..) => {
                for_tail!(W, lane, row, |c, v| {
                    step::<W, S>(&mut acc[entries as usize & 3], v, &w[c], bound);
                    entries += 1;
                });
            }
            RowRef::Lane(row) => {
                entries = row.nonzeros;
                match W::unwrap(&row.body) {
                    Pivot::Sparse { columns, values } => {
                        let (c4, c_rest) = columns.as_chunks::<4>();
                        let (v4, v_rest) = values.as_chunks::<4>();
                        for (&c, &v) in c_rest.iter().zip(v_rest) {
                            step::<W, S>(&mut acc[0], v, &w[c as usize], bound);
                        }
                        for (c, v) in c4.iter().zip(v4) {
                            for k in 0..4 {
                                step::<W, S>(&mut acc[k], v[k], &w[c[k] as usize], bound);
                            }
                        }
                    }
                    Pivot::Dense { start, values } => {
                        let start = *start as usize;
                        let w = &w[start..start + values.len()];
                        let (w4, w_rest) = w.as_chunks::<4>();
                        let (v4, v_rest) = values.as_chunks::<4>();
                        for (x, &v) in w_rest.iter().zip(v_rest) {
                            step::<W, S>(&mut acc[0], v, x, bound);
                        }
                        for (x, v) in w4.iter().zip(v4) {
                            for k in 0..4 {
                                step::<W, S>(&mut acc[k], v[k], &x[k], bound);
                            }
                        }
                    }
                }
            }
        }
        (self.fold(acc), entries)
    }

    /// The four accumulators' sum, raw.
    fn fold(&self, acc: [[W::Cell; S]; 4]) -> [W::Residue; S] {
        let (lane, bound) = (&self.lane, W::bound(&self.lane));
        let one = W::canonical(lane, &F::ONE);
        std::array::from_fn(|k| {
            let mut total = W::Cell::default();
            for a in &acc {
                let r = W::value(W::reduce(lane, a[k]));
                W::step::<true>(&mut total, r, one, bound);
            }
            W::reduce(lane, total)
        })
    }

    /// Moves `w[c]` by `delta` (elements) and pushes the change to the pivots that read column
    /// `c`: admitted reducers, then elements. Both lead left of `c`.
    fn shift<'r>(
        &mut self,
        c: usize,
        delta: [F; S],
        total: usize,
        reducer: &dyn Fn(usize) -> RowRef<'r, F>,
    ) {
        if delta.iter().all(F::is_zero) {
            return;
        }
        for (x, d) in self.w[c].iter_mut().zip(&delta) {
            let moved = from_canonical::<W, F>(&self.lane, *x) + *d;
            *x = W::canonical(&self.lane, &moved);
        }
        let negated: [W::Residue; S] =
            std::array::from_fn(|k| W::canonical(&self.lane, &-delta[k]));
        let admitted = self.admitted[c] as usize;
        if admitted > 0 && self.index.is_none() {
            self.index = Some(build::<W, F>(&self.lane, self.w.len(), total, reducer));
        }
        let bound = W::bound(&self.lane);
        let (pending, waiting) = (&mut self.pending, &mut self.waiting);
        let mut push = |lead: u32, v: W::Value| {
            step::<W, S>(&mut pending[lead as usize], v, &negated, bound);
            waiting[lead as usize >> 6] |= 1 << (lead & 63);
        };
        if let (Some(index), 1..) = (&self.index, admitted) {
            let from = index.starts[c];
            let range = from..from + admitted;
            for (&lead, &v) in index.leads[range.clone()].iter().zip(&index.values[range]) {
                push(lead, v);
            }
        }
        for &(lead, v) in &self.elements[c] {
            push(lead, v);
        }
        self.products += ((admitted + self.elements[c].len()) * S) as u64;
    }

    /// Brings every waiting column up to date, rightmost first. `fresh` are the rows just
    /// admitted, by descending lead: their columns are recomputed whole.
    fn sweep<'r>(
        &mut self,
        fresh: &[(u32, RowRef<'_, F>)],
        total: usize,
        reducer: &dyn Fn(usize) -> RowRef<'r, F>,
    ) {
        for (lead, _) in fresh {
            self.waiting[*lead as usize >> 6] |= 1 << (lead & 63);
        }
        let mut next = fresh.iter().peekable();
        for word in (0..self.waiting.len()).rev() {
            // A push only marks columns left of the one being read.
            while self.waiting[word] != 0 {
                let bit = 63 - self.waiting[word].leading_zeros();
                self.waiting[word] &= !(1 << bit);
                let c = word * 64 + bit as usize;
                let moved = std::mem::replace(&mut self.pending[c], [W::Cell::default(); S]);
                let delta = match next.next_if(|(lead, _)| *lead as usize == c) {
                    Some((_, row)) => {
                        let (value, entries) = self.dot(row);
                        self.products += entries * S as u64;
                        std::array::from_fn(|k| {
                            let old = from_canonical::<W, F>(&self.lane, self.w[c][k]);
                            -(W::element(&self.lane, value[k]) + old)
                        })
                    }
                    None => moved.map(|x| W::element(&self.lane, W::reduce(&self.lane, x))),
                };
                self.shift(c, delta, total, reducer);
            }
        }
        debug_assert!(next.peek().is_none());
    }

    fn enter(&mut self, lead: u32, row: &RowRef<'_, F>) {
        let Self { lane, elements, .. } = self;
        for_tail!(W, lane, row, |c, v| elements[c].push((lead, v)));
    }
}

/// The element of a canonical residue: `raw(1) * x` is its raw form.
#[inline(always)]
fn from_canonical<W: Word, F: FiniteField>(lane: &Lane<F>, x: W::Residue) -> F {
    W::element(lane, W::product(lane, W::raw(lane, &F::ONE), x))
}

/// `cells += value * w`, a vector each.
#[inline(always)]
fn step<W: Word, const S: usize>(
    cells: &mut [W::Cell; S],
    value: W::Value,
    w: &[W::Residue; S],
    bound: W::Cell,
) {
    for (cell, &x) in cells.iter_mut().zip(w) {
        W::step::<true>(cell, value, x, bound);
    }
}

fn build<'r, W: Word, F: FiniteField + 'r>(
    lane: &Lane<F>,
    columns: usize,
    total: usize,
    reducer: &dyn Fn(usize) -> RowRef<'r, F>,
) -> Index<W::Value> {
    let mut starts = vec![0usize; columns + 1];
    for k in 0..total {
        for_tail!(W, lane, &reducer(k), |c, _v| starts[c + 1] += 1);
    }
    for c in 0..columns {
        starts[c + 1] += starts[c];
    }
    let mut at = starts.clone();
    let mut leads = vec![0u32; starts[columns]];
    let mut values = vec![W::Value::default(); starts[columns]];
    for k in 0..total {
        let row = reducer(k);
        let lead = row.lead();
        for_tail!(W, lane, &row, |c, v| {
            leads[at[c]] = lead;
            values[at[c]] = v;
            at[c] += 1;
        });
    }
    Index {
        starts,
        leads,
        values,
    }
}

impl<F> RowRef<'_, F> {
    pub(crate) fn lead(&self) -> u32 {
        match self {
            RowRef::Field(row) => row[0].0,
            RowRef::Shared(columns, _) => columns[0],
            RowRef::Narrow(columns, _) => u32::from(columns[0]),
            RowRef::Lane(row) => row.lead(),
        }
    }
}

impl<W: Word, F: FiniteField, const S: usize> Annihilator<F> for Vectors<W, F, S> {
    fn admit<'r>(
        &mut self,
        reducers: std::ops::Range<usize>,
        total: usize,
        reducer: &dyn Fn(usize) -> RowRef<'r, F>,
        elements: &[RowRef<'r, F>],
    ) {
        let mut fresh: Vec<(u32, RowRef<'_, F>)> = reducers
            .clone()
            .map(reducer)
            .chain(elements.iter().map(|row| match row {
                RowRef::Field(row) => RowRef::Field(row),
                RowRef::Shared(columns, values) => RowRef::Shared(columns, values),
                RowRef::Narrow(columns, values) => RowRef::Narrow(columns, values),
                RowRef::Lane(row) => RowRef::Lane(row),
            }))
            .map(|row| (row.lead(), row))
            .collect();
        fresh.sort_unstable_by_key(|(lead, _)| std::cmp::Reverse(*lead));
        self.sweep(&fresh, total, reducer);
        // Only now: during the sweep a fresh row's column was recomputed, not pushed to.
        for k in reducers {
            let Self { lane, admitted, .. } = self;
            for_tail!(W, lane, &reducer(k), |c, _v| admitted[c] += 1);
        }
        for row in elements {
            self.enter(row.lead(), row);
        }
    }

    fn retire(&mut self, row: RowRef<'_, F>) {
        // Its entries stay in the index, cancelled by their negatives.
        let lead = row.lead();
        let Self { lane, elements, .. } = self;
        for_tail!(W, lane, &row, |c, v| {
            let negative = -W::element(lane, W::residue(v));
            elements[c].push((lead, W::value(W::raw(lane, &negative))));
        });
    }

    fn annihilates(&mut self, entries: &[(u32, F)]) -> bool {
        let bound = W::bound(&self.lane);
        let mut acc = [[W::Cell::default(); S]; 4];
        for (i, (c, v)) in entries.iter().enumerate() {
            let v = W::value(W::raw(&self.lane, v));
            step::<W, S>(&mut acc[i & 3], v, &self.w[*c as usize], bound);
        }
        self.products += (entries.len() * S) as u64;
        self.fold(acc).iter().all(|r| *r == W::Residue::default())
    }

    fn products(&self) -> u64 {
        self.products
    }

    fn bytes(&self) -> usize {
        let columns = self.w.len();
        let elements: usize = self.elements.iter().map(Vec::capacity).sum();
        let index = self.index.as_ref().map_or(0, |i| {
            i.leads.len() * (size_of::<u32>() + size_of::<W::Value>())
                + i.starts.len() * size_of::<usize>()
        });
        columns * (size_of::<[W::Residue; S]>() + size_of::<[W::Cell; S]>() + size_of::<u32>())
            + columns * size_of::<Vec<(u32, W::Value)>>()
            + elements * size_of::<(u32, W::Value)>()
            + index
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::linalg::dispatch::LaneOptions;
    use crate::{
        fields::{BabyBear, PrimeFieldElement64, Zp2147483647, Zp32003},
        linalg::lane::LaneKernel,
    };
    use rand::{Rng, SeedableRng};

    const COLUMNS: usize = 90;

    /// After every admission and retirement each vector annihilates every pivot the
    /// set then holds and not the rows outside it, with the reducers in field form, split into
    /// columns (four- or two-byte) and shared coefficients, sparse lanes and dense lanes.
    fn follows<F: FiniteField>(lane: Lane<F>) {
        for seed in 0..12u64 {
            let mut rng = StdRng::seed_from_u64(seed);
            let mut value = |c: usize| (c as u32, F::new(rng.gen_range(1..30_000u64)));
            // Reducers lead at the even columns left of 60, elements at odd ones.
            let mut draw = StdRng::seed_from_u64(100 + seed);
            let mut tail = |lead: usize, keep: &dyn Fn(usize) -> bool| {
                let mut row = vec![(lead as u32, F::ONE)];
                for c in lead + 1..COLUMNS {
                    if keep(c) && draw.gen_range(0..3) == 0 {
                        row.push(value(c));
                    }
                }
                row
            };
            let mut reducers: Vec<_> = (0..30).map(|k| tail(2 * k, &|_| true)).collect();
            // The last reducer takes the first element's column.
            reducers.push(tail(1, &|_| true));
            let elements: Vec<_> = (0..4)
                .map(|k| {
                    let lead = 1 + 2 * k;
                    // No entry at a pivot column: reducers' and earlier elements'.
                    tail(lead, &|c| c >= 60 || (c % 2 == 1 && c > 2 * k + 1))
                })
                .collect();
            let kernel = LaneKernel {
                dense_percent: [25, 0, 101][seed as usize % 3],
            };
            let lanes: Vec<_> = reducers
                .iter()
                .map(|r| LaneRow::from_monic(&lane, kernel, r))
                .collect();
            let split: Vec<(Vec<u32>, Vec<F>)> =
                reducers.iter().map(|r| r.iter().copied().unzip()).collect();
            let narrow: Vec<Vec<u16>> = split
                .iter()
                .map(|(c, _)| c.iter().map(|&c| c as u16).collect())
                .collect();
            let reducer = |k: usize| match seed % 5 {
                0 => RowRef::Field(&reducers[k]),
                1 => RowRef::Shared(&split[k].0, &split[k].1),
                2 => RowRef::Narrow(&narrow[k], &split[k].1),
                _ => RowRef::Lane(&lanes[k]),
            };
            let total = reducers.len();
            let mut w = annihilator(lane, COLUMNS, 1 + seed as usize % 4, &mut rng).unwrap();
            let check = |w: &mut Box<dyn Annihilator<F> + '_>, inside: &[&[(u32, F)]]| {
                for row in inside {
                    assert!(w.annihilates(row), "seed {seed}");
                }
                assert!(!w.annihilates(&[(COLUMNS as u32 - 1, F::ONE)]));
            };
            w.admit(0..20, total, &reducer, &[]);
            let mut inside: Vec<&[(u32, F)]> = reducers[..20].iter().map(Vec::as_slice).collect();
            check(&mut w, &inside);
            // The reducers at columns 40 to 58 enter after two of the elements.
            for (k, e) in elements.iter().enumerate() {
                assert!(!w.annihilates(e));
                w.admit(0..0, total, &reducer, &[RowRef::Field(e)]);
                inside.push(e);
                check(&mut w, &inside);
                if k == 1 {
                    w.admit(20..30, total, &reducer, &[]);
                    inside.extend(reducers[20..30].iter().map(Vec::as_slice));
                    check(&mut w, &inside);
                }
            }
            w.retire(RowRef::Field(&elements[0]));
            w.admit(30..31, total, &reducer, &[]);
            inside.retain(|r| r[0].0 != 1);
            inside.push(&reducers[30]);
            check(&mut w, &inside);
            assert!(!w.annihilates(&elements[0]), "a retired element has left");
            assert!(w.products() > 0 && w.bytes() > 0);
        }
    }

    #[test]
    fn test_the_vectors_follow_the_pivots_in_every_lane() {
        follows::<Zp32003>(LaneOptions::SMALL.select::<Zp32003>().unwrap());
        follows::<Zp2147483647>(LaneOptions::PRIME31.select::<Zp2147483647>().unwrap());
        follows::<BabyBear>(LaneOptions::PRIME31.select::<BabyBear>().unwrap());
        type Goldilocks = PrimeFieldElement64<18446744069414584321>;
        follows::<Goldilocks>(LaneOptions::PRIME64.select::<Goldilocks>().unwrap());
    }

    #[test]
    fn test_more_than_eight_vectors_are_refused() {
        let lane = LaneOptions::PRIME31.select::<Zp2147483647>().unwrap();
        let mut rng = StdRng::seed_from_u64(1);
        assert!(annihilator::<Zp2147483647>(lane, 4, 9, &mut rng).is_none());
    }
}
