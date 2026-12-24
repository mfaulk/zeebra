//! Shifted Schreyer signatures `lm(f_i)·t ⊗ i` (Lairez Remark 25): comparing two is one monomial
//! comparison and an index tie-break, and `S | T` is monomial divisibility at equal index.

use std::cmp::Ordering;

pub use crate::grobner::divmask::fixed_mask as mask;
use crate::{grobner::divmask::rejects, poly::MonomialOrder, Monomial};

/// A module term in shifted form: `mono = t·lm(f_index)` stands for `t·e_index`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Signature<const N: usize> {
    pub mono: Monomial<N>,
    pub index: u32,
}

impl<const N: usize> Signature<N> {
    pub fn new(mono: Monomial<N>, index: u32) -> Self {
        Self { mono, index }
    }

    /// Schreyer (`<lt-pot`) order: shifted monomial first, then index.
    pub fn cmp_in(&self, other: &Self, order: MonomialOrder) -> Ordering {
        order
            .cmp(&self.mono, &other.mono)
            .then(self.index.cmp(&other.index))
    }

    #[cfg(any(test, feature = "research-sigf4"))]
    pub fn divides(&self, other: &Self) -> bool {
        self.index == other.index && divides(&self.mono, &other.mono)
    }

    #[inline]
    pub fn times(&self, t: &Monomial<N>) -> Self {
        Self::new(self.mono * t, self.index)
    }

    pub fn degree(&self) -> u64 {
        self.mono.degree()
    }
}

/// `a | b`, without allocating the quotient.
pub fn divides<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents().iter().zip(b.exponents()).all(|(x, y)| x <= y)
}

/// Where a syzygy signature came from (plan §2.2 asks for rejections by mechanism).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SyzygySource {
    /// `lm(β)·s(α)` or `lm(α)·s(β)`, the larger, from a pair of basis elements (EF Def 6.2).
    Koszul,
    /// A row that reduced to zero (EF Thm 5.3; RFC T6).
    ZeroRow,
}

/// One index's minimal syzygy signatures in insertion order, masks apart from monomials so the
/// filter scans eight bytes per entry rather than the whole entry.
#[derive(Clone, Debug, Default)]
struct Bucket<const N: usize> {
    masks: Vec<u64>,
    monos: Vec<Monomial<N>>,
    sources: Vec<SyzygySource>,
    /// #1806: the entries before this one were stored when the round under way began.
    old: usize,
    /// #1874: the entries before `old` a Koszul signature of the round has dropped, one bit a
    /// position. They keep their positions until the round ends ([`SyzygyStore::end_round`]).
    dead: Vec<u64>,
}

impl<const N: usize> Bucket<N> {
    /// Whether entry `k` was dropped in the round under way and awaits [`SyzygyStore::end_round`].
    fn is_dead(&self, k: usize) -> bool {
        self.dead
            .get(k / 64)
            .is_some_and(|&word| word & (1 << (k % 64)) != 0)
    }

    /// Marks the entry at `k`, which was stored as the round began, dropped. True if it was not
    /// already.
    fn kill(&mut self, k: usize) -> bool {
        debug_assert!(k < self.old);
        if self.dead.is_empty() {
            self.dead = vec![0; self.old.div_ceil(64)];
        }
        let (word, bit) = (&mut self.dead[k / 64], 1u64 << (k % 64));
        let fresh = *word & bit == 0;
        *word |= bit;
        fresh
    }

    /// The first entry, in insertion order, dividing `mono` (whose mask is `m`).
    fn first_dividing(&self, mono: &Monomial<N>, m: u64, work: &mut ScanWork) -> Option<usize> {
        first_hit(
            &self.masks,
            |e| !rejects(e, m),
            |k| divides(&self.monos[k], mono),
            work,
        )
    }

    /// The source of the first entry, in insertion order, dividing `mono`.
    fn first_source(
        &self,
        mono: &Monomial<N>,
        m: u64,
        work: &mut ScanWork,
    ) -> Option<SyzygySource> {
        self.first_dividing(mono, m, work).map(|k| self.sources[k])
    }
}

/// #1185's count of one kind of syzygy-store scan: the calls, the entry masks filtered, the full
/// divisibility tests the filter let through, and the calls that found a dividing entry.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ScanWork {
    pub calls: u64,
    pub masks: u64,
    pub divisibility: u64,
    pub hits: u64,
}

/// #1185's count of syzygy-store inserts: calls, the covering check each starts with, the sweep
/// for stored multiples that an uncovered insert runs, and the entries kept and dropped.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct InsertWork {
    pub calls: u64,
    pub covering: ScanWork,
    pub sweep: ScanWork,
    pub kept: u64,
    pub dropped: u64,
}

/// The first `k` in order with `filter(masks[k])` and `confirm(k)`. The filter is evaluated
/// eight masks at a time into a hit word, which the compiler vectorizes; only hits are confirmed.
fn first_hit(
    masks: &[u64],
    filter: impl Fn(u64) -> bool,
    mut confirm: impl FnMut(usize) -> bool,
    work: &mut ScanWork,
) -> Option<usize> {
    const LANES: usize = 8;
    work.calls += 1;
    let (chunks, remainder) = masks.as_chunks::<LANES>();
    let mut base = 0;
    for chunk in chunks {
        work.masks += LANES as u64;
        let mut hits = 0u32;
        for (j, &e) in chunk.iter().enumerate() {
            hits |= u32::from(filter(e)) << j;
        }
        while hits != 0 {
            let k = base + hits.trailing_zeros() as usize;
            work.divisibility += 1;
            if confirm(k) {
                work.hits += 1;
                return Some(k);
            }
            hits &= hits - 1;
        }
        base += LANES;
    }
    for (j, &e) in remainder.iter().enumerate() {
        work.masks += 1;
        if filter(e) {
            work.divisibility += 1;
            if confirm(base + j) {
                work.hits += 1;
                return Some(base + j);
            }
        }
    }
    None
}

/// Minimal generators of the known syzygy signatures, bucketed by index.
#[derive(Clone, Debug)]
pub struct SyzygyStore<const N: usize> {
    buckets: Vec<Bucket<N>>,
    len: usize,
}

impl<const N: usize> SyzygyStore<N> {
    pub fn new(indices: usize) -> Self {
        Self {
            buckets: vec![Bucket::default(); indices],
            len: 0,
        }
    }

    pub fn len(&self) -> usize {
        self.len
    }

    /// #1228: the stored signatures, index by index in insertion order, between rounds. Inserting
    /// them in this order into an empty store rebuilds one that answers every query alike.
    pub(super) fn entries(&self) -> impl Iterator<Item = (Signature<N>, SyzygySource)> + '_ {
        self.buckets.iter().enumerate().flat_map(|(index, bucket)| {
            debug_assert!(bucket.dead.is_empty(), "a round is under way");
            bucket
                .monos
                .iter()
                .zip(&bucket.sources)
                .map(move |(&mono, &source)| (Signature::new(mono, index as u32), source))
        })
    }

    #[cfg(feature = "research-sigf4")]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The source of the earliest-inserted stored signature dividing `t`, if any. Earliest, so
    /// the rejection counts by mechanism do not depend on the store's layout.
    pub fn covering(&self, t: &Signature<N>) -> Option<SyzygySource> {
        self.covering_counted(t, &mut ScanWork::default())
    }

    /// [`Self::covering`], adding its scan to `work`.
    pub fn covering_counted(&self, t: &Signature<N>, work: &mut ScanWork) -> Option<SyzygySource> {
        self.covering_masked(t, mask(&t.mono), work)
    }

    fn covering_masked(
        &self,
        t: &Signature<N>,
        m: u64,
        work: &mut ScanWork,
    ) -> Option<SyzygySource> {
        self.buckets[t.index as usize].first_source(&t.mono, m, work)
    }

    /// Insert `s` unless it is already covered; drops entries `s` divides. True if kept.
    #[cfg(any(test, feature = "research-sigf4"))]
    pub fn insert(&mut self, s: Signature<N>, source: SyzygySource) -> bool {
        self.insert_counted(s, source, &mut InsertWork::default())
    }

    /// [`Self::insert`], adding its work to `work`.
    pub fn insert_counted(
        &mut self,
        s: Signature<N>,
        source: SyzygySource,
        work: &mut InsertWork,
    ) -> bool {
        work.calls += 1;
        let m = mask(&s.mono);
        if self.covering_masked(&s, m, &mut work.covering).is_some() {
            return false;
        }
        self.admit(s, m, source, 0, work);
        true
    }

    /// #1806: opens a round. The entries stored now are the ones [`Self::covering_in_round`]
    /// and [`Self::insert_in_round`] do not read.
    pub fn begin_round(&mut self) {
        for bucket in &mut self.buckets {
            debug_assert!(bucket.dead.is_empty(), "the last round was not ended");
            bucket.old = bucket.masks.len();
        }
    }

    /// Whether an entry inserted since [`Self::begin_round`] divides `t`. For a `t` nothing
    /// covered as the round began this is the whole query: an entry stored then is only ever
    /// dropped, and what [`Self::covering`] answered then stays covered, by the entry that
    /// dropped its cover.
    pub fn covering_in_round(&self, t: &Signature<N>, work: &mut ScanWork) -> bool {
        let bucket = &self.buckets[t.index as usize];
        let m = mask(&t.mono);
        first_hit(
            &bucket.masks[bucket.old..],
            |e| !rejects(e, m),
            |k| divides(&bucket.monos[bucket.old + k], &t.mono),
            work,
        )
        .is_some()
    }

    /// #1874: [`Self::covering_counted`] with the covering entry's position, which keeps its
    /// place until the round ends.
    pub fn covering_position(
        &self,
        t: &Signature<N>,
        work: &mut ScanWork,
    ) -> Option<(u32, SyzygySource)> {
        let bucket = &self.buckets[t.index as usize];
        bucket
            .first_dividing(&t.mono, mask(&t.mono), work)
            .map(|k| (k as u32, bucket.sources[k]))
    }

    /// #1874: whether the entry at `position` of `index`'s bucket was dropped in this round.
    pub fn dropped_in_round(&self, index: u32, position: u32) -> bool {
        self.buckets[index as usize].is_dead(position as usize)
    }

    /// #1874: the source of the earliest entry dividing `t` that this round has not dropped:
    /// what [`Self::covering`] answers once the round's drops are removed.
    pub fn covering_live(&self, t: &Signature<N>, work: &mut ScanWork) -> Option<SyzygySource> {
        let bucket = &self.buckets[t.index as usize];
        let m = mask(&t.mono);
        first_hit(
            &bucket.masks,
            |e| !rejects(e, m),
            |k| !bucket.is_dead(k) && divides(&bucket.monos[k], &t.mono),
            work,
        )
        .map(|k| bucket.sources[k])
    }

    /// #1874: appends to `out` the position of every stored entry `s` divides, which its insert
    /// would drop.
    pub fn dividing_positions(&self, s: &Signature<N>, work: &mut ScanWork, out: &mut Vec<u32>) {
        let bucket = &self.buckets[s.index as usize];
        let m = mask(&s.mono);
        // As `first_hit` filters: eight masks at a time into a hit word, which vectorizes.
        const LANES: usize = 8;
        work.calls += 1;
        work.masks += bucket.masks.len() as u64;
        let mut confirm = |k: usize| {
            work.divisibility += 1;
            if divides(&s.mono, &bucket.monos[k]) {
                work.hits += 1;
                out.push(k as u32);
            }
        };
        let (chunks, remainder) = bucket.masks.as_chunks::<LANES>();
        for (c, chunk) in chunks.iter().enumerate() {
            let mut hits = 0u32;
            for (j, &e) in chunk.iter().enumerate() {
                hits |= u32::from(!rejects(m, e)) << j;
            }
            while hits != 0 {
                confirm(c * LANES + hits.trailing_zeros() as usize);
                hits &= hits - 1;
            }
        }
        let base = chunks.len() * LANES;
        for (j, &e) in remainder.iter().enumerate() {
            if !rejects(m, e) {
                confirm(base + j);
            }
        }
    }

    /// [`Self::insert_counted`] for an `s` nothing covered as the round began: the covering check
    /// reads the round's entries only. `drops` are the positions of the entries stored as the
    /// round began that `s` divides ([`Self::dividing_positions`]); a kept `s` marks them dropped
    /// rather than compacting the bucket, and the sweep for entries to drop reads the round's
    /// alone. Every count is [`Self::insert_counted`]'s but the scans' lengths.
    pub fn insert_in_round(
        &mut self,
        s: Signature<N>,
        source: SyzygySource,
        drops: &[u32],
        work: &mut InsertWork,
    ) -> bool {
        work.calls += 1;
        if self.covering_in_round(&s, &mut work.covering) {
            return false;
        }
        let bucket = &mut self.buckets[s.index as usize];
        let mut killed = 0;
        for &k in drops {
            killed += usize::from(bucket.kill(k as usize));
        }
        let from = bucket.old;
        self.len -= killed;
        work.dropped += killed as u64;
        let hits = work.sweep.hits;
        self.admit(s, mask(&s.mono), source, from, work);
        if killed > 0 && work.sweep.hits == hits {
            work.sweep.hits += 1;
        }
        true
    }

    /// #1874: closes a round. Removes the entries it marked dropped, keeping the others in
    /// order.
    pub fn end_round(&mut self) {
        for bucket in &mut self.buckets {
            if bucket.dead.is_empty() {
                continue;
            }
            let before = bucket.masks.len();
            let first = 64 * bucket.dead.iter().position(|&w| w != 0).unwrap_or(0);
            let mut kept = first;
            for k in first..before {
                if bucket.is_dead(k) {
                    continue;
                }
                if kept != k {
                    bucket.masks[kept] = bucket.masks[k];
                    bucket.monos[kept] = bucket.monos[k];
                    bucket.sources[kept] = bucket.sources[k];
                }
                kept += 1;
            }
            bucket.masks.truncate(kept);
            bucket.monos.truncate(kept);
            bucket.sources.truncate(kept);
            bucket.old -= before - kept;
            bucket.dead.clear();
        }
    }

    /// Stores an uncovered `s`, whose mask is `m`, dropping the entries it divides, none of which
    /// is before `from`.
    fn admit(
        &mut self,
        s: Signature<N>,
        m: u64,
        source: SyzygySource,
        from: usize,
        work: &mut InsertWork,
    ) {
        let bucket = &mut self.buckets[s.index as usize];
        let before = bucket.masks.len();
        let dropped = |bucket: &Bucket<N>, k: usize| {
            !rejects(m, bucket.masks[k]) && divides(&s.mono, &bucket.monos[k])
        };
        let first = first_hit(
            &bucket.masks[from..],
            |e| !rejects(m, e),
            |k| divides(&s.mono, &bucket.monos[from + k]),
            &mut work.sweep,
        );
        if let Some(first) = first.map(|k| from + k) {
            work.sweep.masks += (before - first - 1) as u64;
            let mut kept = first;
            let mut old_dropped = usize::from(first < bucket.old);
            for k in first + 1..before {
                if dropped(bucket, k) {
                    old_dropped += usize::from(k < bucket.old);
                } else {
                    bucket.masks.swap(kept, k);
                    bucket.monos.swap(kept, k);
                    bucket.sources.swap(kept, k);
                    kept += 1;
                }
            }
            bucket.masks.truncate(kept);
            bucket.monos.truncate(kept);
            bucket.sources.truncate(kept);
            bucket.old -= old_dropped;
            self.len -= before - kept;
            work.dropped += (before - kept) as u64;
        }
        work.kept += 1;
        bucket.masks.push(m);
        bucket.monos.push(s.mono);
        bucket.sources.push(source);
        self.len += 1;
    }
}
