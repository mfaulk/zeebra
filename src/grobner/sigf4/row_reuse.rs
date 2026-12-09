//! #1608: a batch's rows, kept as two-byte batch-local handles for the batch after it.
//!
//! A row `mult · source` is fixed by its lead column and its source, and most of a batch's rows
//! are rows the batch before it built (`docs/research/adjacent-round-reuse-census.md`). A row found
//! here is served by one table read a term (`MonomialTable::local`)
//! in place of a product and a probe. Both paths append the same first-occurrence ids in the same
//! order, so the matrix is the one the engine builds without the buffer.
//!
//! What is kept is each row's handles, not its run-wide ids: a handle indexes the batch's
//! first-occurrence list, which is copied once a batch, so a term costs two bytes where the batch
//! has at most 2^16 columns and a row with a handle past that is not kept. The batch before the
//! previous one is freed when a batch ends, so one batch's handles are live during an elimination
//! (`docs/research/m39-u-flat-reuse.md`, the memory section).

use std::mem::size_of;

/// The budget [`super::SignatureTuning::row_reuse`](super::SignatureTuning::row_reuse) is read at: 64 MiB of
/// handles a batch.
#[cfg(any(test, feature = "research-sigf4"))]
pub const DEFAULT_BUDGET: usize = 64 << 20;

/// The share of [`SigF4Options::max_live_bytes`](super::SigF4Options::max_live_bytes) the buffer
/// may hold, as a divisor. Its bytes are charged against the limit (#1634); the cap is the
/// buffer's own, so that turning it on takes at most a sixteenth of the limit from the batches.
const LIVE_SHARE: usize = 16;

/// What the buffer did over a run.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RowReuseStatistics {
    /// Rows built, and those served from the previous batch.
    pub rows: u64,
    pub served_rows: u64,
    /// Terms of every row, and those read from the buffer in place of a product and a probe.
    pub terms: u64,
    pub served_terms: u64,
    /// Rows not kept: past the budget, or with a handle past 2^16.
    pub unkept_rows: u64,
    /// The most the buffer held between two batches.
    pub peak_bytes: u64,
}

#[derive(Clone, Copy)]
struct Kept {
    lead: u32,
    source: u32,
    at: u32,
    reducer: bool,
}

#[derive(Default)]
struct Batch {
    rows: Vec<Kept>,
    handles: Vec<u16>,
    /// Run-wide id per handle, as far as two bytes reach.
    ids: Vec<u32>,
    /// Open-addressed over the rows' leads: a row's index plus one, or zero.
    index: Vec<u32>,
}

impl Batch {
    fn home(&self, lead: u32) -> usize {
        // Fibonacci hashing; the index has at least two slots.
        let bits = self.index.len().trailing_zeros();
        (lead.wrapping_mul(0x9E37_79B9) >> (32 - bits)) as usize
    }

    fn find(&self, lead: u32) -> Option<&Kept> {
        if self.index.is_empty() {
            return None;
        }
        let mask = self.index.len() - 1;
        let mut at = self.home(lead);
        loop {
            let row = self.index[at].checked_sub(1)?;
            let kept = &self.rows[row as usize];
            if kept.lead == lead {
                return Some(kept);
            }
            at = (at + 1) & mask;
        }
    }

    /// Indexes the rows by lead. Two rows of one batch can share a lead, a target and the reducer
    /// of its column; the reducer keeps it.
    fn build_index(&mut self) {
        self.index.clear();
        if self.rows.is_empty() {
            return;
        }
        let slots = (self.rows.len() * 2).next_power_of_two().max(2);
        self.index.resize(slots, 0);
        let mask = slots - 1;
        for reducers in [true, false] {
            for (k, kept) in self.rows.iter().enumerate() {
                if kept.reducer != reducers {
                    continue;
                }
                let mut at = self.home(kept.lead);
                loop {
                    match self.index[at].checked_sub(1) {
                        None => {
                            self.index[at] = k as u32 + 1;
                            break;
                        }
                        Some(row) if self.rows[row as usize].lead == kept.lead => break,
                        Some(_) => at = (at + 1) & mask,
                    }
                }
            }
        }
    }

    fn bytes(&self) -> usize {
        self.rows.capacity() * size_of::<Kept>()
            + self.handles.capacity() * size_of::<u16>()
            + (self.ids.capacity() + self.index.capacity()) * size_of::<u32>()
    }
}

pub(super) struct RowReuse {
    previous: Batch,
    current: Batch,
    /// Handles a batch may keep.
    budget: usize,
    pub(super) stats: RowReuseStatistics,
}

impl RowReuse {
    /// `None` without a budget, so the shipping path runs untouched. `budget` is in bytes of
    /// handles a batch; under a live-byte limit it is at most a sixteenth of the limit.
    pub(super) fn new(budget: Option<usize>, live_limit: Option<usize>) -> Option<Self> {
        let bytes = budget?.min(live_limit.map_or(usize::MAX, |limit| limit / LIVE_SHARE));
        Some(Self {
            previous: Batch::default(),
            current: Batch::default(),
            budget: (bytes / size_of::<u16>()).min(u32::MAX as usize),
            stats: RowReuseStatistics::default(),
        })
    }

    /// The previous batch's handles for the row with this lead, source and length, after its
    /// lead's, and that batch's run-wide id per handle.
    #[inline]
    pub(super) fn find(&self, lead: u32, source: u32, len: usize) -> Option<(&[u16], &[u32])> {
        let kept = self.previous.find(lead).filter(|k| k.source == source)?;
        let at = kept.at as usize;
        let handles = self.previous.handles.get(at + 1..at + len)?;
        Some((handles, &self.previous.ids))
    }

    /// Counts a built row, `served` of whose terms came from the buffer, and keeps its handles
    /// for the next batch. `columns` is the batch's first-occurrence count so far, which bounds
    /// every handle of `row`.
    #[inline]
    pub(super) fn keep(
        &mut self,
        (lead, source, reducer): (u32, u32, bool),
        row: &[u32],
        served: usize,
        columns: usize,
    ) {
        let stats = &mut self.stats;
        stats.rows += 1;
        stats.terms += row.len() as u64;
        stats.served_rows += u64::from(served > 0);
        stats.served_terms += served as u64;
        let handles = &mut self.current.handles;
        let at = handles.len();
        let narrow = columns <= 1 << 16 || row.iter().all(|&h| h <= u32::from(u16::MAX));
        if !narrow || at + row.len() > self.budget {
            stats.unkept_rows += 1;
            return;
        }
        handles.extend(row.iter().map(|&h| h as u16));
        self.current.rows.push(Kept {
            lead,
            source,
            at: at as u32,
            reducer,
        });
    }

    /// The bytes held through an elimination: the handles of the batch being reduced, which
    /// [`Self::finish`] has made the buffer. They are charged with the batch's fixed bytes.
    pub(super) fn held_bytes(&self) -> usize {
        self.previous.bytes()
    }

    /// Ends a batch whose first-occurrence list is `work`: its rows become the buffer and the
    /// older buffer is freed.
    pub(super) fn finish(&mut self, work: &[u32]) {
        let batch = &mut self.current;
        if !batch.rows.is_empty() {
            batch
                .ids
                .extend_from_slice(&work[..work.len().min(1 << 16)]);
            batch.handles.shrink_to_fit();
            batch.build_index();
        }
        self.previous = std::mem::take(batch);
        self.stats.peak_bytes = self.stats.peak_bytes.max(self.previous.bytes() as u64);
    }
}

#[cfg(test)]
mod tests {
    use super::{RowReuse, DEFAULT_BUDGET};
    use crate::{
        fields::{Mersenne31, Zp18446744073709551557, Zp32003},
        grobner::{
            benchmark_systems::{cyclic, katsura, noon},
            f4::f4,
            sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        poly::MonomialOrder,
        FiniteField, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    type Basis<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

    fn run<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        options: SigF4Options,
    ) -> (Basis<N, F>, SigF4Statistics) {
        // A wrong served row can make the closure diverge; the wall budget turns that into a
        // failure.
        let options = SigF4Options {
            max_wall_time: Some(std::time::Duration::from_secs(60)),
            ..options
        };
        let (result, stats) = sig_f4_reported(system, GREVLEX, &options);
        (result.expect("finishes"), stats)
    }

    /// The engine's work, without its clocks: what the buffer must leave unchanged.
    fn work(s: &SigF4Statistics) -> [u64; 12] {
        [
            s.batches as u64,
            s.targets as u64,
            s.reducer_rows as u64,
            s.zero_rows as u64,
            s.singular_rows as u64,
            s.coefficient_products,
            s.products_on_zero_rows,
            s.max_matrix_rows as u64,
            s.max_matrix_columns as u64,
            s.pairs_created as u64,
            s.elements_added as u64,
            s.signature_basis_elements as u64,
        ]
    }

    /// The buffer on leaves the basis and the work counters as they are with it off, and serves
    /// rows where `serves`, under each of `variants`.
    fn unchanged<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        variants: &[SigF4Options],
        serves: bool,
    ) {
        let (expected, shipped) = run(system, SigF4Options::default());
        assert_eq!(expected, f4(system, GREVLEX).expect("shipping F4 finishes"));
        for variant in variants {
            let (off, plain) = run(system, variant.clone());
            let on = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    row_reuse: Some(DEFAULT_BUDGET),
                    ..(variant.clone()).tuning
                },
                ..variant.clone()
            };
            let (basis, stats) = run(system, on);
            assert_eq!(off, expected);
            assert_eq!(basis, expected);
            assert_eq!(work(&plain), work(&shipped));
            assert_eq!(work(&stats), work(&shipped));
            let reuse = stats.row_reuse;
            // `targets` also counts rows the elimination re-targets, which no batch builds.
            assert!(reuse.rows > stats.reducer_rows as u64);
            assert!(reuse.rows <= (stats.targets + stats.reducer_rows) as u64);
            assert!(!serves || (reuse.served_rows > 0 && reuse.served_terms > 0));
            assert!(reuse.served_terms < reuse.terms);
            assert_eq!(reuse.unkept_rows, 0);
            assert!(reuse.peak_bytes > 0);
        }
    }

    fn variants() -> [SigF4Options; 4] {
        let with = |packed_keys, id_terms| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                packed_keys,
                id_terms,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        [
            with(false, true),
            with(true, true),
            with(false, false),
            with(true, false),
        ]
    }

    /// The buffer is off by default and an off run reports no buffer work.
    #[test]
    fn test_row_reuse_is_off_by_default() {
        assert_eq!(SigF4Options::default().row_reuse, None);
        let (_, stats) = run(&katsura::<5, Zp32003>(), SigF4Options::default());
        assert_eq!(stats.row_reuse, Default::default());
    }

    /// At 2^31 - 1 the buffer changes no basis and no work counter, with packed keys off and on
    /// and with id-backed and full terms.
    #[test]
    fn test_row_reuse_is_exact_at_31_bits() {
        unchanged(&katsura::<6, Mersenne31>(), &variants(), true);
        unchanged(&cyclic::<5, Mersenne31>(), &variants(), false);
        unchanged(&noon::<5, Mersenne31>(), &variants(), false);
    }

    /// Over a 64-bit field the buffer changes no basis and no work counter, with packed keys off
    /// and on.
    #[test]
    fn test_row_reuse_is_exact_at_64_bits() {
        unchanged(&katsura::<6, Zp18446744073709551557>(), &variants(), true);
    }

    /// A budget too small for a batch keeps fewer rows and a zero budget serves none; neither
    /// changes the basis or the work.
    #[test]
    fn test_row_reuse_budget_bounds_the_buffer_and_not_the_basis() {
        let system = katsura::<6, Mersenne31>();
        let at = |budget| {
            let options = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    row_reuse: Some(budget),
                    ..(SigF4Options::default()).tuning
                },
                ..SigF4Options::default()
            };
            run(&system, options)
        };
        let (expected, full) = at(DEFAULT_BUDGET);
        let (basis, small) = at(400);
        assert_eq!(basis, expected);
        assert_eq!(work(&small), work(&full));
        assert!(small.row_reuse.unkept_rows > 0);
        assert!(small.row_reuse.served_rows < full.row_reuse.served_rows);
        assert!(small.row_reuse.peak_bytes < full.row_reuse.peak_bytes);
        let (basis, none) = at(0);
        assert_eq!(basis, expected);
        assert_eq!(work(&none), work(&full));
        assert_eq!(none.row_reuse.served_rows, 0);
        assert_eq!(none.row_reuse.unkept_rows, none.row_reuse.rows);
    }

    /// A live-byte limit bounds the buffer at a sixteenth of it.
    #[test]
    fn test_row_reuse_yields_to_the_live_byte_limit() {
        assert!(RowReuse::new(None, Some(1 << 20)).is_none());
        let bounded = RowReuse::new(Some(DEFAULT_BUDGET), Some(1 << 20)).unwrap();
        assert_eq!(bounded.budget, (1 << 20) / 16 / 2);
        let free = RowReuse::new(Some(DEFAULT_BUDGET), None).unwrap();
        assert_eq!(free.budget, DEFAULT_BUDGET / 2);
    }

    /// #1634: the buffer an elimination holds is charged against the live-byte limit with the
    /// batch's fixed bytes, the same on either cascade: a limit the run fits exactly without the
    /// buffer refuses it with the buffer, at one worker and at two.
    #[test]
    fn test_row_reuse_is_charged_against_the_live_byte_limit() {
        use crate::grobner::{f4::F4Error, sigf4::SigF4Error};
        let system = katsura::<6, Mersenne31>();
        let at = |workers, row_reuse, limit: Option<usize>| {
            let default = SigF4Options::default();
            let options = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    row_reuse,
                    ..(default).tuning
                },
                workers,
                parallel_cascade: workers > 1,
                max_live_bytes: limit.or(default.max_live_bytes),
                ..default
            };
            sig_f4_reported(&system, GREVLEX, &options)
        };
        let on = Some(DEFAULT_BUDGET);
        let (expected, off) = at(1, None, None);
        let expected = expected.expect("the default limit suffices");
        let plain = off.claim_peak_live_bytes;
        let (_, with) = at(1, on, None);
        let peak = with.claim_peak_live_bytes;
        assert!(peak > plain, "the buffer is charged");
        assert!(peak <= plain + with.row_reuse.peak_bytes as usize);
        for workers in [1, 2] {
            let (basis, s) = at(workers, on, None);
            assert_eq!(basis.unwrap(), expected, "{workers} workers");
            assert_eq!(s.claim_peak_live_bytes, peak, "{workers} workers");
            let (basis, s) = at(workers, None, Some(plain));
            assert_eq!(basis.unwrap(), expected, "{workers} workers");
            assert_eq!(s.claim_peak_live_bytes, plain, "{workers} workers");
            let (refused, _) = at(workers, on, Some(plain));
            assert!(
                matches!(
                    refused,
                    Err(SigF4Error::Budget(F4Error::TooManyLiveBytes { .. }))
                ),
                "{workers} workers"
            );
        }
    }

    /// At two workers on the parallel cascade the buffer serves rows and leaves the basis and the
    /// batches' shape as they are with it off.
    #[test]
    fn test_row_reuse_is_exact_at_several_workers() {
        let system = katsura::<6, Mersenne31>();
        let at = |workers, row_reuse| {
            let options = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    row_reuse,
                    ..(SigF4Options::default()).tuning
                },
                workers,
                parallel_cascade: workers > 1,
                ..SigF4Options::default()
            };
            run(&system, options)
        };
        let shape = |s: &SigF4Statistics| {
            let sides = (s.max_matrix_rows, s.max_matrix_columns);
            (
                s.batches,
                s.targets,
                s.reducer_rows,
                sides,
                s.elements_added,
            )
        };
        let (expected, _) = at(1, None);
        let (off, plain) = at(2, None);
        let (basis, team) = at(2, Some(DEFAULT_BUDGET));
        assert_eq!(off, expected);
        assert_eq!(basis, expected);
        assert_eq!(shape(&team), shape(&plain));
        assert!(team.row_reuse.served_rows > 0);
    }

    /// A row with a handle past 2^16 is left out of the buffer and the rows before it stay
    /// servable.
    #[test]
    fn test_a_wide_row_is_not_kept() {
        let mut reuse = RowReuse::new(Some(DEFAULT_BUDGET), None).unwrap();
        reuse.keep((7, 1, true), &[0, 1, 2], 0, 3);
        reuse.keep((9, 2, true), &[3, 1 << 16], 0, (1 << 16) + 1);
        reuse.keep((11, 3, false), &[5, 6], 0, (1 << 16) + 1);
        let work: Vec<u32> = (100..100 + (1 << 16) + 1).collect();
        reuse.finish(&work);
        assert_eq!(reuse.stats.unkept_rows, 1);
        let (handles, ids) = reuse.find(7, 1, 3).expect("kept");
        assert_eq!((handles, ids.len(), ids[2]), (&[1u16, 2][..], 1 << 16, 102));
        assert!(reuse.find(9, 2, 2).is_none());
        assert!(reuse.find(7, 2, 3).is_none(), "another source's row");
        assert_eq!(reuse.find(11, 3, 2).expect("kept").0, &[6u16][..]);
        reuse.finish(&[]);
        assert!(reuse.find(7, 1, 3).is_none(), "one batch only");
    }

    /// Of a target and a reducer row with one lead, the reducer's is the row found.
    #[test]
    fn test_the_reducer_row_keeps_a_shared_lead() {
        let mut reuse = RowReuse::new(Some(DEFAULT_BUDGET), None).unwrap();
        reuse.keep((7, 1, false), &[0, 1], 0, 2);
        reuse.keep((7, 2, true), &[0, 2, 3], 0, 4);
        reuse.finish(&[10, 11, 12, 13]);
        assert!(reuse.find(7, 1, 2).is_none());
        assert_eq!(reuse.find(7, 2, 3).expect("kept").0, &[2u16, 3][..]);
    }
}
