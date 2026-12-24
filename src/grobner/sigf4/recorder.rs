//! The engine's research instruments behind no-op defaults (#1303). Each instrument is a trait
//! whose defaults do nothing, implemented by the zero-sized [`Off`]; one alias per feature picks
//! the instrument when the feature is on. The engine calls the alias unconditionally, so its body
//! carries no `cfg`, and a default build monomorphizes every hook to nothing. Arguments a hook
//! needs are passed as references or closures, never computed at the call.

use std::{marker::PhantomData, time::Instant};

use super::{Engine, LaneRow, PivotRow, ReducerBlock, RowSource, View};
use crate::{
    grobner::column_basis::Output,
    grobner::sigf4::{
        claim::Kind, signature::Signature, table::MonomialTable, SigF4Error, SigF4Options,
        SigF4Statistics,
    },
    FiniteField, Monomial, MultivariatePolynomial,
};

/// Every hook's default: holds nothing and does nothing.
/// Unconstructed in a build with every instrument compiled in.
#[allow(dead_code)]
pub(super) struct Off<const N: usize = 0, F = ()>(PhantomData<fn() -> F>);

impl<const N: usize, F> Default for Off<N, F> {
    fn default() -> Self {
        Self(PhantomData)
    }
}

#[cfg(any(test, feature = "research-sigf4"))]
pub(super) type Knobs = knobs::Research;
#[cfg(not(any(test, feature = "research-sigf4")))]
pub(super) type Knobs = Off;

#[cfg(feature = "research-sigf4")]
pub(super) type Carry<const N: usize, F> = carry::Route<N, F>;
#[cfg(not(feature = "research-sigf4"))]
pub(super) type Carry<const N: usize, F> = Off<N, F>;

#[cfg(feature = "research-adjacent")]
pub(super) type Adjacent<const N: usize> = Option<crate::grobner::sigf4::adjacent::Adjacent<N>>;
#[cfg(not(feature = "research-adjacent"))]
pub(super) type Adjacent<const N: usize> = Off<N>;

#[cfg(feature = "research-run-test")]
pub(super) type Census<'a, const N: usize, F> = census::Pass<'a, N, F>;
#[cfg(not(feature = "research-run-test"))]
pub(super) type Census<'a, const N: usize, F> = Off<N, F>;

#[cfg(feature = "research-work")]
pub(super) type Density = density::Trace;
#[cfg(not(feature = "research-work"))]
pub(super) type Density = Off;

#[cfg(feature = "research-cell-depth")]
pub(super) type Depth = crate::grobner::sigf4::cell_depth::Row;
#[cfg(not(feature = "research-cell-depth"))]
pub(super) type Depth = Off;

/// The serial pass's research knobs, read from `SigF4Options::research` (tests and
/// `research-sigf4`).
pub(super) trait Knob {
    /// #1309: a false zero is to be injected.
    #[inline]
    fn false_zero(_options: &SigF4Options) -> bool {
        false
    }

    /// The pair loop is the pre-#1185 oracle, and ratios are compared by cross-multiplication.
    #[inline]
    fn reference_pairs(_options: &SigF4Options) -> bool {
        false
    }

    #[inline]
    fn interreduction_live_entries(_options: &SigF4Options) -> Option<usize> {
        None
    }

    /// #1296 and #1184 reduce against field rows: no shared coefficients and no lane.
    #[inline]
    fn census_field_rows(_options: &SigF4Options) -> bool {
        false
    }

    /// The pairs of a new element: [`Engine::pairs`], or its reference under
    /// [`Self::reference_pairs`]. Whether the new lead is covered by an earlier one.
    #[inline]
    fn pairs<const N: usize, F: FiniteField>(
        engine: &mut Engine<'_, N, F>,
        sig: Signature<N>,
        lead: Monomial<N>,
        lead_mask: u64,
    ) -> bool {
        engine.pairs(sig, lead, lead_mask)
    }

    /// Counts a nonzero row of the serial pass, and turns the one #1309 names into a zero row.
    #[inline]
    fn inject_false_zero<const N: usize, F: FiniteField>(
        _engine: &mut Engine<'_, N, F>,
        _t: &Signature<N>,
        kind: Kind,
    ) -> Kind {
        kind
    }

    /// The bytes of a batch's row handles, for [`Self::record_held`].
    #[inline]
    fn handle_bytes(_handles: &[Vec<u32>]) -> usize {
        0
    }

    /// #1542's count of what a serial batch holds after its last target.
    #[inline]
    #[allow(clippy::type_complexity)]
    fn record_held<const N: usize, F: FiniteField>(
        _engine: &mut Engine<'_, N, F>,
        _block: &ReducerBlock<'_, N, F>,
        _targets: &[(Signature<N>, Vec<(u32, F)>)],
        _finals: &[(Signature<N>, Kind, Vec<(u32, F)>, u64)],
        _final_lanes: &[Option<LaneRow<F>>],
        _handles: usize,
    ) {
    }
}

impl Knob for Off {}

/// The arguments [`CarryRoute::conclude`] needs beside the engine.
#[cfg_attr(not(feature = "research-sigf4"), allow(dead_code))]
pub(super) struct CarryCall<'c, const N: usize, F: FiniteField> {
    pub(super) generators: &'c [MultivariatePolynomial<N, F>],
    pub(super) exported: Option<&'c mut Option<super::Exported<N, F>>>,
    pub(super) wall: Option<(Instant, std::time::Duration)>,
    pub(super) cancel: Option<&'c dyn Fn() -> bool>,
    pub(super) started: Instant,
}

/// `SignatureResearch::carry`: at its boundary the run stops and a conventional leg finishes it.
pub(super) trait CarryRoute<const N: usize, F: FiniteField>: Sized {
    fn new(options: &SigF4Options) -> Self;

    /// After a batch of `degree`, with `next` the next queued degree: true to stop here, with the
    /// conventional leg's seed kept for [`Self::conclude`].
    #[inline]
    fn due(
        &mut self,
        _engine: &Engine<'_, N, F>,
        _degree: u64,
        _next: Option<u64>,
        _generators: &[MultivariatePolynomial<N, F>],
    ) -> bool {
        false
    }

    /// The run's result, once [`Self::due`] has stopped it.
    fn conclude(
        self,
        engine: Engine<'_, N, F>,
        call: CarryCall<'_, N, F>,
    ) -> Result<Output<N, F>, SigF4Error>;
}

impl<const N: usize, F: FiniteField> CarryRoute<N, F> for Off<N, F> {
    #[inline]
    fn new(_options: &SigF4Options) -> Self {
        Self::default()
    }

    fn conclude(
        self,
        _engine: Engine<'_, N, F>,
        _call: CarryCall<'_, N, F>,
    ) -> Result<Output<N, F>, SigF4Error> {
        unreachable!("no carry boundary without research-sigf4")
    }
}

/// #1075's adjacent-round census of the serial symbolic stage's rows.
pub(super) trait SymbolicRecorder<const N: usize>: Sized {
    fn new(options: &SigF4Options) -> Self;

    /// Whether it builds the serial stage's rows; such a stage stays off the team.
    #[inline]
    fn on(&self) -> bool {
        false
    }

    /// One row's handles, appended to `out`, in place of the engine's interning. Called only
    /// while [`Self::on`]. `lead` is a reducer row's lead id, already in `out`.
    #[allow(clippy::too_many_arguments)]
    #[inline]
    fn row<F: FiniteField>(
        &mut self,
        _table: &mut MonomialTable<N>,
        _source: RowSource,
        _terms: View<'_, N, F>,
        _mult: (Monomial<N>, u64),
        _lead: Option<u32>,
        _work: &mut Vec<u32>,
        _out: &mut Vec<u32>,
    ) {
    }

    /// The batch's symbolic stage, begun at `clock`, has its columns.
    #[inline]
    fn batch(&mut self, _clock: Instant) {}

    /// Hands the census to the run's statistics.
    #[inline]
    fn finish(&mut self, _stats: &mut SigF4Statistics) {}
}

impl<const N: usize> SymbolicRecorder<N> for Off<N> {
    #[inline]
    fn new(_options: &SigF4Options) -> Self {
        Self::default()
    }
}

/// #1296's run-test census and #1184's row sketch, replaying a batch's serial pass.
pub(super) trait PassRecorder<'a, const N: usize, F: FiniteField>: Sized {
    /// Compiled in: the serial pass is then read pivot by pivot, so it never sweeps a band.
    const ON: bool = false;

    fn begin(
        options: &SigF4Options,
        batch: usize,
        targets: &[(Signature<N>, Vec<(u32, F)>)],
        block: &ReducerBlock<'a, N, F>,
        phase_a: bool,
    ) -> Self;

    /// Before row `t` (target `index`, or a promoted row) is reduced from `entries`. `rows(k)` is
    /// target `k`'s row as built; `pivot` what the pass would offer `t` now.
    #[inline]
    fn before<'p, 'r>(
        &mut self,
        _index: Option<usize>,
        _t: &Signature<N>,
        _entries: &[(u32, F)],
        _rows: impl Fn(usize) -> &'r [(u32, F)],
        _pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
    ) where
        F: 'p + 'r,
    {
    }

    /// The row's reduction took a pivot from an earlier target of the batch.
    #[inline]
    fn cascaded(&mut self) {}

    #[inline]
    fn after(&mut self, _index: Option<usize>, _kind: Kind, _products: u64) {}

    /// The row ended as `kind`, made monic as `row`.
    #[inline]
    fn element(&mut self, _kind: Kind, _row: &[(u32, F)]) {}

    #[inline]
    fn finish(self, _stats: &mut SigF4Statistics) {}
}

impl<'a, const N: usize, F: FiniteField> PassRecorder<'a, N, F> for Off<N, F> {
    #[inline]
    fn begin(
        _options: &SigF4Options,
        _batch: usize,
        _targets: &[(Signature<N>, Vec<(u32, F)>)],
        _block: &ReducerBlock<'a, N, F>,
        _phase_a: bool,
    ) -> Self {
        Self::default()
    }
}

/// #1033's density trace of the field workspace's touched path (`research-work`).
pub(super) trait DensityTrace: Sized {
    /// Compiled in: the workspace keeps its plain loop, which counts cells as they change, and
    /// never scans its columns.
    const ON: bool = false;

    /// A row of `entries` nonzeros from column `first` enters a workspace of `ncols` columns.
    fn intake(entries: usize, first: usize, ncols: usize) -> Self;

    /// A pivot of `products` products is applied at `column`.
    #[inline]
    fn application(&mut self, _column: usize, _products: usize) {}

    /// A cell changed from zero (`was_zero`) or to zero (`is_zero`).
    #[inline]
    fn cell(&mut self, _was_zero: bool, _is_zero: bool) {}

    /// A nonzero column without a pivot leaves for the output.
    #[inline]
    fn unpivoted(&mut self) {}

    #[inline]
    fn end<T>(self, _out: &[(u32, T)]) {}
}

impl DensityTrace for Off {
    #[inline]
    fn intake(_entries: usize, _first: usize, _ncols: usize) -> Self {
        Self::default()
    }
}

/// #1817's count of the products each cell of the field reducer's row takes before its read.
pub(super) trait CellDepth: Sized {
    /// A row of `entries` enters a field workspace of `ncols` columns.
    fn enter<F>(entries: &[(u32, F)], ncols: usize) -> Self;

    /// What the pass offers the row at a nonzero column: applied when it is a pivot.
    #[inline]
    fn offered<'p, F>(&mut self, pivot: Option<PivotRow<'p, F>>) -> Option<PivotRow<'p, F>> {
        pivot
    }

    /// The next row this thread reduces is the final interreduction's.
    #[inline]
    fn interreducing() {}
}

impl CellDepth for Off {
    #[inline]
    fn enter<F>(_entries: &[(u32, F)], _ncols: usize) -> Self {
        Self::default()
    }
}

#[cfg(feature = "research-cell-depth")]
mod depth {
    use super::{CellDepth, PivotRow};
    use crate::grobner::sigf4::cell_depth::{mark_interreduction, section, Row};

    impl CellDepth for Row {
        fn enter<F>(entries: &[(u32, F)], ncols: usize) -> Self {
            Row::load(entries.iter().map(|e| e.0 as usize), ncols, section())
        }

        fn offered<'p, F>(&mut self, pivot: Option<PivotRow<'p, F>>) -> Option<PivotRow<'p, F>> {
            match &pivot {
                None => {}
                Some(PivotRow::Field(row)) => self.apply(row[1..].iter().map(|e| e.0 as usize)),
                Some(PivotRow::Shared(columns, _)) => {
                    self.apply(columns[1..].iter().map(|&c| c as usize))
                }
                Some(PivotRow::Narrow(columns, _)) => {
                    self.apply(columns[1..].iter().map(|&c| usize::from(c)))
                }
                Some(PivotRow::Lane(_)) => unreachable!("a lane pivot in a field workspace"),
            }
            pivot
        }

        fn interreducing() {
            mark_interreduction();
        }
    }
}

#[cfg(any(test, feature = "research-sigf4"))]
mod knobs {
    use std::{cmp::Ordering, mem::size_of};

    use super::{Engine, Kind, Knob, LaneRow, ReducerBlock, Signature};
    use crate::{
        grobner::{
            divmask::rejects,
            sigf4::{
                engine::{gcd_is_one, Pending, Source},
                signature::{divides, SyzygySource},
                FalseZero, HeldBytes, SigF4Options,
            },
        },
        FiniteField, Monomial,
    };

    /// Reads `SigF4Options::research`.
    pub(in super::super) struct Research;

    impl Knob for Research {
        fn false_zero(options: &SigF4Options) -> bool {
            options.research.false_zero.is_some()
        }

        fn reference_pairs(options: &SigF4Options) -> bool {
            options.research.reference_pairs
        }

        fn interreduction_live_entries(options: &SigF4Options) -> Option<usize> {
            options.research.interreduction_live_entries
        }

        #[cfg(feature = "research-run-test")]
        fn census_field_rows(options: &SigF4Options) -> bool {
            options.research.run_test.is_some() || options.research.row_sketch
        }

        fn pairs<const N: usize, F: FiniteField>(
            engine: &mut Engine<'_, N, F>,
            sig: Signature<N>,
            lead: Monomial<N>,
            lead_mask: u64,
        ) -> bool {
            if engine.options.research.reference_pairs {
                engine.pairs_reference(sig, lead, lead_mask)
            } else {
                engine.pairs(sig, lead, lead_mask)
            }
        }

        fn inject_false_zero<const N: usize, F: FiniteField>(
            engine: &mut Engine<'_, N, F>,
            t: &Signature<N>,
            kind: Kind,
        ) -> Kind {
            let k = engine.stats.nonzero_rows;
            engine.stats.nonzero_rows += 1;
            if engine.options.research.false_zero != Some(k) {
                return kind;
            }
            engine.stats.false_zero = Some(FalseZero {
                degree: t.degree(),
                index: t.index,
                input_row: *t == Signature::new(engine.inputs[t.index as usize][0].0, t.index),
                element: kind == Kind::Element,
                batch: engine.stats.batches,
            });
            Kind::Zero
        }

        fn handle_bytes(handles: &[Vec<u32>]) -> usize {
            handles.iter().map(|h| vec_bytes(h)).sum()
        }

        #[allow(clippy::type_complexity)]
        fn record_held<const N: usize, F: FiniteField>(
            engine: &mut Engine<'_, N, F>,
            block: &ReducerBlock<'_, N, F>,
            targets: &[(Signature<N>, Vec<(u32, F)>)],
            finals: &[(Signature<N>, Kind, Vec<(u32, F)>, u64)],
            final_lanes: &[Option<LaneRow<F>>],
            handles: usize,
        ) {
            let lane_rows = block.lane.as_ref().map_or(&[][..], |(_, rows)| rows);
            let lane_bytes = |row: &LaneRow<F>| row.bytes() + size_of::<LaneRow<F>>();
            let reducer_entries = block.rows.iter().map(Vec::len).sum::<usize>()
                + block.shared.iter().map(|r| r.columns.len()).sum::<usize>();
            let reducer_entries = if block.rows.is_empty() && block.shared.is_empty() {
                lane_rows.iter().map(|r| r.nonzeros() as usize + 1).sum()
            } else {
                reducer_entries
            };
            let shared_indices: usize = block.shared.iter().map(|r| r.columns.bytes()).sum();
            let lane_indices: usize = lane_rows.iter().map(LaneRow::index_bytes).sum();
            let finals_bytes: usize = finals.iter().map(|f| vec_bytes(&f.2)).sum::<usize>()
                + final_lanes.iter().flatten().map(lane_bytes).sum::<usize>();
            let element_entries = finals
                .iter()
                .zip(final_lanes)
                .filter(|(f, _)| f.1 == Kind::Element)
                .map(|(f, lane)| {
                    lane.as_ref()
                        .map_or(f.2.len(), |r| r.nonzeros() as usize + 1)
                })
                .sum();
            engine.stats.held.push(HeldBytes {
                columns: block.ncols,
                lane: block.lane.is_some(),
                handles,
                reducer_entries,
                reducers: block.rows.iter().map(|r| vec_bytes(r)).sum::<usize>()
                    + shared_indices
                    + std::mem::size_of_val(block.shared)
                    + lane_rows.iter().map(lane_bytes).sum::<usize>(),
                reducer_indices: shared_indices + lane_indices,
                target_entries: targets.iter().map(|t| t.1.len()).sum(),
                targets: targets.iter().map(|t| vec_bytes(&t.1)).sum(),
                finals: finals_bytes,
                element_entries,
                fixed: block.ncols * (size_of::<Monomial<N>>() + 2 * size_of::<u32>())
                    + block.workspace_bytes(),
                basis_terms: engine.basis.iter().map(|e| e.terms.len()).sum(),
                basis: engine.basis.iter().map(|e| e.terms.bytes()).sum(),
            });
        }
    }

    /// A `Vec`'s heap bytes and its header (#1542's count).
    fn vec_bytes<T>(v: &[T]) -> usize {
        std::mem::size_of_val(v) + size_of::<Vec<T>>()
    }

    impl super::super::RowColumns {
        /// Heap bytes holding the columns.
        fn bytes(&self) -> usize {
            match self {
                Self::Wide(c) => std::mem::size_of_val(c.as_slice()),
                Self::Narrow(c) => std::mem::size_of_val(c.as_slice()),
            }
        }
    }

    impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
        /// The pair loop as it stood before #1185, kept as the oracle `pairs` is tested against:
        /// both Koszul signatures and both halves computed per pair, the Koszul insert before the
        /// query.
        fn pairs_reference(
            &mut self,
            sig: Signature<N>,
            lead: Monomial<N>,
            lead_mask: u64,
        ) -> bool {
            let id = self.basis.len() as u32;
            let order = self.order;
            let mut covered = false;
            for g in 0..self.basis.len() {
                let (g_sig, g_lead) = (self.basis[g].sig, self.basis[g].lead);
                covered =
                    covered || (!rejects(self.lead_masks[g], lead_mask) && divides(&g_lead, &lead));
                self.stats.pair_work.visited += 1;
                let k_new = sig.times(&g_lead);
                let k_old = g_sig.times(&lead);
                let koszul = &mut self.stats.pair_work.koszul;
                match k_new.cmp_in(&k_old, order) {
                    Ordering::Greater => {
                        self.syzygies
                            .insert_counted(k_new, SyzygySource::Koszul, koszul)
                    }
                    Ordering::Less => {
                        self.syzygies
                            .insert_counted(k_old, SyzygySource::Koszul, koszul)
                    }
                    Ordering::Equal => false,
                };
                // #1638: the reference loop's inserts are store calls of the round too.

                let lcm = Monomial::lcm(&lead, &g_lead);
                let u = lcm.checked_div(&lead).expect("lcm");
                let v = lcm.checked_div(&g_lead).expect("lcm");
                let (su, sv) = (sig.times(&u), g_sig.times(&v));
                let source = match su.cmp_in(&sv, order) {
                    Ordering::Equal => {
                        self.stats.pairs_singular += 1;
                        continue;
                    }
                    Ordering::Greater => (su, id, g as u32),
                    Ordering::Less => (sv, g as u32, id),
                };
                self.stats.pairs_created += 1;
                if gcd_is_one(&lead, &g_lead) {
                    self.stats.rejected_product += 1;
                    continue;
                }
                let (t, element, other) = source;
                if self.reject_by_syzygy(&t, true) {
                    continue;
                }
                self.stats.pair_work.pushed += 1;
                self.push(Pending {
                    sig: t,
                    source: Source::Pair { element, other },
                });
            }
            covered
        }
    }
}

#[cfg(feature = "research-sigf4")]
mod carry {
    use super::{CarryCall, CarryRoute, Engine, Output};
    use crate::{
        grobner::sigf4::{
            carry::{CarryMode, CarryReport, CarryStop},
            conventional_options, SigF4Error, SigF4Options, SigF4Statistics,
        },
        FiniteField, MultivariatePolynomial,
    };
    use std::time::Instant;

    /// The boundary, when the options set one, and what a run that reached it carries: the
    /// degree finished and the conventional leg's seed.
    pub(in super::super) struct Route<const N: usize, F: FiniteField> {
        stop: Option<CarryStop>,
        carried: Option<(u64, Vec<MultivariatePolynomial<N, F>>)>,
    }

    /// The engine's statistics, the rest of it dropped: the conventional leg runs without the
    /// signature basis and table.
    fn release<'a, const N: usize, F: FiniteField>(
        engine: Engine<'a, N, F>,
    ) -> &'a mut SigF4Statistics {
        engine.stats
    }

    impl<const N: usize, F: FiniteField> CarryRoute<N, F> for Route<N, F> {
        fn new(options: &SigF4Options) -> Self {
            Self {
                stop: options.research.carry.map(CarryStop::new),
                carried: None,
            }
        }

        fn due(
            &mut self,
            engine: &Engine<'_, N, F>,
            degree: u64,
            next: Option<u64>,
            generators: &[MultivariatePolynomial<N, F>],
        ) -> bool {
            let Some(carry) = self.stop.as_mut().and_then(|stop| {
                stop.due(degree, next, || engine.minimal_lead_count())
                    .then_some(stop.carry)
            }) else {
                return false;
            };
            let mut seed = match carry.mode {
                CarryMode::Restart => Vec::new(),
                CarryMode::Continue => engine.minimal_elements(),
            };
            seed.extend(generators.iter().cloned());
            self.carried = Some((degree, seed));
            true
        }

        fn conclude(
            self,
            engine: Engine<'_, N, F>,
            call: CarryCall<'_, N, F>,
        ) -> Result<Output<N, F>, SigF4Error> {
            let (degree, seed) = self.carried.expect("conclude follows a due boundary");
            let signature_elements = engine.basis.len();
            let (order, options) = (engine.order, engine.options);
            let stats = release(engine);
            let prefix = call.started.elapsed();
            if let Some(slot) = call.exported {
                stats.carry = Some(CarryReport {
                    degree,
                    seed: seed.len(),
                    signature_elements,
                    prefix,
                    ..Default::default()
                });
                stats.total = prefix;
                *slot = Some((degree, signature_elements, seed));
                return Ok(Output::Polynomials(Vec::new()));
            }
            let clock = Instant::now();
            let remaining = call
                .wall
                .map(|(start, budget)| budget.saturating_sub(start.elapsed()));
            let f4_options = conventional_options(options, remaining);
            let (result, f4_stats) =
                crate::grobner::f4::f4_cancellable_reported(&seed, order, &f4_options, call.cancel);
            stats.carry = Some(CarryReport {
                degree,
                seed: seed.len(),
                signature_elements,
                prefix,
                conventional: clock.elapsed(),
                conventional_batches: f4_stats.batches,
            });
            let reduced = result.map_err(SigF4Error::Budget)?;
            stats.reduced_basis_elements = reduced.len();
            let reduced = Output::Polynomials(reduced);
            super::super::certified(
                call.generators,
                reduced,
                order,
                options,
                stats,
                call.started,
            )
        }
    }
}

#[cfg(feature = "research-adjacent")]
mod adjacent {
    use std::time::Instant;

    use super::{RowSource, SymbolicRecorder, View};
    use crate::{
        grobner::sigf4::{
            adjacent::{Adjacent, RowTerms, SourceKey},
            table::MonomialTable,
            SigF4Options, SigF4Statistics,
        },
        FiniteField, Monomial,
    };

    /// #1075's buffer key for a row source: inputs with the top bit set, elements by id.
    fn source_key(source: RowSource) -> SourceKey {
        match source {
            RowSource::Input(i) => i as u64 | 1 << 63,
            RowSource::Element(id) => u64::from(id),
        }
    }

    impl<const N: usize> SymbolicRecorder<N> for Option<Adjacent<N>> {
        fn new(options: &SigF4Options) -> Self {
            // Design 1 only: design 2's parallel pass and the claim cascade count products
            // otherwise.
            Adjacent::new(options.research.adjacent, options.research.adjacent_budget)
        }

        fn on(&self) -> bool {
            self.is_some()
        }

        fn row<F: FiniteField>(
            &mut self,
            table: &mut MonomialTable<N>,
            source: RowSource,
            terms: View<'_, N, F>,
            mult: (Monomial<N>, u64),
            lead: Option<u32>,
            work: &mut Vec<u32>,
            out: &mut Vec<u32>,
        ) {
            let adjacent = self.as_mut().expect("called only while on");
            let key = (source_key(source), mult.0);
            adjacent.row(table, key, terms, mult, lead, work, out);
        }

        fn batch(&mut self, clock: Instant) {
            if let Some(adjacent) = self.as_mut() {
                adjacent.finish();
                adjacent.record(clock.elapsed().as_nanos() as u64);
            }
        }

        fn finish(&mut self, stats: &mut SigF4Statistics) {
            if let Some(census) = self.take() {
                stats.adjacent = census.batches;
            }
        }
    }

    impl<const N: usize, F: FiniteField> RowTerms<N> for View<'_, N, F> {
        fn len(self) -> usize {
            View::len(self)
        }

        /// [`View::intern_times`] with the prefetch off: the same lookup a term, hashed or packed
        /// (#1608). The table's prefetch modes are not honoured here.
        #[inline]
        fn intern_range(
            self,
            table: &mut MonomialTable<N>,
            (from, to): (usize, usize),
            mult: &Monomial<N>,
            hm: u64,
            work: &mut Vec<u32>,
            out: &mut Vec<u32>,
            kept: &mut Vec<u32>,
        ) {
            match self {
                View::Full(terms, hashes) => {
                    for ((m, _), &h) in terms[from..to].iter().zip(&hashes[from..to]) {
                        let id = table.find_or_insert(*m * *mult, h.wrapping_add(hm));
                        kept.push(id);
                        out.push(table.local(id, work));
                    }
                }
                View::Ids(ids, _) => match table.pack(mult) {
                    None => {
                        for &id in &ids[from..to] {
                            let (id, local) = table.intern_times_id(id, mult, hm, work);
                            kept.push(id);
                            out.push(local);
                        }
                    }
                    Some(key) => {
                        for &id in &ids[from..to] {
                            let (id, local) = table.intern_times_packed_id(id, mult, key, hm, work);
                            kept.push(id);
                            out.push(local);
                        }
                    }
                },
            }
        }
    }
}

#[cfg(feature = "research-run-test")]
mod census {
    use super::{Kind, PassRecorder, PivotRow, ReducerBlock, Signature};
    use crate::{
        grobner::sigf4::{
            row_sketch::RowSketch, run_test::RunCensus, SigF4Options, SigF4Statistics,
        },
        FiniteField,
    };

    /// The batch's censuses: the run test, its cross-run variant (#1319), and the row sketch.
    /// None runs on a batch that ran phase A.
    pub(in super::super) struct Pass<'a, const N: usize, F: FiniteField> {
        run: Option<RunCensus<F>>,
        cross: Option<RunCensus<F>>,
        sketch: Option<RowSketch<'a, N, F>>,
        cascaded: bool,
    }

    impl<'a, const N: usize, F: FiniteField> PassRecorder<'a, N, F> for Pass<'a, N, F> {
        const ON: bool = true;

        fn begin(
            options: &SigF4Options,
            batch: usize,
            targets: &[(Signature<N>, Vec<(u32, F)>)],
            block: &ReducerBlock<'a, N, F>,
            phase_a: bool,
        ) -> Self {
            let research = &options.research;
            let census = |cross| {
                research.run_test.filter(|_| !phase_a).map(|s| {
                    let sigs: Vec<Signature<N>> = targets.iter().map(|t| t.0).collect();
                    let (order, ncols) = (block.order, block.ncols);
                    RunCensus::<F>::new(s, batch, &sigs, block.sigs, order, ncols, cross)
                })
            };
            Self {
                run: census(false),
                cross: census(true),
                sketch: (research.row_sketch && !phase_a).then(|| {
                    RowSketch::<N, F>::new(batch, block.rows, block.sigs, block.at, block.order)
                }),
                cascaded: false,
            }
        }

        fn before<'p, 'r>(
            &mut self,
            index: Option<usize>,
            t: &Signature<N>,
            entries: &[(u32, F)],
            rows: impl Fn(usize) -> &'r [(u32, F)],
            mut pivot: impl FnMut(usize) -> Option<PivotRow<'p, F>>,
        ) where
            F: 'p + 'r,
        {
            if let Some(i) = index {
                for census in [self.run.as_mut(), self.cross.as_mut()]
                    .into_iter()
                    .flatten()
                {
                    census.before(i, &rows, &mut pivot);
                }
            }
            if let Some(sketch) = self.sketch.as_mut() {
                sketch.before(t, entries);
            }
            self.cascaded = false;
        }

        fn cascaded(&mut self) {
            self.cascaded = true;
        }

        fn after(&mut self, index: Option<usize>, kind: Kind, products: u64) {
            for census in [self.run.as_mut(), self.cross.as_mut()]
                .into_iter()
                .flatten()
            {
                census.after(index, kind, products);
            }
            if let Some(sketch) = self.sketch.as_mut() {
                sketch.after(kind, products, self.cascaded, index.is_none());
            }
        }

        fn element(&mut self, kind: Kind, row: &[(u32, F)]) {
            if let (Some(sketch), Kind::Element) = (self.sketch.as_mut(), kind) {
                sketch.element(row);
            }
        }

        fn finish(self, stats: &mut SigF4Statistics) {
            if let Some(census) = self.run {
                stats.run_test.push(census.finish());
            }
            if let Some(census) = self.cross {
                stats.run_test_cross.push(census.finish());
            }
            if let Some(sketch) = self.sketch {
                stats.row_sketch.push(sketch.record);
            }
        }
    }
}

#[cfg(feature = "research-work")]
mod density {
    use super::DensityTrace;
    use crate::linalg::work::{density_application, density_end, density_intake};

    /// Exact nonzeros at or right of the current column, and the pivots applied so far.
    pub(in super::super) struct Trace {
        ncols: usize,
        nonzeros: usize,
        applied: usize,
    }

    impl DensityTrace for Trace {
        const ON: bool = true;

        fn intake(entries: usize, first: usize, ncols: usize) -> Self {
            density_intake(entries, first, ncols);
            Self {
                ncols,
                nonzeros: entries,
                applied: 0,
            }
        }

        fn application(&mut self, column: usize, products: usize) {
            density_application(self.nonzeros, column, self.ncols, self.applied, products);
            self.applied += 1;
            self.nonzeros -= 1;
        }

        fn cell(&mut self, was_zero: bool, is_zero: bool) {
            self.nonzeros += usize::from(was_zero);
            self.nonzeros -= usize::from(is_zero);
        }

        fn unpivoted(&mut self) {
            self.nonzeros -= 1;
        }

        fn end<T>(self, out: &[(u32, T)]) {
            debug_assert_eq!(self.nonzeros, 0);
            density_end(
                out.len(),
                out.first().map_or(0, |e| e.0 as usize),
                self.ncols,
            );
        }
    }
}
