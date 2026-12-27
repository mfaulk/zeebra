//! Final interreduction in the engine's own representation (#971, M33 candidate G2-2).
//!
//! The reduced Gröbner basis is unique, so each minimal element's reduced form is its lead plus the
//! normal form of its tail, whichever basis elements serve as reducers. That lets the closure take
//! its reducers from the engine's cached least-ratio search and intern through the run-wide
//! monomial table, and the tails-only sweep (#879) run in the engine's [`Workspace`], so the
//! signature basis is never materialized as polynomials. Only the reduced basis is.

use super::{divides, mask, Engine, View, Workspace, NONE};
use crate::grobner::team_idle;
use crate::{
    fields::ConcurrentJob,
    grobner::{
        column_basis::{ColumnBasis, Output},
        f4::interreduce::MatrixInterreductionReport,
    },
    linalg::{
        dispatch::LaneOptions,
        lane::{Lane, LaneRow, LaneWorkspace},
    },
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};
use std::sync::atomic::{AtomicUsize, Ordering};

/// The F4 interreduction budgets the polynomial route applies, which this route keeps.
#[derive(Clone, Copy)]
pub(in crate::grobner::sigf4) struct Limits {
    pub rows: usize,
    pub columns: usize,
    pub live_entries: usize,
}

/// Why the column-space route did not produce a basis.
pub(super) enum Declined {
    /// A budget refused the closure or the sweep; the caller falls back to the polynomial route.
    Refused,
    /// The stop predicate fired; `elements` minimal elements were pending.
    Stopped { elements: usize },
}

type Reduced<const N: usize, F> = (Output<N, F>, MatrixInterreductionReport);

/// The sweep's working row: over the field, or in a lane (#1571).
enum Sweep<F> {
    Field(Workspace<F>),
    Lane(LaneWorkspace<F>),
}

/// A seed's reduced row: over the matrix's columns, or built.
enum Swept<const N: usize, F: FiniteField> {
    Columns(Vec<(u32, F)>),
    Polynomial(MultivariatePolynomial<N, F>),
}

/// #1655: one block of seeds swept on the team. Every pivot a seed reads is a row as the closure
/// built it, so the seeds share the matrix and nothing else.
struct TeamSweep<'a, const N: usize, F> {
    /// The block's seeds, as indices into `rows`, in output order.
    seeds: &'a [usize],
    rows: &'a [Vec<(u32, F)>],
    lanes: &'a [Option<LaneRow<F>>],
    lane: Option<Lane<F>>,
    pivot_at: &'a [u32],
    columns: &'a [Monomial<N>],
    as_columns: bool,
    workers: usize,
}

/// A block's outcome per seed, in the block's order: the row, its products and its entries.
type Block<const N: usize, F> = Vec<(Swept<N, F>, u64, usize)>;

impl<const N: usize, F: FiniteField> TeamSweep<'_, N, F> {
    fn sweep_one(&self, sweep: &mut Sweep<F>, k: usize) -> (Swept<N, F>, u64, usize) {
        let seed = &self.rows[k];
        let lead = seed[0].0 as usize;
        let (mut out, products) = match sweep {
            Sweep::Field(workspace) => workspace.reduce(seed, |c| {
                let k = self.pivot_at[c];
                (c != lead && k != NONE).then(|| self.rows[k as usize].as_slice())
            }),
            Sweep::Lane(workspace) => workspace.reduce(seed, |c| {
                let k = self.pivot_at[c];
                if c != lead && k != NONE {
                    self.lanes[k as usize].as_ref()
                } else {
                    None
                }
            }),
        };
        debug_assert_eq!(
            out[0],
            (lead as u32, F::one()),
            "a seed keeps its monic lead"
        );
        let entries = out.len();
        let row = if self.as_columns {
            out.shrink_to_fit();
            Swept::Columns(out)
        } else {
            Swept::Polynomial(MultivariatePolynomial::from_distinct_terms(
                out.into_iter().map(|(c, v)| (self.columns[c as usize], v)),
            ))
        };
        (row, products, entries)
    }
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for TeamSweep<'_, N, F> {
    type Output = Block<N, F>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        let n = self.seeds.len();
        let next = AtomicUsize::new(0);
        let ncols = self.pivot_at.len();
        let claimed = crate::util::team::run(self.workers.min(n), |_| {
            let mut sweep = match self.lane {
                Some(lane) => Sweep::Lane(LaneWorkspace::new(lane, ncols)),
                None => Sweep::Field(Workspace::new(ncols)),
            };
            let mut done = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= n {
                    break done;
                }
                done.push((i, self.sweep_one(&mut sweep, self.seeds[i])));
            }
        });
        let mut slots: Vec<Option<(Swept<N, F>, u64, usize)>> = (0..n).map(|_| None).collect();
        for member in claimed {
            let done = member.unwrap_or_else(|payload| std::panic::resume_unwind(payload));
            for (i, row) in done {
                slots[i] = Some(row);
            }
        }
        slots
            .into_iter()
            .map(|slot| slot.expect("every seed was swept"))
            .collect()
    }
}

/// The seeds a block of the team sweep holds: enough that a team is spawned at most sixteen times
/// a sweep, and at least sixteen seeds a worker.
fn team_block(seeds: usize, workers: usize) -> usize {
    seeds.div_ceil(16).max(16 * workers)
}

/// The lane the sweep runs in under `interreduction_lane`: the small lane at primes up to
/// [`crate::linalg::lane::MAX_LANE_PRIME`] (#1840), the 31-bit lane above it and below 2^31
/// (#1571). A field offers at most one of the two.
fn sweep_lane<F: FiniteField>(nonzeros: usize, columns: usize, minimum: usize) -> Option<Lane<F>> {
    // #1949: column occupancy estimates reuse before the sweep has any product counts.
    let small = occupied(nonzeros, columns, minimum);
    LaneOptions::new(small, true, false).select::<F>()
}

/// Whether the matrix holds at least `minimum` nonzeros a column on average; any matrix at zero.
fn occupied(nonzeros: usize, columns: usize, minimum: usize) -> bool {
    minimum == 0 || nonzeros.checked_div(columns).is_some_and(|n| n >= minimum)
}

/// Whether the matrix is at least `percent` full: `nonzeros` of its `rows * columns` cells.
fn filled(nonzeros: usize, rows: usize, columns: usize, percent: usize) -> bool {
    let cells = rows.saturating_mul(columns);
    cells > 0 && nonzeros.saturating_mul(100) >= cells.saturating_mul(percent)
}

/// The sweep's lane under these options (#2459): [`sweep_lane`] under `interreduction_lane`;
/// under `interreduction_lane_by_occupancy` alone, either lane and only for a matrix at least
/// [`SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT`] full; otherwise none.
///
/// [`SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT`]: crate::grobner::sigf4::SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT
fn chosen_lane<F: FiniteField>(
    tuning: &crate::grobner::sigf4::SignatureTuning,
    nonzeros: usize,
    rows: usize,
    columns: usize,
) -> Option<Lane<F>> {
    use crate::grobner::sigf4::SignatureTuning;
    if tuning.interreduction_lane {
        sweep_lane(
            nonzeros,
            columns,
            tuning.interreduction_lane_min_column_entries,
        )
    } else if tuning.interreduction_lane_by_occupancy
        && filled(
            nonzeros,
            rows,
            columns,
            SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT,
        )
    {
        LaneOptions::new(true, true, false).select::<F>()
    } else {
        None
    }
}

/// The minimal elements: one per minimal generator of the lead ideal, the earliest inserted on a
/// tied lead, in ascending lead order.
pub(super) fn minimal<const N: usize>(leads: &[Monomial<N>], order: MonomialOrder) -> Vec<u32> {
    let mut ids: Vec<u32> = (0..leads.len() as u32).collect();
    ids.sort_by(|&a, &b| {
        order
            .cmp(&leads[a as usize], &leads[b as usize])
            .then(a.cmp(&b))
    });
    let mut kept: Vec<(u64, u32)> = Vec::new();
    for id in ids {
        let lead = &leads[id as usize];
        let m = mask(lead);
        // A graded order puts every divisor first, so the kept set is final when `lead` is read.
        let covered = kept
            .iter()
            .any(|&(k, other)| k & !m == 0 && divides(&leads[other as usize], lead));
        if !covered {
            kept.push((m, id));
        }
    }
    kept.into_iter().map(|(_, id)| id).collect()
}

impl<const N: usize, F: FiniteField> Engine<'_, N, F> {
    /// The reduced basis from the signature basis' own rows, or why not.
    ///
    /// With `release`, the signature basis' terms are dropped once the matrix is built when no
    /// budget can then refuse the sweep: a caller that sets it reads no terms after an `Ok`.
    /// With `as_columns` the reduced rows are returned over the matrix's columns (#1342), and no
    /// polynomial is built.
    pub(super) fn interreduce_in_columns(
        &mut self,
        limits: Limits,
        release: bool,
        as_columns: bool,
        mut should_stop: impl FnMut() -> bool,
    ) -> Result<Reduced<N, F>, Declined> {
        let order = self.order;
        let leads: Vec<Monomial<N>> = self.basis.iter().map(|e| e.lead).collect();
        let seeds = minimal(&leads, order);
        let elements = seeds.len();
        if should_stop() {
            return Err(Declined::Stopped { elements });
        }

        // The closure: every seed row, then one reducer multiple per divisible column, interned
        // through the run's table as symbolic preprocessing does. Rows take their coefficients
        // here, while the source's terms are being read anyway, and hold batch-local ids until
        // the columns are sorted (#1311).
        self.table.begin_batch();
        let mut work: Vec<u32> = Vec::new();
        let mut rows: Vec<Vec<(u32, F)>> = Vec::with_capacity(elements);
        let mut nonzeros = 0usize;
        for &id in &seeds {
            let row: Vec<(u32, F)> = match self.basis[id as usize].terms.view() {
                View::Full(terms, hashes) => terms
                    .iter()
                    .zip(hashes)
                    .map(|(&(m, c), &h)| (self.table.intern(m, h, &mut work), c))
                    .collect(),
                // Already interned: only the batch-local id is new.
                View::Ids(ids, coeffs) => ids
                    .iter()
                    .zip(coeffs)
                    .map(|(&t, &c)| (self.table.local(t, &mut work), c))
                    .collect(),
            };
            nonzeros += row.len();
            rows.push(row);
        }
        // A seed's own row is the pivot at its lead (#1293): a reducer multiple there would be a
        // second copy of a minimal element at the same lead.
        let mut seed_at = vec![NONE; work.len()];
        for (k, row) in rows.iter().enumerate() {
            seed_at[row[0].0 as usize] = k as u32;
        }
        let mut next = 0;
        while next < work.len() {
            // #1638: a round ends where the columns its reducer rows brought begin.
            let column = work[next];
            let lead = next as u32;
            next += 1;
            if seed_at.get(lead as usize).is_some_and(|&k| k != NONE) {
                continue;
            }
            let id = self.reducer(column);
            if id == NONE {
                continue;
            }
            let e = &self.basis[id as usize];
            let terms = e.terms.view();
            let mult = self
                .table
                .mono(column)
                .checked_div(&e.lead)
                .expect("the lead divides the column");
            let hm = self
                .table
                .hash_of(column)
                .wrapping_sub(terms.lead_hash(&self.table));
            let mut handles = Vec::with_capacity(terms.len());
            handles.push(lead);
            terms.intern_times(&mut self.table, 1, &mult, hm, &mut work, &mut handles);
            nonzeros += handles.len();
            rows.push(terms.entries(handles, |h| h));
            if rows.len() > limits.rows
                || work.len() > limits.columns
                || nonzeros > limits.live_entries
            {
                return Err(Declined::Refused);
            }
        }
        if work.len() > limits.columns || nonzeros > limits.live_entries {
            return Err(Declined::Refused);
        }
        if should_stop() {
            return Err(Declined::Stopped { elements });
        }

        // Columns descending, batch-local ids remapped to positions in place: rows then read left
        // to right.
        let monomials: Vec<Monomial<N>> = work.iter().map(|&id| *self.table.mono(id)).collect();
        let by_position = crate::sorting::positions_descending(&monomials, order);
        let mut position = vec![0u32; monomials.len()];
        for (k, &id) in by_position.iter().enumerate() {
            position[id as usize] = k as u32;
        }
        let columns: Vec<Monomial<N>> = by_position
            .iter()
            .map(|&id| monomials[id as usize])
            .collect();
        let ncols = columns.len();
        for row in &mut rows {
            for entry in row.iter_mut() {
                entry.0 = position[entry.0 as usize];
            }
        }
        let mut pivot_at = vec![NONE; ncols];
        for (k, row) in rows.iter().enumerate() {
            pivot_at[row[0].0 as usize] = k as u32;
        }
        // No budget can refuse the sweep below, so the signature basis' terms are not needed
        // again and need not overlap the matrix and the output (#1293).
        if release && nonzeros + ncols <= limits.live_entries {
            for e in &mut self.basis {
                e.terms.release();
            }
        }
        if should_stop() {
            return Err(Declined::Stopped { elements });
        }

        // #1571, #1840: every row in a narrow lane, when the switch and the field allow it. A seed
        // keeps its field row too, as the sweep's input; a reducer's field row is dropped here.
        let lane = chosen_lane(&self.options.tuning, nonzeros, rows.len(), ncols);
        let mut lanes: Vec<Option<LaneRow<F>>> = Vec::new();
        if let Some(lane) = &lane {
            lanes.reserve_exact(rows.len());
            for (k, row) in rows.iter_mut().enumerate() {
                lanes.push(Some(LaneRow::from_monic(lane, lane.kernel(), row)));
                if k >= elements {
                    *row = Vec::new();
                }
            }
        }

        // Tails only: each seed's tail swept against the fixed rows; its own lead is kept.
        let mut sweep = match lane {
            Some(lane) => Sweep::Lane(LaneWorkspace::new(lane, ncols)),
            None => Sweep::Field(Workspace::new(ncols)),
        };
        let mut reduced = Vec::with_capacity(if as_columns { 0 } else { elements });
        let mut kept: Vec<Vec<(u32, F)>> =
            Vec::with_capacity(if as_columns { elements } else { 0 });
        let mut peak = nonzeros;
        self.stats.interreduction_rows = rows.len();
        // Leads ascending by position are the output's descending order, so no polynomial's lead
        // is searched for afterwards.
        let lead_keys: Vec<(u8, usize)> = rows[..elements]
            .iter()
            .map(|row| (0, row[0].0 as usize))
            .collect();
        let by_lead = crate::sorting::positions_by_key(&lead_keys);
        // A row reduces only columns right of its own lead, so once the sweep reaches a lead every
        // row whose lead is left of it is dead: the matrix is freed as the output is built (#1342).
        let mut swept = 0;
        let stage = team_idle::stage(team_idle::Stage::InterreductionSweep);
        let workers = if self.options.interreduction_team {
            self.team.min(elements)
        } else {
            1
        };
        let mut by_lead = by_lead;
        if workers > 1 {
            let block = team_block(elements, workers);
            let mut first = 0;
            while first < elements {
                let seeds = &by_lead[first..elements.min(first + block)];
                let lead = rows[seeds[0]][0].0 as usize;
                for &dead in &pivot_at[swept..lead] {
                    if dead != NONE {
                        rows[dead as usize] = Vec::new();
                        if let Some(row) = lanes.get_mut(dead as usize) {
                            *row = None;
                        }
                    }
                }
                swept = lead;
                let job = TeamSweep {
                    seeds,
                    rows: &rows,
                    lanes: &lanes,
                    lane,
                    pivot_at: &pivot_at,
                    columns: &columns,
                    as_columns,
                    workers,
                };
                // A field that cannot cross threads is found at the first block, with nothing swept.
                let Ok(done) = F::run_concurrent(job) else {
                    break;
                };
                self.stats.interreduction_team = workers;
                for (row, products, entries) in done {
                    self.stats.interreduction_products += products;
                    peak = peak.max(nonzeros + entries);
                    match row {
                        Swept::Columns(row) => kept.push(row),
                        Swept::Polynomial(polynomial) => reduced.push(polynomial),
                    }
                }
                if peak > limits.live_entries {
                    self.stats.interreduction_rows = 0;
                    self.stats.interreduction_products = 0;
                    self.stats.interreduction_team = 0;
                    return Err(Declined::Refused);
                }
                first += seeds.len();
            }
            if self.stats.interreduction_team > 0 {
                by_lead = Vec::new();
            }
        }
        for k in by_lead {
            let seed = std::mem::take(&mut rows[k]);
            let lead = seed[0].0 as usize;
            for &dead in &pivot_at[swept..lead] {
                if dead != NONE {
                    rows[dead as usize] = Vec::new();
                    if let Some(row) = lanes.get_mut(dead as usize) {
                        *row = None;
                    }
                }
            }
            swept = lead;
            let (mut out, products) = match &mut sweep {
                Sweep::Field(workspace) => workspace.reduce(&seed, |c| {
                    let k = pivot_at[c];
                    (c != lead && k != NONE).then(|| rows[k as usize].as_slice())
                }),
                Sweep::Lane(workspace) => workspace.reduce(&seed, |c| {
                    let k = pivot_at[c];
                    if c != lead && k != NONE {
                        lanes[k as usize].as_ref()
                    } else {
                        None
                    }
                }),
            };
            drop(seed);
            debug_assert_eq!(
                out[0],
                (lead as u32, F::one()),
                "a seed keeps its monic lead"
            );
            self.stats.interreduction_products += products;
            // The fixed rows plus the reduced row, as the polynomial route's tails-only sweep counts.
            peak = peak.max(nonzeros + out.len());
            if peak > limits.live_entries {
                self.stats.interreduction_rows = 0;
                self.stats.interreduction_products = 0;
                return Err(Declined::Refused);
            }
            if as_columns {
                out.shrink_to_fit();
                kept.push(out);
            } else {
                reduced.push(MultivariatePolynomial::from_distinct_terms(
                    out.into_iter().map(|(c, v)| (columns[c as usize], v)),
                ));
            }
        }
        drop(stage);
        let report = MatrixInterreductionReport {
            rows: rows.len(),
            columns: ncols,
            nonzeros,
            peak_nonzeros: peak,
            peak_entry_capacity: nonzeros + ncols,
            elements,
        };
        let reduced = if as_columns {
            Output::Columns(ColumnBasis::from_rows(order, columns, kept))
        } else {
            Output::Polynomials(reduced)
        };
        Ok((reduced, report))
    }
}

#[cfg(test)]
mod tests {
    use super::{chosen_lane, minimal, sweep_lane};
    use crate::{
        fields::{
            BabyBear, KoalaBear, Mersenne31, PrimeFieldElement32, PrimeFieldElement64,
            Zp2147483647, Zp31, Zp32003,
        },
        grobner::{
            benchmark_systems::{cyclic, dense_blocks, eco, katsura, noon, reimer},
            sigf4::{sig_f4_columns_reported, sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        linalg::lane::{Lane, MAX_LANE_PRIME},
        poly::MonomialOrder,
        FiniteField, Monomial, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    type F7681 = PrimeFieldElement32<7681>;
    type FMax = PrimeFieldElement32<MAX_LANE_PRIME>;
    type F7 = PrimeFieldElement32<7>;

    /// The interreduction's counters, which the lane must leave as the field sweep has them.
    fn counters(s: &SigF4Statistics) -> [usize; 8] {
        [
            usize::from(s.interreduction_in_columns),
            s.interreduction_rows,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            s.interreduction_peak_nonzeros,
            s.interreduction_products as usize,
            s.coefficient_products as usize,
            s.reduced_basis_elements,
        ]
    }

    /// #1571: `system`'s basis and counters with the interreduction lane on equal those with it
    /// off, as polynomials and as columns, at one worker and on the parallel cascade.
    fn lane_agrees<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for (workers, parallel_cascade) in [(1, false), (3, true)] {
            let options = |interreduction_lane| SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    interreduction_lane,
                    ..(SigF4Options::default()).tuning
                },
                workers,
                parallel_cascade,
                ..SigF4Options::default()
            };
            let (field, field_stats) = sig_f4_reported(system, GREVLEX, &options(false));
            let (lane, lane_stats) = sig_f4_reported(system, GREVLEX, &options(true));
            assert_eq!(lane.unwrap(), field.unwrap(), "{workers} workers");
            assert!(field_stats.interreduction_in_columns);
            assert_eq!(counters(&lane_stats), counters(&field_stats));
            let (field, _) = sig_f4_columns_reported(system, GREVLEX, &options(false));
            let (lane, _) = sig_f4_columns_reported(system, GREVLEX, &options(true));
            assert_eq!(
                lane.unwrap().into_polynomials(),
                field.unwrap().into_polynomials()
            );
        }
    }

    /// #1571: the lane keeps every basis and counter over the 31-bit primes, on small siblings of
    /// the kernel rows: Katsura, Eco, dense quadratics, and Cyclic, Noon and Reimer.
    #[test]
    fn test_interreduction_lane_keeps_the_basis_and_counters() {
        assert!(!SigF4Options::default().interreduction_lane);
        lane_agrees(&katsura::<7, Mersenne31>());
        lane_agrees(&katsura::<6, BabyBear>());
        lane_agrees(&eco::<8, Mersenne31>());
        lane_agrees(&eco::<7, KoalaBear>());
        lane_agrees(&cyclic::<5, Mersenne31>());
        lane_agrees(&noon::<5, BabyBear>());
        lane_agrees(&reimer::<4, Mersenne31>());
        lane_agrees(&katsura::<6, Zp2147483647>());
        for seed in 0..3 {
            lane_agrees(&dense_blocks::<6, Mersenne31>(&[6], seed));
            lane_agrees(&dense_blocks::<7, BabyBear>(&[7], seed));
            lane_agrees(&dense_blocks::<7, Zp2147483647>(&[4, 3], seed));
        }
    }

    /// #1571, #1840: fields with neither narrow lane, the 64-bit primes, ignore the switch.
    #[test]
    fn test_interreduction_lane_is_ignored_outside_its_range() {
        type Goldilocks = PrimeFieldElement64<18446744069414584321>;
        assert!(sweep_lane::<Goldilocks>(1, 1, 0).is_none());
        lane_agrees(&katsura::<6, Goldilocks>());
    }

    #[test]
    fn the_small_sweep_gate_counts_entries_per_column_before_packing() {
        assert_eq!(
            SigF4Options::default().interreduction_lane_min_column_entries,
            0
        );
        assert!(sweep_lane::<Zp32003>(1535, 3, 512).is_none());
        assert!(sweep_lane::<Zp32003>(1536, 3, 512).is_some());
        assert!(sweep_lane::<Zp32003>(1, 2, usize::MAX).is_none());
        assert!(sweep_lane::<Zp32003>(0, 0, 1).is_none());
        assert!(sweep_lane::<Zp32003>(1, 2, 0).is_some());
        assert!(sweep_lane::<BabyBear>(1, 2, usize::MAX).is_some());
    }

    /// #2459: the occupancy rule's table. Alone, it takes either lane for a matrix at least half
    /// full and neither below; a field with no narrow lane never has one. The measured shapes:
    /// dense MQ-11 (59% full) is in; Katsura-12 (46%), Chandrasekhar-H 13 (9%), Eco-13 (5%) and
    /// Noon-10 (2.5%) are out. `interreduction_lane` keeps its own gate, which the 31-bit lane
    /// does not read: the way BabyBear Noon took the lane in M45's read at the gate of 512.
    #[test]
    fn test_the_occupancy_rule_gates_both_lanes() {
        use crate::grobner::sigf4::SignatureTuning;
        type Goldilocks = PrimeFieldElement64<18446744069414584321>;
        assert_eq!(SignatureTuning::INTERREDUCTION_LANE_MIN_FILL_PERCENT, 50);
        assert!(SignatureTuning::default().interreduction_lane_by_occupancy);
        let off = SignatureTuning {
            interreduction_lane_by_occupancy: false,
            ..SignatureTuning::default()
        };
        assert!(!off.interreduction_lane);
        let rule = SignatureTuning {
            interreduction_lane_by_occupancy: true,
            ..off
        };
        let gated = SignatureTuning {
            interreduction_lane: true,
            interreduction_lane_min_column_entries: 512,
            ..off
        };
        // (nonzeros, rows, columns, at least half full)
        let shapes = [
            (499, 10, 100, false),
            (500, 10, 100, true),
            (1_267_761, 767, 2815, true),
            (1_492_182, 1050, 3098, false),
            (11_684_789, 8191, 16383, false),
            (1_880_599, 5141, 7189, false),
            (17_387_272, 10273, 67235, false),
        ];
        for (nonzeros, rows, columns, full) in shapes {
            assert!(chosen_lane::<Zp32003>(&off, nonzeros, rows, columns).is_none());
            assert!(chosen_lane::<BabyBear>(&off, nonzeros, rows, columns).is_none());
            let small = chosen_lane::<Zp32003>(&rule, nonzeros, rows, columns)
                .map(|lane| lane.cell_bytes());
            let wide = chosen_lane::<BabyBear>(&rule, nonzeros, rows, columns)
                .map(|lane| lane.cell_bytes());
            assert_eq!(small, full.then_some(4), "{nonzeros}");
            assert_eq!(wide, full.then_some(8), "{nonzeros}");
            assert!(chosen_lane::<Goldilocks>(&rule, nonzeros, rows, columns).is_none());
        }
        // Noon-10's matrix holds 258 nonzeros a column: under #1949's gate of 512 the small lane
        // stays out and the 31-bit lane does not.
        assert!(chosen_lane::<Zp32003>(&gated, 17_387_272, 10273, 67235).is_none());
        assert!(chosen_lane::<BabyBear>(&gated, 17_387_272, 10273, 67235).is_some());
        assert!(chosen_lane::<BabyBear>(&rule, 0, 0, 0).is_none());
    }

    /// #2459: under the occupancy rule the basis and every counter are the field sweep's, on
    /// sparse matrices (Katsura, Noon) and on the full ones of dense blocks.
    #[test]
    fn test_the_occupancy_rule_keeps_the_basis_and_counters() {
        fn agrees<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
            let options = |interreduction_lane_by_occupancy| SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    interreduction_lane_by_occupancy,
                    ..(SigF4Options::default()).tuning
                },
                ..SigF4Options::default()
            };
            let (field, field_stats) = sig_f4_reported(system, GREVLEX, &options(false));
            let (rule, rule_stats) = sig_f4_reported(system, GREVLEX, &options(true));
            assert_eq!(rule.unwrap(), field.unwrap());
            assert_eq!(counters(&rule_stats), counters(&field_stats));
        }
        agrees(&katsura::<6, BabyBear>());
        agrees(&noon::<5, BabyBear>());
        agrees(&katsura::<6, Zp32003>());
        agrees(&dense_blocks::<7, BabyBear>(&[7], 1));
        agrees(&dense_blocks::<7, Zp32003>(&[7], 1));
    }

    /// #1840: the sweep takes the small lane at primes up to `MAX_LANE_PRIME` (`u32` cells, 4
    /// bytes) and the 31-bit lane (`u64` cells) above it.
    #[test]
    fn test_interreduction_lane_takes_the_small_lane_at_small_primes() {
        fn small<F: FiniteField>() -> Option<(u64, usize)> {
            sweep_lane::<F>(1, 1, 0).map(|lane: Lane<F>| (lane.modulus(), lane.cell_bytes()))
        }
        assert_eq!(small::<Zp31>(), Some((31, 4)));
        assert_eq!(small::<F7681>(), Some((7681, 4)));
        assert_eq!(small::<Zp32003>(), Some((32003, 4)));
        assert_eq!(small::<FMax>(), Some((u64::from(MAX_LANE_PRIME), 4)));
        assert_eq!(small::<F7>(), Some((7, 4)));
        assert_eq!(small::<Mersenne31>(), Some(((1 << 31) - 1, 8)));
        assert_eq!(small::<Zp2147483647>(), Some(((1 << 31) - 1, 8)));
    }

    /// #1840: the small lane keeps every basis and counter at GF(7), GF(31), GF(7681), GF(32003)
    /// and the largest lane prime, at one worker and on the team. GF(7) and GF(31) never need
    /// the lane's conditional subtract; GF(7681) needs it from 73 columns; GF(32003) and the
    /// largest prime always do. The dense blocks fill every cell of their rows.
    #[test]
    fn test_interreduction_small_lane_keeps_the_basis_and_counters() {
        lane_agrees(&katsura::<6, Zp31>());
        lane_agrees(&katsura::<6, Zp32003>());
        lane_agrees(&katsura::<6, F7681>());
        lane_agrees(&katsura::<5, F7>());
        lane_agrees(&eco::<7, Zp32003>());
        lane_agrees(&eco::<7, FMax>());
        lane_agrees(&cyclic::<5, Zp32003>());
        lane_agrees(&noon::<5, Zp31>());
        lane_agrees(&reimer::<4, F7681>());
        for seed in 0..3 {
            lane_agrees(&dense_blocks::<6, Zp31>(&[6], seed));
            lane_agrees(&dense_blocks::<7, Zp32003>(&[7], seed));
            lane_agrees(&dense_blocks::<6, F7681>(&[6], seed));
            lane_agrees(&dense_blocks::<6, FMax>(&[4, 2], seed));
        }
    }

    /// #1655: `system`'s basis and every work counter with the sweep on the team equal the serial
    /// sweep's at 1, 2, 4 and 8 workers, as polynomials and as columns, in the field and in the
    /// lane; the team is used above one worker, and only there.
    fn team_agrees<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        let options = |workers, interreduction_team, interreduction_lane| SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                interreduction_team,
                interreduction_lane,
                ..(SigF4Options::default()).tuning
            },
            workers,
            parallel_cascade: workers > 1,
            ..SigF4Options::default()
        };
        for lane in [false, true] {
            let (serial, serial_stats) = sig_f4_reported(system, GREVLEX, &options(1, false, lane));
            let serial = serial.unwrap();
            assert!(serial_stats.interreduction_in_columns);
            assert_eq!(serial_stats.interreduction_team, 0);
            for workers in [1, 2, 4, 8] {
                let (off, off_stats) =
                    sig_f4_reported(system, GREVLEX, &options(workers, false, lane));
                let (on, on_stats) =
                    sig_f4_reported(system, GREVLEX, &options(workers, true, lane));
                assert_eq!(off.unwrap(), serial, "off, {workers} workers");
                assert_eq!(on.unwrap(), serial, "on, {workers} workers");
                assert_eq!(counters(&off_stats), counters(&serial_stats));
                assert_eq!(counters(&on_stats), counters(&serial_stats));
                assert_eq!(off_stats.interreduction_team, 0);
                let team = if workers > 1 {
                    workers.min(serial_stats.reduced_basis_elements)
                } else {
                    0
                };
                assert_eq!(on_stats.interreduction_team, team, "{workers} workers");
                let (columns, _) =
                    sig_f4_columns_reported(system, GREVLEX, &options(workers, true, lane));
                assert_eq!(columns.unwrap().into_polynomials(), serial);
            }
        }
    }

    /// #1655: the team sweep keeps every basis and counter on small siblings of the kernel rows
    /// (Katsura, Eco, dense quadratics, Noon) at 2^31 - 1, BabyBear, KoalaBear and 2^64 - 59.
    #[test]
    fn test_interreduction_team_keeps_the_basis_and_counters() {
        type P64 = PrimeFieldElement64<18446744073709551557>;
        team_agrees(&katsura::<7, Zp2147483647>());
        team_agrees(&katsura::<6, BabyBear>());
        team_agrees(&katsura::<6, KoalaBear>());
        team_agrees(&katsura::<6, P64>());
        team_agrees(&eco::<8, Zp2147483647>());
        team_agrees(&eco::<7, BabyBear>());
        team_agrees(&eco::<7, KoalaBear>());
        team_agrees(&eco::<7, P64>());
        team_agrees(&noon::<5, Zp2147483647>());
        team_agrees(&noon::<5, BabyBear>());
        team_agrees(&noon::<4, KoalaBear>());
        team_agrees(&noon::<4, P64>());
        // #1840: the small lane.
        team_agrees(&katsura::<6, Zp32003>());
        team_agrees(&eco::<7, Zp31>());
        team_agrees(&noon::<4, F7681>());
        for seed in 0..2 {
            team_agrees(&dense_blocks::<7, Zp32003>(&[7], seed));
            team_agrees(&dense_blocks::<7, Zp2147483647>(&[7], seed));
            team_agrees(&dense_blocks::<7, BabyBear>(&[7], seed));
            team_agrees(&dense_blocks::<6, KoalaBear>(&[6], seed));
            team_agrees(&dense_blocks::<6, P64>(&[6], seed));
        }
    }

    /// #1655: the team sweep is on by default, and a default run above one worker sweeps on the
    /// team while a one-worker run does not.
    #[test]
    fn test_interreduction_team_is_on_by_default() {
        assert!(SigF4Options::default().interreduction_team);
        assert!(SigF4Options::checked().interreduction_team);
        let system = katsura::<6, Zp2147483647>();
        let run = |workers| {
            let options = SigF4Options {
                workers,
                parallel_cascade: workers > 1,
                ..SigF4Options::default()
            };
            sig_f4_reported(&system, GREVLEX, &options)
                .1
                .interreduction_team
        };
        assert_eq!(run(1), 0);
        assert!(run(4) > 1);
    }

    /// #1655: a budget the sweep exceeds refuses the team sweep as it refuses the serial one, and
    /// the fallback returns the same basis with the matrix counters at zero.
    #[test]
    fn test_interreduction_team_is_refused_as_the_serial_sweep_is() {
        let system = katsura::<6, Zp2147483647>();
        let (full, full_stats) = sig_f4_reported(&system, GREVLEX, &SigF4Options::default());
        let full = full.unwrap();
        let mut refused = 0;
        for budget in [
            full_stats.interreduction_nonzeros + 1,
            full_stats.interreduction_peak_nonzeros - 1,
        ] {
            let options = |workers, interreduction_team| SigF4Options {
                research: crate::grobner::sigf4::SignatureResearch {
                    interreduction_live_entries: Some(budget),
                    ..(SigF4Options::default()).research
                },
                tuning: crate::grobner::sigf4::SignatureTuning {
                    interreduction_team,
                    ..(SigF4Options::default()).tuning
                },
                workers,
                parallel_cascade: workers > 1,
                ..SigF4Options::default()
            };
            let (off, off_stats) = sig_f4_reported(&system, GREVLEX, &options(4, false));
            let (on, on_stats) = sig_f4_reported(&system, GREVLEX, &options(4, true));
            assert_eq!(off.unwrap(), full);
            assert_eq!(on.unwrap(), full);
            assert_eq!(counters(&on_stats), counters(&off_stats));
            refused += usize::from(!on_stats.interreduction_in_columns);
        }
        assert!(refused > 0, "no budget refused the sweep");
    }

    fn m(e: [u32; 3]) -> Monomial<3> {
        Monomial::new(&e)
    }

    /// The minimal selection keeps one element per minimal lead, the earliest on a tie.
    #[test]
    fn test_minimal_keeps_minimal_generators_of_the_lead_ideal() {
        let order = MonomialOrder::GradedReverseLexicographic;
        // x², y, x²y (divisible by y), y (a tie, later), x³ (divisible by x²), z.
        let leads = [
            m([2, 0, 0]),
            m([0, 1, 0]),
            m([2, 1, 0]),
            m([0, 1, 0]),
            m([3, 0, 0]),
            m([0, 0, 1]),
        ];
        let mut kept = minimal(&leads, order);
        kept.sort_unstable();
        assert_eq!(kept, [0, 1, 5]);
    }
}
