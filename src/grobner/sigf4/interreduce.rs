//! Final interreduction in the engine's own representation (#971, M33 candidate G2-2).
//!
//! The reduced Gröbner basis is unique, so each minimal element's reduced form is its lead plus the
//! normal form of its tail, whichever basis elements serve as reducers. That lets the closure take
//! its reducers from the engine's cached least-ratio search and intern through the run-wide
//! monomial table, and the tails-only sweep (#879) run in the engine's [`Workspace`], so the
//! signature basis is never materialized as polynomials. Only the reduced basis is.

use super::{divides, mask, Engine, View, Workspace, NONE};
use crate::{
    grobner::{
        column_basis::{ColumnBasis, Output},
        f4::interreduce::MatrixInterreductionReport,
    },
    linalg::lane::{LaneRow, LaneWorkspace},
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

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
        #[cfg(feature = "research-stage-census")]
        let census_clock = std::time::Instant::now();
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
        #[cfg(feature = "research-stage-census")]
        let mut census = crate::grobner::sigf4::stage_census::Interreduction {
            seeds: elements,
            seed_terms: nonzeros,
            ..Default::default()
        };
        #[cfg(feature = "research-stage-census")]
        let (mut census_round, mut census_round_end) = (
            crate::grobner::sigf4::stage_census::ClosureRound::default(),
            work.len(),
        );
        let mut next = 0;
        while next < work.len() {
            // #1638: a round ends where the columns its reducer rows brought begin.
            #[cfg(feature = "research-stage-census")]
            if next >= census_round_end {
                census.rounds.push(std::mem::take(&mut census_round));
                census_round_end = work.len();
            }
            let column = work[next];
            let lead = next as u32;
            next += 1;
            if seed_at.get(lead as usize).is_some_and(|&k| k != NONE) {
                continue;
            }
            #[cfg(feature = "research-stage-census")]
            {
                census_round.searched += 1;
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
            #[cfg(feature = "research-stage-census")]
            {
                census_round.reducers += 1;
                census_round.terms += handles.len();
            }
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
        #[cfg(feature = "research-stage-census")]
        let census_clock = {
            census.rounds.push(census_round);
            census.closure = census_clock.elapsed();
            std::time::Instant::now()
        };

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

        #[cfg(feature = "research-stage-census")]
        let census_clock = {
            census.columns = ncols;
            census.order = census_clock.elapsed();
            std::time::Instant::now()
        };
        // #1571: every row in the 31-bit lane, when the switch and the field allow it. A seed keeps
        // its field row too, as the sweep's input; a reducer's field row is dropped here.
        let lane = self
            .options
            .interreduction_lane
            .then(F::prime31_lane)
            .flatten();
        let mut lanes: Vec<Option<LaneRow>> = Vec::new();
        if let Some(lane) = &lane {
            lanes.reserve_exact(rows.len());
            for (k, row) in rows.iter_mut().enumerate() {
                lanes.push(Some(LaneRow::from_monic(lane, lane.kernel(), row)));
                if k >= elements {
                    *row = Vec::new();
                }
            }
        }

        #[cfg(feature = "research-stage-census")]
        {
            census.lane = census_clock.elapsed();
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
        for k in by_lead {
            #[cfg(feature = "research-stage-census")]
            let census_clock = std::time::Instant::now();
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
            #[cfg(feature = "research-stage-census")]
            let census_clock = {
                census.sweep += census_clock.elapsed();
                census.seed_products.push(products);
                std::time::Instant::now()
            };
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
            #[cfg(feature = "research-stage-census")]
            {
                census.build += census_clock.elapsed();
            }
        }
        #[cfg(feature = "research-stage-census")]
        {
            self.stats.stage_census.interreduction = Some(census);
        }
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
    use super::minimal;
    use crate::{
        fields::{BabyBear, KoalaBear, Mersenne31, PrimeFieldElement64, Zp2147483647, Zp32003},
        grobner::{
            benchmark_systems::{cyclic, dense_blocks, eco, katsura, noon, reimer},
            sigf4::{sig_f4_columns_reported, sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        poly::MonomialOrder,
        FiniteField, Monomial, MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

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
                workers,
                parallel_cascade,
                interreduction_lane,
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

    /// #1571: fields without the 31-bit lane ignore the switch.
    #[test]
    fn test_interreduction_lane_is_ignored_outside_its_range() {
        lane_agrees(&katsura::<6, Zp32003>());
        lane_agrees(&katsura::<6, PrimeFieldElement64<18446744069414584321>>());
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
