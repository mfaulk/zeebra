//! Learn/apply tracing, the apply half: replay a learned trace on another instance (#1190).
//!
//! A replay builds only the rows the learned run kept, in the learned order, and reads no critical
//! pair. It checks every pivot it computes against the learned one and stops at the first that
//! differs. It cannot see a row the learned run reduced to zero and that is nonzero here, so passing
//! those checks does **not** make the result a Gröbner basis. What does is the check of the finished
//! basis: [`randomized_output_check`], whose one-sided error is stated in the result, or the exact
//! certificate under [`F4Verification::certify`].
//!
//! What holds without either check is containment: every element is a combination of monomial
//! multiples of the generators, so it lies in their ideal.
//!
//! [`F4Verification::certify`]: crate::grobner::F4Verification::certify

use std::{
    cell::{Cell, OnceCell},
    collections::HashMap,
    time::Instant,
};

use crate::{
    grobner::{
        buchberger::{minimal_basis_for_interreduction, reduce_grobner_basis_until},
        f4::{
            certify,
            interreduce::{
                interreduce_by_matrix_with, MatrixInterreductionAborted, MatrixInterreductionMethod,
            },
            monte_carlo::atom,
            new_statistics, normalized_generators, observer,
            options::{F4Error, F4Options},
            statistics::F4Statistics,
            symbolic::MonicBasis,
            tracing::{self, F4Trace, RowFate},
        },
        probabilistic::{
            randomized_output_check, OutputCheckOutcome, ProbabilisticBasis,
            ProbabilisticGuarantee, ProbabilisticRoute, SeedSource,
        },
    },
    linalg::{sparse::SparseRow, DenseAccumulator},
    poly::{Monomial, MonomialOrder},
    FiniteField, KnownOrder, MultivariatePolynomial,
};

/// A basis element times a monomial, and the column its pivot was at when learned.
#[derive(Clone, Copy, Debug)]
struct Row<const N: usize> {
    multiplier: Monomial<N>,
    basis_index: usize,
    column: usize,
}

/// A learned round that added basis elements, without the rows that reduced to zero.
#[derive(Clone, Debug)]
struct Round<const N: usize> {
    basis_len: usize,
    columns: Vec<Monomial<N>>,
    /// Inverse of `columns`.
    index: HashMap<Monomial<N>, usize>,
    /// Pivots that needed no reduction: the reducers, and pair rows first at their own lead.
    ready: Vec<Row<N>>,
    /// Kept pair rows that needed reducing, in matrix order, with whether each was a new element.
    reduced: Vec<(Row<N>, bool)>,
}

/// What a conventional-F4 run kept, recorded by [`Self::learn`] and replayed by [`Self::apply`].
///
/// It holds monomials and positions and no coefficient, so it can be applied over another field.
#[derive(Clone, Debug)]
pub struct ReplayTrace<const N: usize> {
    order: MonomialOrder,
    options: F4Options,
    /// Leading monomials of the normalized generators.
    leads: Vec<Monomial<N>>,
    rounds: Vec<Round<N>>,
    work: LearnedWork,
}

/// What the learned run spent, under [`tracing`]'s reference elimination.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct LearnedWork {
    pub rounds: usize,
    /// Rounds that added no element, which a replay skips whole.
    pub barren_rounds: usize,
    /// Rows of every round, reducers included.
    pub rows: usize,
    pub zero_rows: usize,
    /// Forward coefficient products over all pair rows.
    pub forward_products: usize,
    /// Of those, products on rows that ended zero.
    pub zero_row_products: usize,
}

/// The randomized check of a replayed basis.
///
/// There is no unchecked mode: a replayed basis is returned only after this check accepts it, or
/// after the exact certificate does.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReplayCheck {
    pub seed: u64,
    /// See [`SeedSource`] for whom the bound holds against.
    pub seed_source: SeedSource,
    /// The check repeats until a wrong basis is accepted with probability at most `2^-bound_bits`.
    /// From 1 to [`Self::MAX_BOUND_BITS`].
    pub bound_bits: u32,
}

impl ReplayCheck {
    /// Above this, `2^-bound_bits` leaves the normal range of `f64`.
    pub const MAX_BOUND_BITS: u32 = 1000;

    /// A fixed seed, for a reproducible call, and 32 bits.
    pub fn new(seed: u64) -> Self {
        Self {
            seed,
            seed_source: SeedSource::Fixed,
            bound_bits: 32,
        }
    }

    /// A seed from the operating system, so the bound holds for every input.
    pub fn from_entropy() -> Self {
        use rand::RngCore;
        Self {
            seed_source: SeedSource::Entropy,
            ..Self::new(rand::rngs::OsRng.next_u64())
        }
    }

    /// Repetitions that bring `atom^repetitions` to `2^-bound_bits`.
    fn repetitions(&self, atom: f64) -> u32 {
        let target = 0.5_f64.powi(self.bound_bits as i32);
        let mut repetitions = 1;
        while atom.powi(repetitions) > target {
            repetitions += 1;
        }
        repetitions as u32
    }
}

/// What one replay did, up to where it finished or stopped.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ReplayStatistics {
    /// Rounds replayed. Barren rounds are never counted.
    pub rounds: usize,
    /// Rows built in those rounds. A reducer the kept rows never reach is not built.
    pub rows_built: usize,
    /// Coefficient products finding the kept rows' pivots, in [`LearnedWork`]'s unit.
    pub forward_products: usize,
    /// Coefficient products fully reducing the new elements. Full F4 pays this too.
    pub backward_products: usize,
    /// Coefficient products of the randomized check.
    pub check_products: u64,
}

/// Why a replay was abandoned for a full F4 run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum ReplayFallback {
    /// The call's order is not the learned one.
    Order,
    /// The call's pair, reduction or limit options are not the learned ones. The wall-clock limit
    /// is not compared.
    Options,
    /// The normalized generators are not as many as, or do not lead where, the learned ones did.
    Generators,
    /// A row has a term the learned round had no column for.
    Term { round: usize },
    /// A kept row vanished or its pivot moved.
    Pivot { round: usize },
    /// A live-entry limit or the wall-clock limit was reached.
    Budget,
    /// The replay finished and the randomized check proved its result wrong.
    CheckRejected,
    /// The replay finished and the exact certificate failed, for this reason.
    CertificateRejected(&'static str),
}

/// What [`ReplayTrace::apply`] returns. The two outcomes carry different types because they carry
/// different guarantees.
#[derive(Clone, Debug)]
pub enum ReplayOutcome<const N: usize, F: FiniteField> {
    /// The trace replayed and the result passed its check. Exact only if
    /// [`ProbabilisticGuarantee::is_exact`].
    Replayed(ProbabilisticBasis<N, F, ReplayStatistics>),
    /// The trace did not apply. `basis` is a full conventional-F4 run's: the exact reduced basis.
    FellBack {
        basis: Vec<MultivariatePolynomial<N, F>>,
        reason: ReplayFallback,
        /// The full run's statistics.
        statistics: Box<F4Statistics>,
        /// What the abandoned replay spent first.
        replay: ReplayStatistics,
    },
}

impl<const N: usize> ReplayTrace<N> {
    /// Run conventional F4 and keep its trace. The basis is the exact reduced basis.
    ///
    /// Recording runs a second, reference elimination of every batch, so this costs more than the F4
    /// run alone.
    ///
    /// # Errors
    /// As [`f4_observed`](super::f4_observed).
    pub fn learn<F: FiniteField>(
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        options: &F4Options,
    ) -> Result<(Vec<MultivariatePolynomial<N, F>>, Self), F4Error> {
        let (basis, trace) = tracing::learn(generators, order, options)?;
        let leads = normalized_generators(generators, order)
            .iter()
            .map(|p| p.leading_monomial(order))
            .collect();
        Ok((basis, Self::compile(&trace, leads, order, options)))
    }

    pub fn learned_work(&self) -> LearnedWork {
        self.work
    }

    fn compile(
        trace: &F4Trace<N>,
        leads: Vec<Monomial<N>>,
        order: MonomialOrder,
        options: &F4Options,
    ) -> Self {
        let mut all_leads = leads.clone();
        let mut rounds = Vec::new();
        for learned in &trace.rounds {
            if learned.new_elements() == 0 {
                continue;
            }
            let index: HashMap<_, _> = learned
                .columns
                .iter()
                .enumerate()
                .map(|(column, monomial)| (*monomial, column))
                .collect();
            let (mut ready, mut reduced) = (Vec::new(), Vec::new());
            for row in &learned.rows {
                let at = |column| Row {
                    multiplier: row.multiplier,
                    basis_index: row.basis_index,
                    column,
                };
                match row.fate {
                    RowFate::Zero => {}
                    RowFate::Pivot { column, new } if row.products > 0 => {
                        reduced.push((at(column), new));
                    }
                    // Unreduced, so the pivot is the row's own lead.
                    RowFate::Reducer | RowFate::Pivot { .. } => {
                        ready.push(at(index[&(row.multiplier * all_leads[row.basis_index])]));
                    }
                }
            }
            // The engine appends a round's elements by descending lead, which is ascending column.
            let mut new: Vec<usize> = reduced
                .iter()
                .filter(|(_, new)| *new)
                .map(|(row, _)| row.column)
                .collect();
            new.sort_unstable();
            all_leads.extend(new.iter().map(|&column| learned.columns[column]));
            rounds.push(Round {
                basis_len: learned.basis_len,
                columns: learned.columns.clone(),
                index,
                ready,
                reduced,
            });
        }
        Self {
            order,
            options: options.clone(),
            leads,
            work: LearnedWork {
                rounds: trace.rounds.len(),
                barren_rounds: trace.rounds.len() - rounds.len(),
                rows: trace.rounds.iter().map(|r| r.rows.len()).sum(),
                zero_rows: trace.zero_rows(),
                forward_products: trace.products(),
                zero_row_products: trace.zero_row_products(),
            },
            rounds,
        }
    }

    /// The reduced Gröbner basis of `generators`, by replaying this trace if it applies and by full
    /// conventional F4 if it does not.
    ///
    /// [`ReplayOutcome::FellBack`] is exact. [`ReplayOutcome::Replayed`] holds a basis whose every element is in
    /// the ideal and which is the reduced Gröbner basis unless the randomized check failed to reject
    /// a wrong one, which has probability at most `guarantee.wrong_output_bound()`, itself at most
    /// `2^-check.bound_bits`. The probability is over the check's seed alone, whatever the trace
    /// skipped. With [`F4Verification::certify`] the exact certificate runs in place of the
    /// randomized check, and a `Replayed` basis is then exact.
    ///
    /// [`F4Limits::max_wall_time`] covers the replay and the fallback together; as in F4, it does
    /// not cover checking the result.
    ///
    /// ```
    /// use zeebra::{fields::Zp2147483647, grobner::{f4, ReplayOutcome, F4Options, ReplayCheck, ReplayTrace},
    ///     MonomialOrder, MultivariatePolynomial};
    ///
    /// let parse = |system: [&str; 3]| -> Vec<MultivariatePolynomial<3, Zp2147483647>> {
    ///     system.iter().map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap()).collect()
    /// };
    /// let (order, options) = (MonomialOrder::GradedReverseLexicographic, F4Options::default());
    /// let first = parse(["x^2 + 5*y*z - 1", "y^2 + 7*x*z - 2", "z^2 + 9*x*y - 3"]);
    /// let (_, trace) = ReplayTrace::learn(&first, order, &options).unwrap();
    ///
    /// let second = parse(["x^2 + 5*y*z - 11", "y^2 + 7*x*z - 12", "z^2 + 9*x*y - 13"]);
    /// match trace.apply(&second, order, &options, ReplayCheck::from_entropy()).unwrap() {
    ///     ReplayOutcome::Replayed(result) => {
    ///         assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(32));
    ///         assert_eq!(result.basis, f4(&second, order).unwrap());
    ///     }
    ///     ReplayOutcome::FellBack { reason, .. } => panic!("{reason:?}"),
    /// }
    /// ```
    ///
    /// # Errors
    /// [`F4Error::InvalidOptions`] if `check.bound_bits` is out of range or `options` carries
    /// `monte_carlo`. Otherwise as [`f4_observed`](super::f4_observed), from the fallback or from the
    /// certificate's time budget.
    ///
    /// [`F4Verification::certify`]: crate::grobner::F4Verification::certify
    /// [`F4Limits::max_wall_time`]: crate::grobner::F4Limits::max_wall_time
    pub fn apply<F: KnownOrder>(
        &self,
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        options: &F4Options,
        check: ReplayCheck,
    ) -> Result<ReplayOutcome<N, F>, F4Error> {
        if !(1..=ReplayCheck::MAX_BOUND_BITS).contains(&check.bound_bits) {
            return Err(F4Error::InvalidOptions {
                reason: "ReplayCheck::bound_bits must be from 1 to 1000",
            });
        }
        if options.verification.monte_carlo.is_some() {
            return Err(F4Error::InvalidOptions {
                reason: "a replay does not take monte_carlo",
            });
        }
        let started = Instant::now();
        let mut replay = ReplayStatistics::default();
        let reason = match self.replay(generators, order, options, started, &mut replay) {
            Err(reason) => reason,
            Ok(basis) => match verify(generators, &basis, order, options, check, &mut replay)? {
                Ok(guarantee) => {
                    return Ok(ReplayOutcome::Replayed(ProbabilisticBasis {
                        basis,
                        guarantee,
                        statistics: replay,
                    }))
                }
                Err(reason) => reason,
            },
        };
        let mut remaining = options.clone();
        if let Some(budget) = remaining.limits.max_wall_time.as_mut() {
            *budget = budget.saturating_sub(started.elapsed());
        }
        let mut statistics = new_statistics::<F>();
        let basis = super::f4_into(
            generators,
            order,
            &remaining,
            &mut observer::Ignore,
            &mut statistics,
        )?;
        Ok(ReplayOutcome::FellBack {
            basis,
            reason,
            statistics: Box::new(statistics),
            replay,
        })
    }

    /// The replay with no check of its result: in the ideal and interreduced, and a Gröbner basis
    /// only if every row skipped would have reduced to zero. Never returned to a caller unchecked.
    fn replay<F: FiniteField>(
        &self,
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        options: &F4Options,
        started: Instant,
        statistics: &mut ReplayStatistics,
    ) -> Result<Vec<MultivariatePolynomial<N, F>>, ReplayFallback> {
        if order != self.order {
            return Err(ReplayFallback::Order);
        }
        let mut limits = options.limits;
        limits.max_wall_time = self.options.limits.max_wall_time;
        if options.pairs != self.options.pairs
            || options.reduction != self.options.reduction
            || limits != self.options.limits
        {
            return Err(ReplayFallback::Options);
        }
        let out_of_time = || {
            options
                .limits
                .max_wall_time
                .is_some_and(|budget| started.elapsed() >= budget)
        };
        let mut basis = normalized_generators(generators, order);
        if basis
            .iter()
            .map(|p| p.leading_monomial(order))
            .ne(self.leads.iter().copied())
        {
            return Err(ReplayFallback::Generators);
        }
        let mut monic = MonicBasis::new(&basis, order);
        let allowance = options.live_entry_allowance::<F>();
        for (index, round) in self.rounds.iter().enumerate() {
            if out_of_time() {
                return Err(ReplayFallback::Budget);
            }
            debug_assert_eq!(round.basis_len, monic.len());
            for element in round.replay(index, &monic, allowance, statistics)? {
                monic.push(&element, order);
                basis.push(element);
            }
            statistics.rounds += 1;
        }
        drop(monic);
        interreduced(basis, order, options, out_of_time)
    }
}

impl<const N: usize> Round<N> {
    /// This round's new elements, by descending lead.
    fn replay<F: FiniteField>(
        &self,
        round: usize,
        monic: &MonicBasis<N, F>,
        allowance: usize,
        statistics: &mut ReplayStatistics,
    ) -> Result<Vec<MultivariatePolynomial<N, F>>, ReplayFallback> {
        let width = self.columns.len();
        let unknown_term = Cell::new(false);
        let built = Cell::new(0usize);
        let live = Cell::new(0usize);
        let build = |row: &Row<N>| -> Option<SparseRow<F>> {
            let entries: Option<Vec<(usize, F)>> = monic
                .shifted_terms(row.basis_index, &row.multiplier)
                .map(|(monomial, c)| self.index.get(&monomial).map(|&column| (column, c)))
                .collect();
            built.set(built.get() + 1);
            if entries.is_none() {
                unknown_term.set(true);
            }
            let entries = entries?;
            live.set(live.get() + entries.len());
            // Terms and columns both descend, so the row is sorted.
            Some(SparseRow::from_sorted_unchecked(entries))
        };

        let mut ready: Vec<Option<&Row<N>>> = vec![None; width];
        for row in &self.ready {
            ready[row.column] = Some(row);
        }
        // Filled on first use, so a reducer only zero rows needed is never built.
        let mut pivots: Vec<OnceCell<Option<SparseRow<F>>>> = vec![OnceCell::new(); width];
        fn pivot<'a, const N: usize, F: FiniteField>(
            pivots: &'a [OnceCell<Option<SparseRow<F>>>],
            ready: &[Option<&Row<N>>],
            build: &impl Fn(&Row<N>) -> Option<SparseRow<F>>,
            column: usize,
        ) -> Option<&'a SparseRow<F>> {
            match ready[column] {
                Some(row) => pivots[column].get_or_init(|| build(row)).as_ref(),
                None => pivots[column].get()?.as_ref(),
            }
        }

        let fits = || match (unknown_term.get(), live.get() > allowance) {
            (true, _) => Err(ReplayFallback::Term { round }),
            (_, true) => Err(ReplayFallback::Budget),
            _ => Ok(()),
        };
        let mut accumulator = DenseAccumulator::<F>::new(width);
        for (row, _) in &self.reduced {
            let Some(entries) = build(row) else {
                return Err(ReplayFallback::Term { round });
            };
            live.set(live.get() - entries.nonzeros());
            accumulator.load(&entries);
            loop {
                let Some(column) = accumulator.leading_column() else {
                    return Err(ReplayFallback::Pivot { round });
                };
                let Some(pivot_row) = pivot(&pivots, &ready, &build, column) else {
                    fits()?;
                    if column != row.column {
                        return Err(ReplayFallback::Pivot { round });
                    }
                    break;
                };
                let factor = accumulator.leading_coefficient().expect("nonzero row");
                statistics.forward_products += pivot_row.nonzeros();
                accumulator.subtract_scaled(pivot_row, factor);
            }
            fits()?;
            accumulator.normalize();
            let reduced = accumulator.take();
            live.set(live.get() + reduced.nonzeros());
            pivots[row.column] = OnceCell::from(Some(reduced));
        }

        // Full reduction, as the engine reduces its candidates: the next rounds' supports depend on
        // it. Smallest lead first, so each element is subtracted in its final form.
        let mut new: Vec<usize> = self
            .reduced
            .iter()
            .filter(|(_, new)| *new)
            .map(|(row, _)| row.column)
            .collect();
        new.sort_unstable();
        for &target in new.iter().rev() {
            let row = pivots[target].take().flatten().expect("a pivot just set");
            live.set(live.get() - row.nonzeros());
            accumulator.load(&row);
            let (_, products) = accumulator.sweep(|column| pivot(&pivots, &ready, &build, column));
            statistics.backward_products += products;
            let reduced = accumulator.take();
            live.set(live.get() + reduced.nonzeros());
            fits()?;
            pivots[target] = OnceCell::from(Some(reduced));
        }
        statistics.rows_built += built.get();
        Ok(new
            .iter()
            .map(|&column| {
                let row = pivots[column].get().and_then(Option::as_ref);
                let terms: Vec<(Monomial<N>, F)> = row
                    .expect("a pivot just set")
                    .entries()
                    .iter()
                    .map(|(column, c)| (self.columns[*column], *c))
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect())
    }
}

/// The final interreduction, by the route the options name and with the engine's fallback.
fn interreduced<const N: usize, F: FiniteField>(
    basis: Vec<MultivariatePolynomial<N, F>>,
    order: MonomialOrder,
    options: &F4Options,
    should_stop: impl Fn() -> bool,
) -> Result<Vec<MultivariatePolynomial<N, F>>, ReplayFallback> {
    let basis = if options.reduction.interreduction.builds_a_matrix(order) {
        let method = if options.reduction.tail_only_interreduction {
            MatrixInterreductionMethod::TailsOnly
        } else {
            MatrixInterreductionMethod::FullEchelon
        };
        match interreduce_by_matrix_with(
            minimal_basis_for_interreduction(basis, order),
            order,
            options.limits.max_matrix_rows,
            options.limits.max_matrix_columns,
            options.live_entry_allowance::<F>(),
            method,
            &should_stop,
        ) {
            Ok((reduced, _)) => return Ok(reduced),
            Err(MatrixInterreductionAborted::Refused(_, minimal, _)) => minimal,
            Err(MatrixInterreductionAborted::Stopped(_)) => return Err(ReplayFallback::Budget),
        }
    } else {
        basis
    };
    reduce_grobner_basis_until(basis, order, &should_stop).map_err(|_| ReplayFallback::Budget)
}

/// Check a replayed basis: the guarantee it earned, or why it is wrong.
fn verify<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    check: ReplayCheck,
    statistics: &mut ReplayStatistics,
) -> Result<Result<ProbabilisticGuarantee, ReplayFallback>, F4Error> {
    let atom = atom::<F>();
    let certified = options.verification.certify;
    let output_check = if certified {
        let workers = options
            .parallel
            .forward
            .max_workers()
            .max(options.parallel.symbolic.workers());
        // `certify_f4_output` assumes the basis lies in the ideal, which holds here by derivation.
        let report = match options.verification.max_certify_time {
            None => certify::certify_f4_output_with_workers(generators, basis, order, workers),
            Some(budget) => {
                certify::certify_f4_output_within(generators, basis, order, workers, budget)
                    .map_err(|progress| F4Error::CertificationTimeBudgetExceeded { progress })?
            }
        };
        if let Some(reason) = report.first_failure() {
            return Ok(Err(ReplayFallback::CertificateRejected(reason)));
        }
        OutputCheckOutcome::NotRun
    } else {
        let repetitions = check.repetitions(atom);
        let report = randomized_output_check(generators, basis, order, check.seed, repetitions);
        statistics.check_products = report.products;
        if !report.accepted {
            return Ok(Err(ReplayFallback::CheckRejected));
        }
        OutputCheckOutcome::Accepted { repetitions }
    };
    Ok(Ok(ProbabilisticGuarantee {
        route: ProbabilisticRoute::TraceReplay,
        seed: check.seed,
        seed_source: check.seed_source,
        atom,
        // Passing every pivot check bounds nothing: the skipped rows were never looked at.
        run_bound: 1.0,
        failures: 0,
        output_check,
        certified,
    }))
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use rand::{rngs::StdRng, Rng, SeedableRng};

    use super::{ReplayCheck, ReplayFallback, ReplayOutcome, ReplayStatistics, ReplayTrace};
    use crate::{
        fields::{Zp13, Zp18446744069414584321 as Goldilocks, Zp2147483647, Zp541, Zp65537},
        grobner::{
            benchmark_systems::{cyclic, eco, katsura},
            f4::{f4, options::F4Options, tracing},
            probabilistic::{OutputCheckOutcome, ProbabilisticRoute, SeedSource},
            F4Error, F4Limits, F4Pairs, F4Verification, MonteCarloZeros,
        },
        poly::MonomialOrder,
        KnownOrder, Monomial, MultivariatePolynomial,
    };

    type P31 = Zp2147483647;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    const CHECK: ReplayCheck = ReplayCheck {
        seed: 11,
        seed_source: SeedSource::Fixed,
        bound_bits: 32,
    };

    fn parse<F: KnownOrder>(system: &[&str]) -> Vec<MultivariatePolynomial<3, F>> {
        system
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap())
            .collect()
    }

    /// The template's support with seeded nonzero coefficients.
    fn redrawn<const N: usize, F: KnownOrder>(
        template: &[MultivariatePolynomial<N, F>],
        seed: u64,
    ) -> Vec<MultivariatePolynomial<N, F>> {
        let mut rng = StdRng::seed_from_u64(seed);
        let prime = F::characteristic_limbs()[0];
        template
            .iter()
            .map(|p| {
                let mut monomials: Vec<_> = p.terms().keys().copied().collect();
                monomials.sort();
                let terms: Vec<_> = monomials
                    .into_iter()
                    .map(|m| (m, F::new(rng.gen_range(1..prime))))
                    .collect();
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    /// Apply, check the basis against full F4 whichever way it came, and say why it fell back.
    fn applied<const N: usize, F: KnownOrder>(
        trace: &ReplayTrace<N>,
        system: &[MultivariatePolynomial<N, F>],
    ) -> Result<ReplayStatistics, ReplayFallback> {
        let options = F4Options::conventional();
        let expected = f4(system, GREVLEX).unwrap();
        match trace.apply(system, GREVLEX, &options, CHECK).unwrap() {
            ReplayOutcome::Replayed(result) => {
                assert_eq!(result.basis, expected);
                assert_eq!(result.guarantee.route, ProbabilisticRoute::TraceReplay);
                assert!(!result.guarantee.is_exact());
                assert!(result.guarantee.wrong_output_bound() <= 0.5_f64.powi(32));
                Ok(result.statistics)
            }
            ReplayOutcome::FellBack { basis, reason, .. } => {
                assert_eq!(basis, expected);
                Err(reason)
            }
        }
    }

    fn learn<const N: usize, F: KnownOrder>(
        system: &[MultivariatePolynomial<N, F>],
    ) -> ReplayTrace<N> {
        let (basis, trace) =
            ReplayTrace::learn(system, GREVLEX, &F4Options::conventional()).unwrap();
        assert_eq!(basis, f4(system, GREVLEX).unwrap());
        trace
    }

    /// Same-shaped instances replay to full F4's basis, with the learned kept-row products exactly.
    #[test]
    fn test_same_shaped_instances_replay_to_the_f4_basis() {
        fn family<const N: usize, F: KnownOrder>(template: Vec<MultivariatePolynomial<N, F>>) {
            let trace = learn(&redrawn(&template, 0));
            let work = trace.learned_work();
            for seed in 0..4 {
                let spent = applied(&trace, &redrawn(&template, seed)).unwrap();
                // Below the kept rows' products by what the barren rounds kept.
                assert!(spent.forward_products <= work.forward_products - work.zero_row_products);
                assert_eq!(spent.rounds, work.rounds - work.barren_rounds);
                assert!(spent.rows_built <= work.rows - work.zero_rows);
                assert!(spent.check_products > 0);
            }
        }
        family(katsura::<5, P31>());
        family(katsura::<6, P31>());
        family(eco::<7, P31>());
        family(cyclic::<5, P31>());
        family(katsura::<5, Goldilocks>());
    }

    /// A trace holds no coefficient, so one learned at a prime applies at another.
    #[test]
    fn test_a_trace_applies_over_another_field() {
        let trace = learn(&redrawn(&katsura::<5, P31>(), 1));
        assert!(applied(&trace, &redrawn(&katsura::<5, Goldilocks>(), 2)).is_ok());
    }

    /// At small primes pivots vanish by accident. The basis is full F4's on every instance, whether
    /// the trace replayed or not, and both happen.
    #[test]
    fn test_small_prime_divergences_fall_back() {
        fn outcomes<F: KnownOrder>(seeds: u64) -> (usize, usize) {
            // Every monomial of degree at most 2 in four variables, five times over.
            let mut monomials = Vec::new();
            for i in 0..4 {
                monomials.push((i, None));
                monomials.extend((i..4).map(|j| (i, Some(j))));
            }
            let quadric: Vec<_> = monomials
                .into_iter()
                .map(|(i, j)| {
                    let mut e = [0u32; 4];
                    e[i] += 1;
                    if let Some(j) = j {
                        e[j] += 1;
                    }
                    (Monomial::<4>::new(&e), F::ONE)
                })
                .collect();
            let template = vec![MultivariatePolynomial::new(&quadric); 5];
            let trace = learn(&redrawn(&template, 0));
            let replayed = (1..=seeds)
                .map(|seed| applied(&trace, &redrawn(&template, seed)))
                .inspect(|outcome| {
                    assert!(
                        matches!(outcome, Ok(_) | Err(ReplayFallback::Pivot { .. })),
                        "{outcome:?}"
                    );
                })
                .filter(Result::is_ok)
                .count();
            (replayed, seeds as usize - replayed)
        }
        let (replayed, fell_back) = outcomes::<Zp541>(60);
        assert!(replayed > 0 && fell_back > 0, "{replayed}, {fell_back}");
        let (replayed, fell_back) = outcomes::<Zp13>(20);
        assert!(replayed + fell_back == 20 && fell_back > 0);
        assert_eq!(outcomes::<Zp65537>(10), (10, 0));
    }

    /// `S(x^2 + a, xy + y) = (a + 1) y`: a new element in general, and zero at `a = -1`.
    #[test]
    fn test_a_vanished_pivot_falls_back() {
        let trace = learn(&parse::<P31>(&["x^2 + 1", "x*y + y"]));
        assert_eq!(
            applied(&trace, &parse::<P31>(&["x^2 - 1", "x*y + y"])),
            Err(ReplayFallback::Pivot { round: 0 })
        );
    }

    /// The adversarial case: learned where the row vanishes and applied where it does not. No
    /// pivot check can see it, the replay alone is wrong, and only the check of the result objects.
    #[test]
    fn test_a_nonzero_skipped_row_is_caught_by_the_output_check() {
        fn case<F: KnownOrder>() {
            let trace = learn(&parse::<F>(&["x^2 - 1", "x*y + y"]));
            assert_eq!(trace.learned_work().zero_rows, 1);
            let system = parse::<F>(&["x^2 + 1", "x*y + y"]);
            let options = F4Options::conventional();
            let silent = trace
                .replay(
                    &system,
                    GREVLEX,
                    &options,
                    Instant::now(),
                    &mut ReplayStatistics::default(),
                )
                .expect("the replay itself notices nothing");
            assert_ne!(silent, f4(&system, GREVLEX).unwrap());

            assert_eq!(applied(&trace, &system), Err(ReplayFallback::CheckRejected));
            let certify = F4Options {
                verification: F4Verification {
                    certify: true,
                    ..F4Verification::default()
                },
                ..options
            };
            let outcome = trace.apply(&system, GREVLEX, &certify, CHECK).unwrap();
            let ReplayOutcome::FellBack { basis, reason, .. } = outcome else {
                panic!("a wrong basis was certified");
            };
            assert!(matches!(reason, ReplayFallback::CertificateRejected(_)));
            assert_eq!(basis, f4(&system, GREVLEX).unwrap());
        }
        case::<P31>();
        case::<Goldilocks>();
        case::<Zp541>();
    }

    /// The same omission inside larger systems: drop each kept row from a trace in turn, as if the
    /// learned run had seen it vanish. The basis is right whatever happens to the replay.
    #[test]
    fn test_a_trace_missing_any_kept_row_never_returns_a_wrong_basis() {
        let system = redrawn(&katsura::<5, P31>(), 3);
        let trace = learn(&system);
        let mut rejected = 0;
        for round in 0..trace.rounds.len() {
            for row in 0..trace.rounds[round].reduced.len() {
                let mut short = trace.clone();
                short.rounds.truncate(round + 1);
                short.rounds[round].reduced.remove(row);
                let outcome = applied(&short, &system);
                rejected += usize::from(outcome == Err(ReplayFallback::CheckRejected));
            }
        }
        assert!(rejected > 0);
    }

    #[test]
    fn test_another_shape_order_or_options_falls_back() {
        let base = ["x^2 + 3*y*z - 1", "y^2 + 5*x*z - 2", "z^2 + 7*x*y - 3"];
        let system = parse::<P31>(&base);
        let trace = learn(&system);
        assert!(applied(&trace, &system).is_ok());
        // Fewer generators, another lead, and a term no learned column holds.
        assert_eq!(
            applied(&trace, &system[..2]),
            Err(ReplayFallback::Generators)
        );
        assert_eq!(
            applied(
                &trace,
                &parse::<P31>(&["x*y + 3*y*z - 1", base[1], base[2]])
            ),
            Err(ReplayFallback::Generators)
        );
        let sparse = learn(&parse::<P31>(&["x^2 + 1", "x*y + y"]));
        assert_eq!(
            applied(&sparse, &parse::<P31>(&["x^2 + z + 1", "x*y + y"])),
            Err(ReplayFallback::Term { round: 0 })
        );

        let options = F4Options::conventional();
        let fell_back =
            |order, options: &F4Options| match trace.apply(&system, order, options, CHECK).unwrap()
            {
                ReplayOutcome::FellBack { basis, reason, .. } => {
                    assert_eq!(basis, f4(&system, order).unwrap());
                    reason
                }
                ReplayOutcome::Replayed(_) => panic!("replayed"),
            };
        assert_eq!(
            fell_back(MonomialOrder::Lexicographic, &options),
            ReplayFallback::Order
        );
        let capped = F4Options {
            pairs: F4Pairs {
                max_pairs_per_batch: Some(2),
                ..F4Pairs::default()
            },
            ..options
        };
        assert_eq!(fell_back(GREVLEX, &capped), ReplayFallback::Options);
    }

    /// Learning under the unoptimized preset and other orders replays too.
    #[test]
    fn test_other_options_and_orders_replay_under_themselves() {
        let template = katsura::<4, P31>();
        for options in [F4Options::baseline(), F4Options::conventional()] {
            for order in [GREVLEX, MonomialOrder::Lexicographic] {
                let (_, trace) =
                    ReplayTrace::learn(&redrawn(&template, 0), order, &options).unwrap();
                let system = redrawn(&template, 1);
                let outcome = trace.apply(&system, order, &options, CHECK).unwrap();
                let basis = match outcome {
                    ReplayOutcome::Replayed(result) => result.basis,
                    ReplayOutcome::FellBack { basis, .. } => basis,
                };
                assert_eq!(basis, f4(&system, order).unwrap(), "{}", order.name());
            }
        }
    }

    #[test]
    fn test_a_certified_replay_is_exact() {
        let trace = learn(&redrawn(&katsura::<4, P31>(), 0));
        let system = redrawn(&katsura::<4, P31>(), 1);
        let options = F4Options {
            verification: F4Verification {
                certify: true,
                ..F4Verification::default()
            },
            ..F4Options::conventional()
        };
        let outcome = trace.apply(&system, GREVLEX, &options, CHECK).unwrap();
        let ReplayOutcome::Replayed(result) = outcome else {
            panic!("fell back");
        };
        assert!(result.guarantee.is_exact());
        assert_eq!(result.guarantee.output_check, OutputCheckOutcome::NotRun);
        assert_eq!(result.basis, f4(&system, GREVLEX).unwrap());
    }

    /// No unchecked mode, no Monte Carlo, and repetitions that follow the field.
    #[test]
    fn test_the_check_cannot_be_turned_off() {
        let system = katsura::<4, P31>();
        let trace = learn(&system);
        for bound_bits in [0, ReplayCheck::MAX_BOUND_BITS + 1] {
            let check = ReplayCheck {
                bound_bits,
                ..CHECK
            };
            assert!(matches!(
                trace.apply(&system, GREVLEX, &F4Options::conventional(), check),
                Err(F4Error::InvalidOptions { .. })
            ));
        }
        let screened = F4Options {
            verification: F4Verification {
                monte_carlo: Some(MonteCarloZeros::new(1)),
                ..F4Verification::default()
            },
            ..F4Options::conventional()
        };
        assert!(matches!(
            trace.apply(&system, GREVLEX, &screened, CHECK),
            Err(F4Error::InvalidOptions { .. })
        ));
        assert_eq!(CHECK.repetitions(1.0 / 541.0), 4);
        assert_eq!(CHECK.repetitions(1.0 / 2_147_483_647.0), 2);
        assert_eq!(CHECK.repetitions(0.5_f64.powi(64)), 1);
        assert_eq!(CHECK.repetitions(0.5), 32);
    }

    /// The clock covers replay and fallback together, so a spent budget is F4's own time error.
    #[test]
    fn test_a_spent_wall_budget_is_an_error_and_not_a_second_run() {
        let system = katsura::<6, P31>();
        let trace = learn(&system);
        let options = F4Options {
            limits: F4Limits {
                max_wall_time: Some(Duration::ZERO),
                ..F4Limits::default()
            },
            ..F4Options::conventional()
        };
        assert!(matches!(
            trace.apply(&system, GREVLEX, &options, CHECK),
            Err(F4Error::TimeBudgetExceeded { .. })
        ));
    }

    #[test]
    fn test_empty_and_unit_ideals() {
        let empty: Vec<MultivariatePolynomial<3, P31>> = Vec::new();
        assert!(applied(&learn(&empty), &empty).is_ok());
        let unit = parse::<P31>(&["x + 1", "x + 2"]);
        assert!(applied(&learn(&unit), &unit).is_ok());
    }

    /// The skipped share is real on a family where the zero rows carry the elimination.
    #[test]
    fn test_a_replay_spends_less_than_full_elimination_even_with_its_check() {
        let system = redrawn(&katsura::<8, P31>(), 0);
        let trace = learn(&system);
        let spent = applied(&trace, &redrawn(&katsura::<8, P31>(), 1)).unwrap();
        let full = trace.learned_work().forward_products + spent.backward_products;
        let apply =
            spent.forward_products + spent.backward_products + spent.check_products as usize;
        assert!(2 * apply < full, "{apply} against {full}");
        // `tracing` and this module read the same run.
        let (_, reference) = tracing::learn(&system, GREVLEX, &F4Options::conventional()).unwrap();
        assert_eq!(reference.products(), trace.learned_work().forward_products);
    }
}
