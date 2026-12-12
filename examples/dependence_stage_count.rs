//! What share of the classical FGLM walk's dependence stage is work a team could split (#1779).
//!
//! The stage is one loop: take the next candidate monomial, form its quotient vector with one
//! operator application, reduce the vector against the echelon rows accepted so far, and either
//! emit a relation or accept the vector as a new row. This replays that loop through the public
//! API with a clock on each part, beside a **two-phase** form of the reduction that separates
//! what must run in order from what need not:
//!
//! 1. **The multiples.** Row `j`'s multiple is the residue's entry at row `j`'s pivot after rows
//!    `0..j` have been subtracted, so the multiples are a forward substitution over the pivot
//!    columns alone: `r (r - 1) / 2` cells at rank `r`, each depending on the one before.
//! 2. **The update.** With the multiples known, `residue -= sum_j m_j row_j` and
//!    `combination += sum_j m_j combination_j` are two matrix-vector products whose output
//!    cells are independent of one another, so any split of the columns is a valid team.
//!
//! The operator application is also a matrix-vector product with independent output cells. The
//! multiples, the insertion, the relation and the frontier are counted as sequential.
//!
//! Every candidate's two-phase result is asserted equal to `IncrementalSpan::reduce`'s, the
//! replayed lex basis is asserted equal to `fglm_to_lex_with_options`'s, and the replay's
//! candidate counts are asserted equal to the shipped walk's, so the clocks are on the loop the
//! library runs.
//!
//! ```text
//! cargo run --release --example dependence_stage_count -- 11 12
//! cargo run --release --example dependence_stage_count -- --workers 16 13
//! cargo run --release --example dependence_stage_count -- --read 1,8,16 12 13
//! ```
//!
//! `--read` is the build's development read instead of the count: one conversion per listed
//! `FglmOptions::dependence_workers`, each asserted to return the first one's lex basis and
//! counters, with the stage's clock. The first one's lex basis is asserted to be the default
//! route's, which may be the Wiedemann route and not the walk.
//!
//! The count also reports the teams the stage formed over the call at 8 and 16 workers while
//! each product spawned its own (#1845), by the gates of that form restated here, and what an
//! empty team of that size costs to spawn and join. The stage has run on one team a call since.
//!
//! A row is named by its variable count, as `docs/research/m41-f-conversion-ladder.md` names it:
//! `13` is Katsura in 13 variables, `D = 4,096`. `--workers` sets the team that builds the
//! operators, which is not the stage under count.

use std::{
    cmp::{Ordering, Reverse},
    collections::BinaryHeap,
    time::{Duration, Instant},
};

use zeebra::{
    fields::Zp18446744073709551263,
    grobner::{
        benchmark_systems::katsura,
        f4_with_options,
        fglm::{
            fglm_to_lex_with_options, BorderBatch, ConversionStrategy, Dependence, FglmOptions,
            IncrementalSpan, QuotientAlgebra,
        },
        F4Options,
    },
    FiniteField, Monomial, MonomialOrder, MonomialSet, MultivariatePolynomial, One, Zero,
};

type F = Zp18446744073709551263;

const SOURCE: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const TARGET: MonomialOrder = MonomialOrder::Lexicographic;

/// The F4 live budget for the source basis, above the default so the 13-variable row completes.
const BASIS_BYTES: usize = 32 << 30;

#[derive(Clone, Copy, Eq, PartialEq)]
struct ByTarget<const N: usize>(Monomial<N>);

impl<const N: usize> Ord for ByTarget<N> {
    fn cmp(&self, other: &Self) -> Ordering {
        TARGET.cmp(&self.0, &other.0)
    }
}

impl<const N: usize> PartialOrd for ByTarget<N> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A frontier entry: the monomial, and the variable and accepted vector it is the product of.
type Candidate<const N: usize> = (Reverse<ByTarget<N>>, Option<(usize, usize)>);

/// The echelon rows of the two-phase reduction: `IncrementalSpan`'s two triangles and a third.
struct TwoPhase {
    pivots: Vec<usize>,
    /// Row `j` from its pivot on.
    coordinates: Vec<Vec<F>>,
    /// Row `j` over the `j + 1` vectors accepted up to it.
    combinations: Vec<Vec<F>>,
    /// `tails[j][k - j - 1]` is row `j`'s entry at row `k`'s pivot column, for each later row `k`.
    /// The multiples are a forward substitution over this block and read nothing else.
    tails: Vec<Vec<F>>,
    multiples: Vec<F>,
    residue: Vec<F>,
    combination: Vec<F>,
}

/// The library's gate: cells of one product a team member is worth
/// (`fglm::wiedemann::CELLS_PER_WORKER`).
const CELLS_PER_WORKER: usize = 50_000;

/// The teams a dependence stage forms when each product spawns its own (#1845): the gates of
/// `fglm::dependence_team`, with a team where it posts a job to its one crew.
struct Formations {
    workers: usize,
    /// Teams of two or more members, and the threads they spawn (a team's caller is a member).
    teams: u64,
    threads: u64,
    /// Reductions that formed at least one team.
    reductions: u64,
}

impl Formations {
    fn new(workers: usize) -> Self {
        Self {
            workers,
            teams: 0,
            threads: 0,
            reductions: 0,
        }
    }

    fn members(&self, cells: usize) -> usize {
        let available = std::thread::available_parallelism().map_or(1, usize::from);
        self.workers
            .min(available)
            .min(cells / CELLS_PER_WORKER)
            .max(1)
    }

    fn team(&mut self, members: usize) -> bool {
        if members > 1 {
            self.teams += 1;
            self.threads += members as u64 - 1;
        }
        members > 1
    }

    /// One candidate: the operator application over `operator_cells` (zero for the identity),
    /// then the reduction against `rank` rows holding `span_cells`.
    fn candidate(&mut self, operator_cells: usize, rank: usize, span_cells: usize) {
        let mut formed = self.team(self.members(operator_cells));
        let members = self.members(span_cells);
        if members > 1 {
            let panels = (rank * rank / (5 * CELLS_PER_WORKER)).isqrt().clamp(1, 8);
            for panel in 0..panels - 1 {
                let (start, end) = (panel * rank / panels, (panel + 1) * rank / panels);
                let blocks = members
                    .min((end - start) * (rank - end) / CELLS_PER_WORKER)
                    .clamp(1, (rank - end).max(1));
                self.team(blocks);
            }
            // The update: one block a member on a span past the gate.
            self.team(members);
            formed = true;
        }
        self.reductions += u64::from(formed);
    }
}

/// Microseconds to spawn and join an empty team of `members`, the caller included: the median of
/// 2,001 teams.
fn empty_team_micros(members: usize) -> f64 {
    let mut samples: Vec<Duration> = (0..2_001)
        .map(|_| {
            let start = Instant::now();
            std::thread::scope(|scope| {
                let handles: Vec<_> = (1..members)
                    .map(|index| scope.spawn(move || std::hint::black_box(index)))
                    .collect();
                for handle in handles {
                    handle.join().expect("an empty member does not panic");
                }
            });
            start.elapsed()
        })
        .collect();
    samples.sort();
    samples[samples.len() / 2].as_secs_f64() * 1e6
}

#[derive(Default)]
struct Clocks {
    product: Duration,
    shipped_reduce: Duration,
    shipped_insert: Duration,
    multiples: Duration,
    update_coordinates: Duration,
    update_combination: Duration,
    insert: Duration,
    relation: Duration,
    multiple_cells: u64,
    coordinate_cells: u64,
    combination_cells: u64,
    vector_nonzeros: u64,
    reductions: u64,
}

impl TwoPhase {
    fn new() -> Self {
        Self {
            pivots: Vec::new(),
            coordinates: Vec::new(),
            combinations: Vec::new(),
            tails: Vec::new(),
            multiples: Vec::new(),
            residue: Vec::new(),
            combination: Vec::new(),
        }
    }

    /// Reduces `v` into the registers; `true` if it lies in the span.
    fn reduce(&mut self, v: &[F], clocks: &mut Clocks) -> bool {
        let rank = self.pivots.len();

        let start = Instant::now();
        self.multiples.clear();
        self.multiples.extend(self.pivots.iter().map(|&p| v[p]));
        for j in 0..rank {
            let multiple = self.multiples[j];
            if multiple.is_zero() {
                continue;
            }
            for (slot, value) in self.multiples[j + 1..].iter_mut().zip(&self.tails[j]) {
                *slot -= multiple * *value;
            }
            clocks.multiple_cells += (rank - j - 1) as u64;
        }
        clocks.multiples += start.elapsed();

        let start = Instant::now();
        self.residue.clear();
        self.residue.extend_from_slice(v);
        for j in 0..rank {
            let multiple = self.multiples[j];
            if multiple.is_zero() {
                continue;
            }
            let row = &self.coordinates[j];
            for (slot, value) in self.residue[self.pivots[j]..].iter_mut().zip(row) {
                *slot -= multiple * *value;
            }
            clocks.coordinate_cells += row.len() as u64;
        }
        clocks.update_coordinates += start.elapsed();

        let start = Instant::now();
        self.combination.clear();
        self.combination.resize(rank, F::zero());
        for j in 0..rank {
            let multiple = self.multiples[j];
            if multiple.is_zero() {
                continue;
            }
            let row = &self.combinations[j];
            for (slot, value) in self.combination.iter_mut().zip(row) {
                *slot += multiple * *value;
            }
            clocks.combination_cells += row.len() as u64;
        }
        clocks.update_combination += start.elapsed();

        self.residue.iter().all(|value| value.is_zero())
    }

    /// Accepts the vector the last `reduce` found independent.
    fn insert(&mut self) {
        let pivot = self
            .residue
            .iter()
            .position(|value| !value.is_zero())
            .expect("an independent vector has a nonzero entry");
        let scale = self.residue[pivot].inverse();
        let coordinates: Vec<F> = self.residue[pivot..].iter().map(|v| *v * scale).collect();
        let mut combination: Vec<F> = self
            .combination
            .iter()
            .map(|value| (F::zero() - *value) * scale)
            .collect();
        combination.push(scale);
        for (j, tail) in self.tails.iter_mut().enumerate() {
            let earlier = self.pivots[j];
            tail.push(if pivot > earlier {
                self.coordinates[j][pivot - earlier]
            } else {
                F::zero()
            });
        }
        self.pivots.push(pivot);
        self.coordinates.push(coordinates);
        self.combinations.push(combination);
        self.tails.push(Vec::new());
    }
}

fn relation<const N: usize>(
    monomial: Monomial<N>,
    coefficients: &[F],
    accepted: &[Monomial<N>],
) -> MultivariatePolynomial<N, F> {
    let mut terms: Vec<(Monomial<N>, F)> = Vec::with_capacity(accepted.len() + 1);
    terms.push((monomial, F::one()));
    for (accepted_monomial, coefficient) in accepted.iter().zip(coefficients) {
        if !coefficient.is_zero() {
            terms.push((*accepted_monomial, F::zero() - *coefficient));
        }
    }
    MultivariatePolynomial::new(&terms)
}

fn seconds(d: Duration) -> f64 {
    d.as_secs_f64()
}

/// The row's grevlex basis and the seconds it took.
fn source<const N: usize>() -> (Vec<MultivariatePolynomial<N, F>>, Duration) {
    let system = katsura::<N, F>();
    let start = Instant::now();
    let f4_options = F4Options::default().with_live_budget::<F>(BASIS_BYTES);
    let (source, _) =
        f4_with_options(&system, SOURCE, &f4_options).expect("the grevlex basis completes");
    (source, start.elapsed())
}

/// The recommended construction and storage, which are what the ladder's rows ran, with the
/// budgets lifted: the presets stop at D = 4,096 and at 20 million reducer entries.
fn options(workers: usize) -> FglmOptions {
    let mut options = FglmOptions {
        conversion_strategy: ConversionStrategy::Classical,
        max_quotient_dimension: usize::MAX,
        max_operator_entries: usize::MAX,
        max_operator_bytes: usize::MAX,
        max_span_entries: usize::MAX,
        max_span_bytes: usize::MAX,
        measure_stages: true,
        ..FglmOptions::recommended()
    };
    options.border_batch = BorderBatch {
        max_nonzeros: usize::MAX,
        max_reducer_rows: usize::MAX,
        max_columns: usize::MAX,
        ..BorderBatch::recommended()
    }
    .with_workers(workers);
    options
}

/// The build's read: the conversion at each dependence team size, against the first.
fn read<const N: usize>(workers: usize, teams: &[usize]) {
    let (source, basis_time) = source::<N>();
    println!(
        "row=katsura-{N} field=2^64-353 operator-workers={workers} basis_s={:.3}",
        seconds(basis_time)
    );
    let routed = FglmOptions {
        conversion_strategy: FglmOptions::recommended().conversion_strategy,
        ..options(workers)
    };
    let (default_route, default_statistics) =
        fglm_to_lex_with_options(&source, SOURCE, &routed).expect("the conversion completes");
    println!(
        "default route: {:?}, fallback {:?}",
        default_statistics.conversion_route, default_statistics.wiedemann_fallback
    );
    let mut reference = None;
    for &team in teams {
        let options = options(workers).with_dependence_workers(team);
        let start = Instant::now();
        let (lex, statistics) =
            fglm_to_lex_with_options(&source, SOURCE, &options).expect("the conversion completes");
        let call = start.elapsed();
        let counters = (
            statistics.quotient_dimension,
            statistics.candidates_considered,
            statistics.candidates_pruned,
            statistics.candidates_dependent,
            statistics.candidates_independent,
            statistics.span_row_operations,
            statistics.target_basis_elements,
        );
        let dependence = seconds(statistics.timings.dependence);
        let (first, ratio) = match &reference {
            None => {
                assert_eq!(lex, default_route, "the default route's lex basis differs");
                reference = Some((lex, counters, dependence));
                (dependence, 1.0)
            }
            Some((reference_lex, reference_counters, first)) => {
                assert_eq!(
                    &lex, reference_lex,
                    "the lex basis differs at {team} workers"
                );
                assert_eq!(
                    &counters, reference_counters,
                    "counters differ at {team} workers"
                );
                (*first, dependence / first)
            }
        };
        println!(
            "D={} dependence_workers={team} call_s={:.3} dependence_s={dependence:.3} \
             ratio_to_first={ratio:.3} first_s={first:.3} lex_and_counters=equal default_route=equal",
            counters.0,
            seconds(call),
        );
    }
    println!();
}

fn count<const N: usize>(workers: usize) {
    let (source, basis_time) = source::<N>();
    let options = options(workers);

    let start = Instant::now();
    let (shipped_basis, shipped) =
        fglm_to_lex_with_options(&source, SOURCE, &options).expect("the conversion completes");
    let shipped_call = start.elapsed();

    let start = Instant::now();
    let algebra = QuotientAlgebra::new(&source, SOURCE, &options).expect("the operators build");
    let operators_time = start.elapsed();
    let dimension = algebra.dimension();

    let mut clocks = Clocks::default();
    let mut span = IncrementalSpan::new(dimension);
    let mut two_phase = TwoPhase::new();
    let mut accepted_monomials: Vec<Monomial<N>> = Vec::new();
    let mut accepted_vectors: Vec<Vec<F>> = Vec::new();
    let mut relations: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    let mut leading: Vec<Monomial<N>> = Vec::new();
    let mut frontier: BinaryHeap<Candidate<N>> = BinaryHeap::new();
    let mut seen: MonomialSet<N> = MonomialSet::from_iter([Monomial::one()]);
    frontier.push((Reverse(ByTarget(Monomial::one())), None));
    let (mut considered, mut pruned, mut dependent, mut independent) = (0usize, 0, 0, 0);
    let mut formations = [Formations::new(8), Formations::new(16)];

    let walk = Instant::now();
    while let Some((Reverse(ByTarget(monomial)), origin)) = frontier.pop() {
        considered += 1;
        if leading.iter().any(|lm| monomial.checked_div(lm).is_some()) {
            pruned += 1;
            continue;
        }

        let start = Instant::now();
        let vector = match origin {
            None => algebra.one(),
            Some((variable, accepted)) => {
                algebra.multiply_by_variable(variable, &accepted_vectors[accepted])
            }
        };
        clocks.product += start.elapsed();
        clocks.vector_nonzeros += vector.iter().filter(|value| !value.is_zero()).count() as u64;
        clocks.reductions += 1;
        let operator_cells = origin.map_or(0, |(variable, _)| {
            let operator = algebra.operator(variable);
            operator.stored_cells() + operator.standard_columns()
        });
        for formation in &mut formations {
            formation.candidate(operator_cells, span.accepted(), span.stored_cells());
        }

        let start = Instant::now();
        let outcome = span.reduce(&vector);
        clocks.shipped_reduce += start.elapsed();

        let in_span = two_phase.reduce(&vector, &mut clocks);

        match outcome {
            Dependence::Dependent { coefficients } => {
                assert!(in_span, "the two-phase reduction missed a dependence");
                assert_eq!(coefficients, two_phase.combination, "coefficients differ");
                dependent += 1;
                let start = Instant::now();
                relations.push(relation(monomial, &coefficients, &accepted_monomials));
                clocks.relation += start.elapsed();
                leading.push(monomial);
            }
            Dependence::Independent {
                residue,
                combination,
            } => {
                assert!(!in_span, "the two-phase reduction found a false dependence");
                assert_eq!(residue, two_phase.residue, "residues differ");
                assert_eq!(combination, two_phase.combination, "combinations differ");
                independent += 1;
                let start = Instant::now();
                span.insert(residue, combination);
                clocks.shipped_insert += start.elapsed();
                let start = Instant::now();
                two_phase.insert();
                clocks.insert += start.elapsed();

                let accepted = accepted_monomials.len();
                accepted_monomials.push(monomial);
                accepted_vectors.push(vector);
                for variable in 0..N {
                    let child = monomial * Monomial::univariate(variable, 1);
                    if seen.insert(child) {
                        frontier.push((Reverse(ByTarget(child)), Some((variable, accepted))));
                    }
                }
            }
        }
    }
    let replay = walk.elapsed();

    relations.sort_by(|a, b| TARGET.cmp(&b.leading_monomial(TARGET), &a.leading_monomial(TARGET)));
    assert_eq!(relations, shipped_basis, "the replay's lex basis differs");
    assert_eq!(considered, shipped.candidates_considered);
    assert_eq!(pruned, shipped.candidates_pruned);
    assert_eq!(dependent, shipped.candidates_dependent);
    assert_eq!(independent, shipped.candidates_independent);
    assert_eq!(span.row_operations(), shipped.span_row_operations);

    let update = clocks.update_coordinates + clocks.update_combination;
    let two_phase_reduce = clocks.multiples + update;
    let measured = clocks.product
        + clocks.shipped_reduce
        + clocks.shipped_insert
        + two_phase_reduce
        + clocks.insert
        + clocks.relation;
    // What the replay spent outside every clock: the frontier, the pruning test, and the
    // agreement assertions, which are the replay's own and not the stage's.
    let other = replay.saturating_sub(measured);

    // The stage as shipped, by the replay's clocks, and the same stage with the two-phase
    // reduction in place of the shipped one.
    let shipped_stage =
        clocks.product + clocks.shipped_reduce + clocks.shipped_insert + clocks.relation;
    let split_stage = clocks.product + two_phase_reduce + clocks.insert + clocks.relation;
    let splittable = clocks.product + update;
    let sequential = split_stage - splittable;
    let share = seconds(splittable) / seconds(split_stage);
    let reduce_share = seconds(update) / seconds(two_phase_reduce);

    println!("row=katsura-{N} D={dimension} field=2^64-353 operator-workers={workers}");
    println!(
        "basis_s={:.3} shipped_call_s={:.3} operators_again_s={:.3} replay_s={:.3}",
        seconds(basis_time),
        seconds(shipped_call),
        seconds(operators_time),
        seconds(replay),
    );
    println!(
        "candidates considered={considered} pruned={pruned} dependent={dependent} \
         independent={independent} row_operations={}",
        span.row_operations()
    );
    println!(
        "shipped_dependence_clock_s={:.3}  (FglmStageTimings::dependence of the library's own call)",
        seconds(shipped.timings.dependence)
    );
    println!(
        "replay shipped form:   product_s={:.3} reduce_s={:.3} insert_s={:.3} relation_s={:.3} sum_s={:.3}",
        seconds(clocks.product),
        seconds(clocks.shipped_reduce),
        seconds(clocks.shipped_insert),
        seconds(clocks.relation),
        seconds(shipped_stage),
    );
    println!(
        "replay two-phase form: multiples_s={:.3} update_coordinates_s={:.3} \
         update_combination_s={:.3} insert_s={:.3}",
        seconds(clocks.multiples),
        seconds(clocks.update_coordinates),
        seconds(clocks.update_combination),
        seconds(clocks.insert),
    );
    println!(
        "cells: multiples={} coordinates={} combination={} mean_vector_nonzeros={:.1} unclocked_s={:.3}",
        clocks.multiple_cells,
        clocks.coordinate_cells,
        clocks.combination_cells,
        clocks.vector_nonzeros as f64 / clocks.reductions as f64,
        seconds(other),
    );
    println!(
        "two-phase stage_s={:.3} splittable_s={:.3} sequential_s={:.3} \
         splittable_share={:.3} reduce_only_share={:.3} product_share={:.3}",
        seconds(split_stage),
        seconds(splittable),
        seconds(sequential),
        share,
        reduce_share,
        seconds(clocks.product) / seconds(split_stage),
    );
    for team in [8usize, 16] {
        let bound = seconds(sequential) + seconds(splittable) / team as f64;
        println!(
            "ideal bound at {team} members: stage_s={:.3}, {:.2}x the shipped form's {:.3} s",
            bound,
            seconds(shipped_stage) / bound,
            seconds(shipped_stage),
        );
    }
    for formation in &formations {
        let micros = empty_team_micros(formation.workers);
        println!(
            "per-product teams at {} workers: teams={} threads_spawned={} reductions_with_a_team={} \
             of {} teams_per_such_reduction={:.2} empty_team_us={micros:.1} formation_estimate_s={:.3}",
            formation.workers,
            formation.teams,
            formation.threads,
            formation.reductions,
            clocks.reductions,
            formation.teams as f64 / formation.reductions.max(1) as f64,
            formation.teams as f64 * micros / 1e6,
        );
    }
    println!(
        "go rule (at least 0.60 of the stage splittable): {}",
        if share >= 0.60 { "PASS" } else { "FAIL" }
    );
    println!();
}

fn main() {
    let mut workers = 8usize;
    let mut teams: Option<Vec<usize>> = None;
    let mut rows: Vec<usize> = Vec::new();
    let mut args = std::env::args().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--workers" {
            workers = args
                .next()
                .and_then(|value| value.parse().ok())
                .expect("--workers takes a count");
        } else if arg == "--read" {
            let list = args.next().expect("--read takes worker counts");
            teams = Some(
                list.split(',')
                    .map(|team| team.parse().expect("--read takes worker counts"))
                    .collect(),
            );
        } else {
            rows.push(arg.parse().expect("a row is a Katsura variable count"));
        }
    }
    if rows.is_empty() {
        rows = vec![8, 9];
    }
    macro_rules! row {
        ($n:literal) => {
            match &teams {
                Some(teams) => read::<$n>(workers, teams),
                None => count::<$n>(workers),
            }
        };
    }
    for row in rows {
        match row {
            6 => row!(6),
            7 => row!(7),
            8 => row!(8),
            9 => row!(9),
            10 => row!(10),
            11 => row!(11),
            12 => row!(12),
            13 => row!(13),
            other => panic!("no Katsura row in {other} variables: 6 to 13 are compiled in"),
        }
    }
}
