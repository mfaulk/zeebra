//! Field/width instantiations are local to each adapter; unregistered pairs are adapter limits.

use std::{
    sync::atomic::{AtomicUsize, Ordering as AtomicOrdering},
    time::{Duration, Instant},
};

use super::{
    contract::{
        Answer, ExternalSolver, Instance, Invariants, LimitStop, Limits, Measurement, RunFailure,
        RunReport, RunStatus, Support, Task, ToolVersion, Unsupported,
    },
    corpus::{
        ALTERNATE_CHARACTERISTIC, BINARY_CHARACTERISTIC, KOALABEAR_CHARACTERISTIC,
        REFERENCE_CHARACTERISTIC, SMALL_PRIME_CHARACTERISTIC, WIDE_64_CHARACTERISTIC,
    },
    process::{CpuBasis, RssBasis},
};
/// The quotient dimension this adapter will enumerate to **report an invariant**.
///
/// Deliberately far above `FglmOptions`'s conversion default of 4 096. A dimension is obtained by
/// enumerating standard monomials, which `FglmOptions`'s own documentation calls cheap at any such
/// dimension — it is the operator and span entry budgets that bound memory, and an invariant needs
/// neither. Tying the two together made a *basis* row's verifiability hostage to a *conversion*
/// budget, which cost the `mq-planted-14` basis row its dimension.
const INVARIANT_DIMENSION_CEILING: usize = 1 << 20;

use crate::{
    fields::{BinaryFieldElement, ConcurrentJob, KnownOrder, PrimeFieldElement64, Zp2, Zp32003},
    grobner::{
        differential::{polynomial_to_string, text::polynomial_to_msolve_string},
        f4_monte_carlo, f4_reported,
        fglm::{
            classify_ideal, fglm_to_lex_with_options, DependenceTeam, FglmOptions, QuotientBasis,
        },
        F4Error, F4Options, F4Parallel, F4Verification, IdealClass, InterreductionRoute,
        ParallelForward, ParallelSymbolic,
    },
    util::peak_resident_bytes,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

/// Zeebra's own engine, behind the competitive contract.
#[derive(Clone, Debug)]
pub struct ZeebraSolver {
    f4_options: F4Options,
    fglm_options: FglmOptions,
    measuring_one_row: bool,
    serving_solutions: bool,
    msolve_layout: bool,
    skipping_quotient_dimension: bool,
    instantiations: Vec<Instantiation>,
}

/// How a solve writes its answer: what only the `zeebra` command line changes (#1824).
#[derive(Clone, Copy, Debug)]
struct Answering {
    /// The basis in msolve's layout, in msolve's element order, written on `workers` threads.
    msolve_layout: bool,
    /// No quotient dimension on a basis task's invariants.
    skipping_quotient_dimension: bool,
    /// The threads the msolve layout is written on.
    workers: usize,
}

type SolveParsed = fn(
    &[String],
    &[String],
    MonomialOrder,
    Task,
    &F4Options,
    &FglmOptions,
    Answering,
) -> Result<Solved, RunFailure>;

#[derive(Clone, Debug)]
struct Instantiation {
    characteristic: u64,
    width: usize,
    /// The defining polynomial's bit pattern over a binary extension; `None` over a prime field.
    modulus: Option<u64>,
    solve: SolveParsed,
}

impl Instantiation {
    fn matches(&self, instance: &Instance) -> bool {
        let field = &instance.field;
        let same_field = match self.modulus {
            None => field.is_prime_field(),
            Some(modulus) => {
                field.extension_degree == 63 - modulus.leading_zeros()
                    && field
                        .defining_polynomial
                        .as_deref()
                        .and_then(super::binary::defining_bits)
                        == Some(modulus)
            }
        };
        same_field
            && self.characteristic == field.characteristic
            && self.width == instance.variables.len()
    }
}

impl Default for ZeebraSolver {
    fn default() -> Self {
        Self::new()
    }
}

impl ZeebraSolver {
    /// A solver at the default F4 and FGLM options, with no memory figure reported.
    pub fn new() -> Self {
        Self {
            f4_options: F4Options::default(),
            fglm_options: FglmOptions::default(),
            measuring_one_row: false,
            serving_solutions: false,
            msolve_layout: false,
            skipping_quotient_dimension: false,
            instantiations: Vec::new(),
        }
    }

    /// Compile an additional prime-field and variable-count pair in the caller's harness.
    ///
    /// The characteristic is inferred from `F`, so it cannot be mislabeled by the caller.
    /// Repeated registration replaces the implementation for that pair. Existing compiled pairs,
    /// task/order checks and solver options remain available. Each pair monomorphizes F4/FGLM.
    ///
    /// # Errors
    /// Returns [`RunFailure::Reported`] for `N == 0`, extension fields, or characteristics that
    /// cannot be represented by the external contract's `u64` characteristic.
    pub fn with_instantiation<const N: usize, F: KnownOrder>(mut self) -> Result<Self, RunFailure> {
        let characteristic = F::characteristic_u128().and_then(|p| u64::try_from(p).ok());
        let Some(characteristic) = characteristic.filter(|&p| p >= 2) else {
            return Err(RunFailure::Reported {
                message: "registration requires a prime characteristic fitting u64".into(),
            });
        };
        if N == 0 || F::order_limbs() != F::characteristic_limbs() {
            return Err(RunFailure::Reported {
                message: "registration requires a nonzero variable count and a prime field".into(),
            });
        }
        self.instantiations.retain(|entry| {
            entry.characteristic != characteristic || entry.width != N || entry.modulus.is_some()
        });
        self.instantiations.push(Instantiation {
            characteristic,
            width: N,
            modulus: None,
            solve: solve_parsed::<N, F>,
        });
        Ok(self)
    }

    /// Compile a binary extension field GF(2)\[t\] / (`P`) at `N` variables (#1849).
    ///
    /// Serves an [`Instance`] whose [`FieldSpec`](super::FieldSpec) is the extension of degree
    /// `deg P` whose defining polynomial is `P`, in any variable name: `t^4+t+1` is
    /// [`Gf16`](crate::fields::Gf16)'s `P = 0b10011`. Coefficients are bit patterns in decimal, as
    /// [`BinaryFieldElement`]'s `Display` writes them. This is how the M4GB adapter verifies a
    /// GF(16) or GF(256) basis: hand it a reference registered here through
    /// [`M4gbSolver::with_reference`](super::M4gbSolver::with_reference).
    ///
    /// ```
    /// use std::time::Duration;
    /// use zeebra::fields::X4_X_1;
    /// use zeebra::grobner::external::{
    ///     ExternalSolver, FieldSpec, Instance, Limits, Task, ZeebraSolver,
    /// };
    /// use zeebra::MonomialOrder;
    ///
    /// let mut zeebra = ZeebraSolver::new().with_binary_instantiation::<2, X4_X_1>().unwrap();
    /// let instance = Instance::new(
    ///     "gf16-pair",
    ///     "example",
    ///     FieldSpec::extension(2, 4, "t^4+t+1"),
    ///     vec!["x".into(), "y".into()],
    ///     vec!["x+2*y".into(), "y^2+3".into()],
    ///     MonomialOrder::GradedReverseLexicographic,
    /// );
    /// let report = zeebra.run(&instance, Task::ReducedGrobnerBasis, &Limits::wall(Duration::from_secs(60)));
    /// assert!(report.status.answer().is_some(), "{:?}", report.status);
    /// ```
    ///
    /// # Errors
    /// Returns [`RunFailure::Reported`] for `N == 0` or a `P` of degree below 2.
    pub fn with_binary_instantiation<const N: usize, const P: u64>(
        mut self,
    ) -> Result<Self, RunFailure> {
        if N == 0 || P < 4 {
            return Err(RunFailure::Reported {
                message: "registration requires a nonzero variable count and a modulus of \
                          degree at least 2"
                    .into(),
            });
        }
        self.instantiations
            .retain(|entry| entry.width != N || entry.modulus != Some(P));
        self.instantiations.push(Instantiation {
            characteristic: 2,
            width: N,
            modulus: Some(P),
            solve: solve_parsed::<N, BinaryFieldElement<P>>,
        });
        Ok(self)
    }

    /// Solve `system` in `variables` over the field `F`, named by its type instead of by an
    /// [`Instance`]'s `u64` characteristic (#1345).
    ///
    /// This is how a field such as [`Bn254Fr`](crate::fields::Bn254Fr), whose characteristic no
    /// [`FieldSpec`](super::FieldSpec) can hold, reaches the tasks [`ExternalSolver::run`] serves.
    /// Both solution tasks are served, as under [`Self::serving_solution_tasks`]. There is no
    /// [`RunReport`], because a report is a record of an [`Instance`].
    ///
    /// ```
    /// use std::time::Duration;
    /// use zeebra::fields::Bn254Fr;
    /// use zeebra::grobner::external::{Limits, RunStatus, Task, ZeebraSolver};
    /// use zeebra::MonomialOrder;
    ///
    /// let (status, _) = ZeebraSolver::new().run_over::<2, Bn254Fr>(
    ///     &["x".into(), "y".into()],
    ///     &["x*y-1".into(), "y-2".into()],
    ///     MonomialOrder::GradedReverseLexicographic,
    ///     Task::AllFiniteFieldSolutions,
    ///     &Limits::wall(Duration::from_secs(60)),
    /// );
    /// let RunStatus::Complete(answer) = status else { panic!("{status:?}") };
    /// let points = answer.solutions.unwrap();
    /// assert_eq!((points.len(), points[0][1].as_str()), (1, "2"));
    /// ```
    pub fn run_over<const N: usize, F: KnownOrder>(
        &self,
        variables: &[String],
        system: &[String],
        order: MonomialOrder,
        task: Task,
        limits: &Limits,
    ) -> (RunStatus, Measurement) {
        if task == Task::LexBasis && order != MonomialOrder::Lexicographic {
            return (
                RunStatus::Unsupported(Unsupported::Order { order }),
                Measurement::unmeasured(),
            );
        }
        self.finished(solve_parsed::<N, F>(
            variables,
            system,
            order,
            task,
            &self.f4_options_within(limits),
            &self.fglm_options_within(limits),
            self.answering_within(limits),
        ))
    }

    /// The answer's layout under `limits`: the msolve layout takes at most [`Limits::workers`]
    /// threads, as the engine does.
    fn answering_within(&self, limits: &Limits) -> Answering {
        Answering {
            msolve_layout: self.msolve_layout,
            skipping_quotient_dimension: self.skipping_quotient_dimension,
            workers: limits.workers.max(1),
        }
    }

    /// The status and measurement of a solve, or of a failure before there was one.
    fn finished(&self, solved: Result<Solved, RunFailure>) -> (RunStatus, Measurement) {
        match solved {
            Ok(solved) => {
                let (peak_rss_bytes, rss_basis) = self.memory();
                let measurement = Measurement {
                    wall: solved.wall,
                    // No per-stage CPU time: this is one thread of this process, so a
                    // `/proc/self/stat` read would charge whatever else the process did.
                    cpu: None,
                    cpu_basis: CpuBasis::Unavailable,
                    peak_rss_bytes,
                    rss_basis,
                    stages: solved.stages,
                };
                (solved.status, measurement)
            }
            Err(failure) => (RunStatus::Failed(failure), Measurement::unmeasured()),
        }
    }

    /// Set the F4 options, including `max_wall_time`, which is how [`Limits::wall`] is enforced.
    pub fn with_f4_options(mut self, options: F4Options) -> Self {
        self.f4_options = options;
        self
    }

    /// The F4 options a run under `limits` uses: neither forward elimination nor the symbolic
    /// team takes more threads than [`Limits::workers`], so a row's recorded concurrency is a
    /// bound on what it used. `ParallelSymbolic::Auto { max_workers: 16 }` does not clamp itself
    /// to the affinity mask (#883).
    fn f4_options_within(&self, limits: &Limits) -> F4Options {
        let workers = limits.workers.max(1);
        let parallel_forward = match self.f4_options.parallel.forward {
            ParallelForward::Auto { .. } if workers == 1 => ParallelForward::Serial,
            ParallelForward::Auto { max_workers } => ParallelForward::Auto {
                max_workers: if max_workers == 0 {
                    workers
                } else {
                    max_workers.min(workers)
                },
            },
            ParallelForward::Forced { workers: forced } => ParallelForward::Forced {
                workers: forced.min(workers),
            },
            ParallelForward::Serial => ParallelForward::Serial,
        };
        let parallel_symbolic = match self.f4_options.parallel.symbolic {
            ParallelSymbolic::Auto { .. } if workers == 1 => ParallelSymbolic::Serial,
            ParallelSymbolic::Auto { max_workers } => ParallelSymbolic::Auto {
                max_workers: if max_workers == 0 {
                    workers
                } else {
                    max_workers.min(workers)
                },
            },
            ParallelSymbolic::Serial => ParallelSymbolic::Serial,
        };
        F4Options {
            parallel: F4Parallel {
                forward: parallel_forward,
                symbolic: parallel_symbolic,
            },
            ..self.f4_options.clone()
        }
    }

    /// Set the FGLM options.
    pub fn with_fglm_options(mut self, options: FglmOptions) -> Self {
        self.fglm_options = options;
        self
    }

    /// The FGLM options a run under `limits` uses: neither the border batches nor the Wiedemann
    /// sequence's product takes more threads than [`Limits::workers`], for the same reason as
    /// [`f4_options_within`](Self::f4_options_within). Both default to 16 threads (#1779).
    fn fglm_options_within(&self, limits: &Limits) -> FglmOptions {
        let workers = limits.workers.max(1);
        let mut options = self.fglm_options;
        options.border_batch.workers = options.border_batch.workers.min(workers);
        options.wiedemann_workers = options.wiedemann_workers.min(workers);
        options.dependence_workers = options.dependence_workers.min(workers);
        if let DependenceTeam::Sized { workers: team } = &mut options.dependence_team {
            *team = (*team).min(workers);
        }
        options
    }

    /// Declare that this process runs **one row and nothing else**, so its peak RSS is that row's.
    ///
    /// Only then is a memory figure reported. `VmHWM` is process-wide, so in a process that ran
    /// several rows the figure is a ceiling over all of them and over whatever built their inputs
    /// — a ceiling, not a per-row figure. Here
    /// the sweep harness runs one process per measured row and sets this; a multi-row exploratory
    /// run does not, and its rows carry no memory figure at all.
    pub fn measuring_one_row(mut self) -> Self {
        self.measuring_one_row = true;
        self
    }

    /// Serve [`Task::OneFiniteFieldSolution`] and [`Task::AllFiniteFieldSolutions`], which
    /// [`ExternalSolver::supports`] otherwise refuses.
    ///
    /// For the `zeebra` command-line solver, which answers the question rather than recording a
    /// comparison. The board keeps the refusal: no comparand enumerates `GF(p)` points, so a
    /// solution row would be a one-operand column timing a root-finding strategy choice.
    pub fn serving_solution_tasks(mut self) -> Self {
        self.serving_solutions = true;
        self
    }

    /// Write [`Answer::basis`] as msolve's `-g 2` output writes a basis (#1824): elements in
    /// increasing order of leading monomial, each with its terms descending, every coefficient
    /// and every exponent written out (`1*x^1*y^2+3*y^1+5`), on up to [`Limits::workers`]
    /// threads. The univariate eliminant and the invariants are written as before.
    ///
    /// For the `zeebra` command line, which prints that layout and so no longer parses the
    /// answer back. The comparison board keeps the default, the text [`polynomial_to_string`]
    /// writes, which its cross-checks read. The layout is written after the basis, outside the measured wall.
    pub fn answering_in_msolve_layout(mut self) -> Self {
        self.msolve_layout = true;
        self
    }

    /// Leave the quotient dimension off a basis task's invariants (#1824).
    ///
    /// For the `zeebra` command line, which never prints it: the standard monomials are
    /// enumerated only to report that invariant, after the basis and outside the measured wall.
    /// The comparison board keeps it, since a cross-check compares it. A conversion still
    /// reports the dimension it found.
    pub fn skipping_the_quotient_dimension(mut self) -> Self {
        self.skipping_quotient_dimension = true;
        self
    }

    /// Every built-in prime characteristic with the variable counts compiled for it.
    ///
    /// Pairs outside this list are reported as [`Unsupported::Representation`] unless registered
    /// with [`Self::with_instantiation`].
    pub fn built_in_instantiations() -> Vec<(u64, &'static [usize])> {
        BUILT_IN_CHARACTERISTICS
            .iter()
            .map(|&characteristic| (characteristic, compiled_dimensions(characteristic)))
            .collect()
    }

    /// The peak RSS to report, which is `None` unless this process is doing one row.
    fn memory(&self) -> (Option<u64>, RssBasis) {
        if !self.measuring_one_row {
            return (None, RssBasis::Unavailable);
        }
        match peak_resident_bytes() {
            Some(bytes) => (Some(bytes), RssBasis::SelfHighWater),
            None => (None, RssBasis::Unavailable),
        }
    }
}

/// The characteristics [`compiled_dimensions`] and [`ZeebraSolver::dispatch`] serve, in order.
const BUILT_IN_CHARACTERISTICS: [u64; 7] = [
    BINARY_CHARACTERISTIC,
    SMALL_PRIME_CHARACTERISTIC,
    ALTERNATE_CHARACTERISTIC,
    KOALABEAR_CHARACTERISTIC,
    REFERENCE_CHARACTERISTIC,
    WIDE_64_CHARACTERISTIC,
    18_446_744_073_709_551_557,
];

/// Built-in pairs keep the adapter's monomorphization cost explicit; callers can register more.
fn compiled_dimensions(characteristic: u64) -> &'static [usize] {
    match characteristic {
        // Katsura 4–11, Cyclic 4–10, random and planted MQ at 6, 10, 14.
        //
        // The same list at every prime the corpus generates these families over
        // (`corpus::GENERATED_CHARACTERISTICS`). None of them is optional for the **eliminant**,
        // and the reference prime is the one that does not serve it: msolve's bound on that task
        // is `1515531528`, so a Zeebra-against-msolve eliminant comparison exists only below it.
        // Compiling the reference prime alone left the one task with two external engines still
        // unable to produce a Zeebra operand — the #465 defect from the other direction.
        //
        // Widths 8–11 are #424's upper rungs, and they are the expensive half of this list: each
        // (field, width) pair monomorphizes F4 *and* FGLM, so every width added here is another
        // copy of both at every prime. They are here rather than omitted because a board row
        // saying `Unsupported::Representation` on a rung the corpus publishes would report an
        // adapter gap as a Zeebra limit, which is the one confusion this file exists to prevent.
        REFERENCE_CHARACTERISTIC | ALTERNATE_CHARACTERISTIC => &[4, 5, 6, 7, 8, 9, 10, 11, 14],
        // The same rungs at the corpus's small-prime identity. Over `Zp32003`, a 32-bit
        // Montgomery field — so a small-prime row measures the narrow arithmetic regime rather
        // than the 64-bit path at a small modulus.
        SMALL_PRIME_CHARACTERISTIC => &[3, 4, 5, 6, 7, 8, 9, 10, 11, 14],
        // The binary corpus publishes only the Cyclic family.
        BINARY_CHARACTERISTIC => &[4, 5, 6, 7, 8, 9, 10],
        // KoalaBear caller widths and the wide planted ladder's widths.
        // Callers register other pairs with `with_instantiation`.
        KOALABEAR_CHARACTERISTIC => &[5, 7, 9],
        WIDE_64_CHARACTERISTIC => &[2, 4, 6, 10, 14],
        18_446_744_073_709_551_557 => &[2],

        _ => &[],
    }
}

/// What one solve produced, before it becomes a [`RunReport`].
struct Solved {
    status: RunStatus,
    wall: Duration,
    stages: Vec<(String, Duration)>,
}

/// The element of a reduced lex basis that generates `I ∩ k[x_variable]`, if there is one.
///
/// **A projection, not a computation.** For a zero-dimensional ideal the elimination ideal in the
/// last variable is nonzero, and a reduced lex Gröbner basis contains exactly one element
/// involving no other variable — that element generates it. So serving
/// [`Task::UnivariateEliminant`] off an already-computed lex basis adds no algorithm and no
/// strategy choice, which is the question #465 had to settle before un-refusing the task.
///
/// Returns `None` when no such element exists, which for a zero-dimensional ideal means a defect
/// rather than a capability gap. Scans every term rather than only the leading monomial: a
/// generator whose leading monomial is a power of `x_variable` may still carry lower terms in
/// other variables, and reporting one of those as an eliminant would be wrong in a way that looks
/// right.
fn univariate_eliminant<const N: usize, F: FiniteField>(
    lex: &[MultivariatePolynomial<N, F>],
    variable: usize,
) -> Option<&MultivariatePolynomial<N, F>> {
    lex.iter().find(|polynomial| {
        !polynomial.is_zero()
            && polynomial.terms().keys().all(|monomial| {
                monomial
                    .exponents()
                    .iter()
                    .enumerate()
                    .all(|(index, exponent)| index == variable || *exponent == 0)
            })
    })
}

/// The run status an F4 error reports.
fn f4_stop(error: F4Error) -> RunStatus {
    // A resource or time stop is **not** a failure of the engine, and the contract has a
    // separate outcome for it. `limit_name` is the stable key; `max_wall_time` is the one
    // that is a time stop, and the harness sets it from `Limits::wall`.
    match error {
        // Both time stops, and both must land here rather than in the `other` arm below:
        // that arm reports a `ToolCap`, so an unlisted time stop would be recorded as a
        // capability limit of the engine instead of as the wall clock it is. The variants
        // differ only in which stage noticed the budget — the batch loop or final
        // interreduction (#395) — which is not a distinction the contract draws.
        F4Error::TimeBudgetExceeded {
            elapsed_millis,
            budget_millis,
            ..
        }
        | F4Error::InterreductionTimeBudgetExceeded {
            elapsed_millis,
            budget_millis,
            ..
        } => RunStatus::StoppedByLimit(LimitStop::WallClock {
            limit: Duration::from_millis(budget_millis),
            elapsed: Duration::from_millis(elapsed_millis),
        }),
        F4Error::InvalidOptions { reason } => RunStatus::Failed(RunFailure::Reported {
            message: reason.to_string(),
        }),
        other => RunStatus::StoppedByLimit(LimitStop::ToolCap {
            detail: format!("{} ({})", other, other.limit_name()),
        }),
    }
}

/// The run status an FGLM error reports for `task`.
fn fglm_stop(error: crate::grobner::FglmError, task: Task) -> RunStatus {
    use crate::grobner::FglmError::*;
    match error {
        OperatorStorageExceeded { .. }
        | OperatorBytesExceeded { .. }
        | SpanStorageExceeded { .. }
        | SpanBytesExceeded { .. }
        | BorderBatchExceeded { .. }
        | QuotientDimensionExceeded { .. } => RunStatus::StoppedByLimit(LimitStop::ToolCap {
            detail: error.to_string(),
        }),
        // Named as `f4_stop` names the basis stage's (#1744).
        MemoryCeilingExceeded { .. } => RunStatus::StoppedByLimit(LimitStop::ToolCap {
            detail: format!("{} (memory_ceiling)", error),
        }),
        // Not a budget: no limit would make this possible, so it is a statement
        // about the input rather than about the resources.
        PositiveDimensional => RunStatus::Unsupported(Unsupported::PositiveDimensional { task }),
        other => RunStatus::Failed(RunFailure::Reported {
            message: other.to_string(),
        }),
    }
}

/// Solve for points of `generators` over the base field, by grevlex F4 then FGLM.
///
/// Solutions are rendered as canonical residues and sorted, so the answer does not depend on the
/// order the search found them in. An inconsistent system and one with no base-field point both
/// answer an empty list.
fn solve_points<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    task: Task,
    f4_options: &F4Options,
    fglm_options: &FglmOptions,
) -> Solved {
    use crate::grobner::{
        solve_one_reported, solve_zero_dimensional_with_options, SolveError, SolveOptions,
        SolveStrategy,
    };
    // #1336: a screened basis serves only the one-point solve, which checks its point by
    // substitution, so every answer here is exact. The exact entry points refuse such F4 options.
    let options = SolveOptions {
        f4: F4Options {
            verification: F4Verification {
                monte_carlo: None,
                ..f4_options.verification
            },
            ..f4_options.clone()
        },
        fglm: *fglm_options,
        monte_carlo: f4_options.verification.monte_carlo,
        // #1803: the reply's stage clocks. The cost is the conversion's clock read per operator
        // column, against a conversion of seconds on the rows it is read on.
        measure_stages: true,
        ..SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm)
    };
    let mut rng = rand::rngs::OsRng;
    let started = Instant::now();
    let (found, stages) = if task == Task::OneFiniteFieldSolution {
        let (outcome, statistics) = solve_one_reported(generators, &mut rng, &options);
        let found = outcome.map(|outcome| outcome.point().into_iter().collect::<Vec<_>>());
        (found, statistics.stages)
    } else {
        match solve_zero_dimensional_with_options(generators, &mut rng, &options) {
            Ok((all, statistics)) => (Ok(all), statistics.stages),
            Err(error) => (Err(error), None),
        }
    };
    let wall = started.elapsed();
    let status = match found {
        Ok(points) => {
            let mut solutions: Vec<Vec<String>> = points
                .iter()
                .map(|point| point.iter().map(ToString::to_string).collect())
                .collect();
            solutions.sort();
            RunStatus::Complete(Answer::default().with_solutions(solutions))
        }
        Err(SolveError::PositiveDimensional) => {
            RunStatus::Unsupported(Unsupported::PositiveDimensional { task })
        }
        Err(SolveError::Grobner(error)) => f4_stop(error),
        Err(SolveError::Fglm(error)) => fglm_stop(error, task),
        Err(SolveError::RootExtraction(error)) => RunStatus::Failed(RunFailure::Reported {
            message: error.to_string(),
        }),
        Err(limit) => RunStatus::StoppedByLimit(LimitStop::ToolCap {
            detail: limit.to_string(),
        }),
    };
    // The parts are labelled inside `solve`, as the conversion row's are inside `conversion`, so
    // the board's selectors, which match whole labels, keep reading the total.
    let mut reported = vec![("solve".to_string(), wall)];
    if let Some(s) = stages {
        reported.extend(
            [
                ("basis", s.basis),
                ("operators", s.operators),
                ("sequence", s.sequence),
                ("dependence", s.dependence),
                ("extraction", s.extraction),
                ("check", s.check),
            ]
            .map(|(name, elapsed)| (format!("solve: {name}"), elapsed)),
        );
    }
    Solved {
        status,
        wall,
        stages: reported,
    }
}

/// Run `task` on a parsed system at a compiled dimension and field.
///
/// Separate from [`ExternalSolver::run`] because it is the only part that is generic: everything
/// around it — the capability check, the measurement, the report — is dimension-agnostic and must
/// not be monomorphized with it.
fn solve<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    names: &[&str],
    task: Task,
    order: MonomialOrder,
    f4_options: &F4Options,
    fglm_options: &FglmOptions,
    answering: Answering,
) -> Solved {
    if matches!(
        task,
        Task::OneFiniteFieldSolution | Task::AllFiniteFieldSolutions
    ) {
        return solve_points(generators, task, f4_options, fglm_options);
    }
    let mut stages: Vec<(String, Duration)> = Vec::new();
    let started = Instant::now();

    let at = Instant::now();
    // #1336: with `monte_carlo` set the basis is screened, and every answer derived from it
    // carries the guarantee. The exact entry points refuse such options.
    let (result, batches, guarantee) = if f4_options.verification.monte_carlo.is_some() {
        match f4_monte_carlo(generators, order, f4_options) {
            Ok(run) => (Ok(run.basis), run.statistics.batches, Some(run.guarantee)),
            Err(error) => (Err(error), 0, None),
        }
    } else {
        let (result, statistics) = f4_reported(generators, order, f4_options);
        (result, statistics.batches, None)
    };
    let basis_time = at.elapsed();
    stages.push(("basis".to_string(), basis_time));

    let basis = match result {
        Ok(basis) => basis,
        Err(error) => {
            let status = f4_stop(error);
            return Solved {
                status,
                wall: started.elapsed(),
                stages,
            };
        }
    };

    // The invariants a cross-library check compares, extracted from the basis Zeebra returned.
    // Leading monomials are the initial ideal, which is what two correct reduced bases share.
    // #1800: the text the contract answers in is its own stage, outside `basis`.
    let at = Instant::now();
    let leading: Vec<String> = basis
        .iter()
        .map(|polynomial| polynomial.leading_monomial(order))
        .map(|monomial| crate::grobner::differential::monomial_to_string(&monomial, names))
        .collect();
    let mut invariants = Invariants::none().with_leading_monomials(leading);

    let written = basis_text(&basis, names, order, answering);
    stages.push(("text".to_string(), at.elapsed()));

    match task {
        Task::ReducedGrobnerBasis | Task::LexBasis => {
            // The quotient dimension is an invariant worth reporting whenever it is finite, and
            // `classify_ideal` is what says whether it is. A positive-dimensional ideal reports
            // none rather than zero.
            if !answering.skipping_quotient_dimension
                && classify_ideal(&basis, order) == IdealClass::ZeroDimensional
            {
                let at = Instant::now();
                // `QuotientBasis::new` and **not** a full conversion. Enumerating the standard
                // monomials is all a dimension needs; running `fglm_to_lex` for it meant a
                // *basis* row's verifiability depended on an unrelated FGLM budget, and on
                // `mq-planted-14` it did: the basis finished in 0.28 ms, the 16 384-dimensional
                // enumeration tripped the 4 096 operator cap, and the row went out with **no
                // dimension at all** — against a Singular row that reported 16 384. Nothing
                // shared is not agreement, so that row was silently unverified while looking
                // like one of a set that agreed.
                //
                // `INVARIANT_DIMENSION_CEILING` is its own bound, far above the conversion
                // default, because `FglmOptions`'s own documentation says the enumeration is
                // cheap at any such dimension and it is the entry budgets that bound memory.
                match QuotientBasis::new(&basis, order, INVARIANT_DIMENSION_CEILING) {
                    Ok(quotient) => {
                        invariants = invariants.with_quotient_dimension(quotient.dimension());
                    }
                    Err(error) => {
                        // Recorded as a stage rather than swallowed: a row whose invariant could
                        // not be computed must say so, or it reads as a row nobody checked.
                        stages.push((
                            format!("quotient-dimension UNAVAILABLE: {}", error),
                            at.elapsed(),
                        ));
                    }
                }
                // Charged as its own stage: it is work done to *report an invariant*, not part of
                // the task, and leaving it in the basis time would make this row slower than the
                // same engine asked the same question without the cross-check.
                stages.push((
                    "quotient-dimension (for the invariant)".to_string(),
                    at.elapsed(),
                ));
            }
            Solved {
                status: RunStatus::Complete(
                    Answer::from_invariants(invariants)
                        .with_basis(written)
                        .with_probabilistic(guarantee),
                ),
                // Excludes the invariant stage above, so the published figure is the task's cost.
                wall: basis_time,
                stages,
            }
        }
        Task::LexBasisByConversion | Task::UnivariateEliminant => {
            if classify_ideal(&basis, order) != IdealClass::ZeroDimensional {
                return Solved {
                    status: RunStatus::Unsupported(Unsupported::PositiveDimensional { task }),
                    wall: started.elapsed(),
                    stages,
                };
            }
            let at = Instant::now();
            let converted = fglm_to_lex_with_options(&basis, order, fglm_options);
            let conversion_time = at.elapsed();
            stages.push(("conversion".to_string(), conversion_time));

            match converted {
                Ok((lex, statistics)) => {
                    stages.push((
                        format!(
                            "conversion: route={:?}, projections={}, fallback={:?}",
                            statistics.conversion_route,
                            statistics.wiedemann_attempts,
                            statistics.wiedemann_fallback
                        ),
                        std::time::Duration::ZERO,
                    ));
                    // The lex basis's own leading monomials, which is what another engine asked
                    // for the same task would report. Not the source basis's.
                    let lex_leading: Vec<String> = lex
                        .iter()
                        .map(|p| p.leading_monomial(MonomialOrder::Lexicographic))
                        .map(|m| crate::grobner::differential::monomial_to_string(&m, names))
                        .collect();
                    let timings = statistics.timings;
                    stages.push(("conversion: dependence".to_string(), timings.dependence));
                    stages.push((
                        "conversion: border".to_string(),
                        timings.normal_forms + timings.border_symbolic,
                    ));
                    let mut invariants = Invariants::none()
                        .with_leading_monomials(lex_leading)
                        .with_quotient_dimension(statistics.quotient_dimension);
                    let mut answer_eliminant = None;

                    if task == Task::UnivariateEliminant {
                        // The eliminant is a **projection of the answer already computed**, not a
                        // second algorithm: `I ∩ k[x_n]` is generated by the one element of a
                        // reduced lex basis that involves no variable but the last, and for a
                        // zero-dimensional ideal that element exists. So this task carries no
                        // new strategy choice — which is what separates it from the solution
                        // tasks, whose refusal is about a root-finding choice being reported as
                        // a bare timing.
                        match univariate_eliminant(&lex, N - 1) {
                            Some(eliminant) => {
                                // Total degree, which for a polynomial in one variable is its
                                // degree in that variable.
                                invariants =
                                    invariants.with_eliminant_degree(eliminant.degree() as usize);
                                answer_eliminant = Some(polynomial_to_string(
                                    eliminant,
                                    names,
                                    MonomialOrder::Lexicographic,
                                ));
                            }
                            // Unreachable for a zero-dimensional ideal, and so a defect rather
                            // than a capability gap if it happens: `Failed` keeps it out of the
                            // timing evidence instead of publishing a row against a blank.
                            None => {
                                return Solved {
                                    status: RunStatus::Failed(RunFailure::Reported {
                                        message: format!(
                                            "the lex basis has no element univariate in {}, which \
                                             a zero-dimensional ideal must have",
                                            names.last().copied().unwrap_or("?")
                                        ),
                                    }),
                                    wall: started.elapsed(),
                                    stages,
                                };
                            }
                        }
                    }

                    let lex_text = basis_text(&lex, names, MonomialOrder::Lexicographic, answering);
                    let mut answer = Answer::from_invariants(invariants)
                        .with_basis(lex_text)
                        .with_probabilistic(guarantee);
                    if let Some(eliminant) = answer_eliminant {
                        answer = answer.with_eliminant(eliminant);
                    }
                    Solved {
                        status: RunStatus::Complete(answer),
                        wall: basis_time + conversion_time,
                        stages,
                    }
                }
                // **A declared budget is a limit stop, not a failure.** Recording
                // `QuotientDimensionExceeded` as `Failed` put a resource cap in the bucket
                // reserved for an engine that broke — the exact confusion this contract exists
                // to prevent, and it showed up on the first corpus sweep that reached a rung
                // over the cap. The two genuine failures are kept apart: a positive-dimensional
                // ideal is a fact about the ideal, and a source that was not a Gröbner basis is
                // a caller error.
                Err(error) => {
                    let status = fglm_stop(error, task);
                    Solved {
                        status,
                        wall: started.elapsed(),
                        stages,
                    }
                }
            }
        }
        // `batches` is read here only so that a reader can see the basis stage was genuinely
        // measured rather than reported from an unrelated run.
        _ => Solved {
            status: RunStatus::Unsupported(Unsupported::Task { task }),
            wall: started.elapsed(),
            stages: {
                let mut stages = stages;
                stages.push((format!("batches {}", batches), Duration::ZERO));
                stages
            },
        },
    }
}

/// A basis as [`Answer::basis`] carries it: [`polynomial_to_string`] per element, or under
/// [`ZeebraSolver::answering_in_msolve_layout`] msolve's layout in msolve's element order, the
/// elements shared out on `answering.workers` threads (#1824).
fn basis_text<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    names: &[&str],
    order: MonomialOrder,
    answering: Answering,
) -> Vec<String> {
    if !answering.msolve_layout {
        return basis
            .iter()
            .map(|polynomial| polynomial_to_string(polynomial, names, order))
            .collect();
    }
    let mut elements: Vec<&MultivariatePolynomial<N, F>> = basis.iter().collect();
    crate::sorting::sort_by_monomial_ascending(&mut elements, order, |polynomial| {
        polynomial.leading_monomial(order)
    });
    let job = MsolveText {
        elements: &elements,
        names,
        order,
        workers: answering.workers.min(elements.len()),
    };
    if job.workers <= 1 {
        return job.serial();
    }
    F::run_concurrent(job).unwrap_or_else(|job| job.serial())
}

/// msolve's layout of each of `elements`, in their order, on `workers` threads.
struct MsolveText<'a, const N: usize, F: FiniteField> {
    elements: &'a [&'a MultivariatePolynomial<N, F>],
    names: &'a [&'a str],
    order: MonomialOrder,
    workers: usize,
}

impl<const N: usize, F: FiniteField> MsolveText<'_, N, F> {
    fn write(&self, polynomial: &MultivariatePolynomial<N, F>) -> String {
        polynomial_to_msolve_string(polynomial, self.names, self.order)
    }

    fn serial(&self) -> Vec<String> {
        self.elements.iter().map(|p| self.write(p)).collect()
    }
}

impl<const N: usize, F: FiniteField> ConcurrentJob<F> for MsolveText<'_, N, F> {
    type Output = Vec<String>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        // Elements vary in size by orders of magnitude, so each worker takes the next unwritten
        // one rather than a fixed share.
        let next = AtomicUsize::new(0);
        let mut written: Vec<(usize, String)> = Vec::with_capacity(self.elements.len());
        for member in crate::util::team::run(self.workers, |_| {
            let mut mine = Vec::new();
            loop {
                let at = next.fetch_add(1, AtomicOrdering::Relaxed);
                let Some(polynomial) = self.elements.get(at) else {
                    return mine;
                };
                mine.push((at, self.write(polynomial)));
            }
        }) {
            written.extend(member.unwrap_or_else(|payload| std::panic::resume_unwind(payload)));
        }
        crate::sorting::sort_entries(&mut written);
        written.into_iter().map(|(_, text)| text).collect()
    }
}

fn solve_parsed<const N: usize, F: KnownOrder>(
    variables: &[String],
    system: &[String],
    order: MonomialOrder,
    task: Task,
    f4: &F4Options,
    fglm: &FglmOptions,
    answering: Answering,
) -> Result<Solved, RunFailure> {
    let names: Vec<&str> = variables.iter().map(String::as_str).collect();
    let compiled: [&str; N] = names.try_into().map_err(|_| RunFailure::Incomplete {
        detail: "no compiled dimension, which `supports` should have refused".into(),
    })?;
    let at = Instant::now();
    let generators = system
        .iter()
        .map(|text| {
            MultivariatePolynomial::parse(text, compiled).map_err(|error| RunFailure::Unparsable {
                marker: "generator".into(),
                value: format!("{}: {}", text, error),
            })
        })
        .collect::<Result<Vec<MultivariatePolynomial<N, F>>, _>>()?;
    let parse = at.elapsed();
    let mut solved = solve(&generators, &compiled, task, order, f4, fglm, answering);
    // #1800: building the ring's polynomials from the text, outside every engine stage.
    solved.stages.insert(0, ("parse".to_string(), parse));
    Ok(solved)
}

// Const-generic widths require one match arm per built-in instantiation, and each arm compiles a
// copy of F4 and FGLM. Every lib test that runs this adapter reaches every arm, which made the
// match ~210k of the lib test harness's instantiations, in a rustc that has to fit the hosted
// runner's 16 GB (#2167). So under `cfg(test)` an arm is compiled only for the widths after
// `harness`, the ones lib tests run; a lib test that reaches another fails naming this. Integration
// tests and the binaries link the library built without `cfg(test)`, with every arm.
macro_rules! dispatch {
    ($field:ty, $instance:expr, $task:expr, $f4:expr, $fglm:expr, $answering:expr,
     [$($n:literal),+ $(,)?], harness [$($h:literal),* $(,)?] $(,)?) => {{
        #[cfg(not(test))]
        let solved = match $instance.variables.len() {
            $( $n => solve_parsed::<$n, $field>(
                &$instance.variables, &$instance.system, $instance.order, $task, $f4, $fglm,
                $answering,
            ), )+
            _ => Err(RunFailure::Incomplete {
                detail: "no compiled dimension, which `supports` should have refused".into(),
            }),
        };
        #[cfg(test)]
        let solved = match $instance.variables.len() {
            $( $h => solve_parsed::<$h, $field>(
                &$instance.variables, &$instance.system, $instance.order, $task, $f4, $fglm,
                $answering,
            ), )*
            _ => Err(RunFailure::Incomplete {
                detail: "a width the lib test harness does not compile (#2167): add it after \
                         `harness` in `ZeebraSolver::dispatch`, or test it in an integration test"
                    .into(),
            }),
        };
        solved
    }};
}

impl ZeebraSolver {
    /// Parse and solve, dispatching on the characteristic and then the variable count.
    fn dispatch(
        &self,
        instance: &Instance,
        task: Task,
        f4: &F4Options,
        fglm: &FglmOptions,
        answering: Answering,
    ) -> Result<Solved, RunFailure> {
        if let Some(entry) = self
            .instantiations
            .iter()
            .find(|entry| entry.matches(instance))
        {
            return (entry.solve)(
                &instance.variables,
                &instance.system,
                instance.order,
                task,
                f4,
                fglm,
                answering,
            );
        }
        if !instance.field.is_prime_field() {
            // The built-in table is prime fields only: GF(2^k) must not reach `Zp2`.
            return Err(RunFailure::Incomplete {
                detail: "no registered extension field, which `supports` should have refused"
                    .into(),
            });
        }
        match instance.field.characteristic {
            BINARY_CHARACTERISTIC => {
                dispatch!(
                    Zp2,
                    instance,
                    task,
                    f4,
                    fglm,
                    answering,
                    [4, 5, 6, 7, 8, 9, 10],
                    harness[5],
                )
            }
            SMALL_PRIME_CHARACTERISTIC => {
                dispatch!(
                    Zp32003,
                    instance,
                    task,
                    f4,
                    fglm,
                    answering,
                    [3, 4, 5, 6, 7, 8, 9, 10, 11, 14],
                    harness [4, 5, 6],
                )
            }
            ALTERNATE_CHARACTERISTIC => dispatch!(
                PrimeFieldElement64<ALTERNATE_CHARACTERISTIC>,
                instance,
                task,
                f4,
                fglm,
                answering,
                [4, 5, 6, 7, 8, 9, 10, 11, 14],
                harness[5],
            ),
            REFERENCE_CHARACTERISTIC => dispatch!(
                PrimeFieldElement64<REFERENCE_CHARACTERISTIC>,
                instance,
                task,
                f4,
                fglm,
                answering,
                [4, 5, 6, 7, 8, 9, 10, 11, 14],
                harness [4, 5, 7, 14],
            ),
            KOALABEAR_CHARACTERISTIC => dispatch!(
                PrimeFieldElement64<KOALABEAR_CHARACTERISTIC>,
                instance,
                task,
                f4,
                fglm,
                answering,
                [5, 7, 9],
                harness [],
            ),
            18_446_744_073_709_551_557 => dispatch!(
                crate::fields::Zp18446744073709551557,
                instance,
                task,
                f4,
                fglm,
                answering,
                [2],
                harness[2],
            ),
            WIDE_64_CHARACTERISTIC => dispatch!(
                PrimeFieldElement64<WIDE_64_CHARACTERISTIC>,
                instance,
                task,
                f4,
                fglm,
                answering,
                [2, 4, 6, 10, 14],
                harness [2, 6, 10, 14],
            ),
            _ => Err(RunFailure::Incomplete {
                detail: "no compiled field, which `supports` should have refused".to_string(),
            }),
        }
    }
}

impl ExternalSolver for ZeebraSolver {
    fn id(&self) -> &str {
        "zeebra"
    }

    fn probe_version(&mut self) -> Result<ToolVersion, RunFailure> {
        // No subprocess: the version is this build's, and the commit is what a record needs to be
        // reproducible. `CARGO_PKG_VERSION` is a compile-time constant, so there is nothing to
        // fail — but the signature keeps the `Result` so that no caller has to special-case
        // Zeebra, which is the whole point of putting it behind the contract.
        //
        // The build string also names the interreduction route the options select. The commit does
        // not determine it — `InterreductionRoute` is a caller's option, so two rows taken at one
        // commit on either side of it agree on every field a ratio is checked against
        // (`problem_digest`, `task`, `limits`, `machine`, `build`) while measuring different
        // computations. #507: a board row that cannot say which route produced it is not a board
        // row the default can be decided on.
        //
        // The *option* is reported rather than the route it resolves to, because `ByOrder` resolves
        // per order and the row already carries its order. Resolving it here would mean a version
        // string that can disagree with the options the caller set.
        let route = match self.f4_options.reduction.interreduction {
            InterreductionRoute::ByOrder => "by-order",
            InterreductionRoute::Division => "division",
            InterreductionRoute::Matrix => "matrix",
        };
        // `reduce_batch_rows` is named for the same reason and is not independent of the route:
        // with batches left reduced the autoreduce matrix falls to a few hundred columns, so the
        // route's cost is a different quantity. A row naming one flag and not the other would be a
        // row whose configuration cannot be reconstructed.
        let conversion = match self.fglm_options.conversion_strategy {
            crate::grobner::fglm::ConversionStrategy::Classical => "classical",
            crate::grobner::fglm::ConversionStrategy::Adaptive => "adaptive",
            crate::grobner::fglm::ConversionStrategy::Wiedemann => "wiedemann",
        };
        Ok(
            ToolVersion::new("zeebra", env!("CARGO_PKG_VERSION")).with_build(format!(
                "in-process, same build as the harness; interreduction={}, batch-rows={}, fglm={}",
                route,
                if self.f4_options.reduction.reduce_batch_rows {
                    "reduced"
                } else {
                    "echelon"
                },
                conversion
            )),
        )
    }

    fn supports(&self, instance: &Instance, task: Task) -> Support {
        // **No weighted-order refusal here, unlike the four subprocess adapters.** Zeebra's own
        // engine computes under a weighted order (#306), and the two reasons the board could not
        // pose one are both gone: #624 verified a comparand's weighted spelling, and #625 gave the
        // order an injective tag that round-trips, so an instance carrying one has a textual
        // contract and a digest of its own. `order_is_unsupported_externally` is now about the
        // external tools, and this adapter is not one.
        //
        // A weighted row is therefore a one-engine row until a subprocess adapter follows — which
        // is the same state the univariate eliminant was in before msolve joined it, and the board
        // records a one-operand column honestly rather than refusing to hold it.
        match task {
            Task::ReducedGrobnerBasis
            | Task::LexBasis
            | Task::LexBasisByConversion
            | Task::UnivariateEliminant => {}
            // Zeebra has `solve_one`, but routing it through this adapter would mean reporting a
            // root-finding strategy choice as a bare timing, and **no comparand offers either
            // solution task at all** (the protocol §3): msolve's prime-field output is a
            // parametrization and not an enumeration (`msolve.rs` §3.5), and Singular's `solve`
            // is numerical. A column with one operand is not a comparison.
            Task::OneFiniteFieldSolution | Task::AllFiniteFieldSolutions
                if self.serving_solutions => {}
            Task::OneFiniteFieldSolution | Task::AllFiniteFieldSolutions => {
                return Support::No(Unsupported::Task { task });
            }
        }
        if task == Task::LexBasis && instance.order != MonomialOrder::Lexicographic {
            return Support::No(Unsupported::Order {
                order: instance.order,
            });
        }
        if !instance.field.is_prime_field() {
            // Only a registered binary instantiation serves an extension, and only at its modulus.
            if self
                .instantiations
                .iter()
                .any(|entry| entry.matches(instance))
            {
                return Support::Yes;
            }
            return Support::No(Unsupported::ExtensionField {
                characteristic: instance.field.characteristic,
                extension_degree: instance.field.extension_degree,
            });
        }

        let dimensions = compiled_dimensions(instance.field.characteristic);
        if !dimensions.contains(&instance.variables.len())
            && !self
                .instantiations
                .iter()
                .any(|entry| entry.matches(instance))
        {
            // **An adapter limit, not an engine limit**, and the wording has to say so: Zeebra
            // solves shapes this file does not instantiate, and a board row reading "unsupported"
            // against Zeebra would otherwise be a false statement about the engine.
            return Support::No(Unsupported::Representation {
                detail: format!(
                    "this adapter's built-in GF({}) widths are {:?}; {} variables is not built in \
                     or registered — an adapter monomorphization limit, not a limit of Zeebra's engine",
                    instance.field.characteristic,
                    dimensions,
                    instance.variables.len()
                ),
            });
        }
        Support::Yes
    }

    fn run(&mut self, instance: &Instance, task: Task, limits: &Limits) -> RunReport {
        let version = self.probe_version().ok();
        let finish = |status: RunStatus, measurement: Measurement| {
            let mut report = RunReport::new("zeebra", instance, task, limits, status, measurement);
            if let Some(version) = version.clone() {
                report = report.with_version(version);
            }
            // A caller's compiled instantiation is unavailable in the stock sweep executable.
            if self
                .instantiations
                .iter()
                .any(|entry| entry.matches(instance))
            {
                report
            } else {
                report.with_command_line(format!(
                    "cargo run --release --example competitive_sweep -- --row {} --task {}",
                    instance.name,
                    task.tag()
                ))
            }
        };

        if let Support::No(reason) = self.supports(instance, task) {
            return finish(RunStatus::Unsupported(reason), Measurement::unmeasured());
        }

        let (status, measurement) = self.finished(self.dispatch(
            instance,
            task,
            &self.f4_options_within(limits),
            &self.fglm_options_within(limits),
            self.answering_within(limits),
        ));
        finish(status, measurement)
    }
}

#[cfg(test)]
mod tests {
    use super::{compiled_dimensions, ZeebraSolver};
    use crate::grobner::external::{
        corpus::{
            instance, ALTERNATE_CHARACTERISTIC, KOALABEAR_CHARACTERISTIC, REFERENCE_CHARACTERISTIC,
            SMALL_PRIME_CHARACTERISTIC,
        },
        ExternalSolver, Limits, RssBasis, RunFailure, RunStatus, Support, Task, Unsupported,
    };
    use crate::MonomialOrder;
    use std::time::Duration;

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn limits() -> Limits {
        Limits::wall(Duration::from_secs(60))
    }

    fn custom_instance() -> crate::grobner::external::Instance {
        crate::grobner::external::Instance::new(
            "caller-gf13",
            "caller",
            crate::grobner::external::FieldSpec::prime(13),
            vec!["x".into(), "y".into()],
            vec!["x^2 - 1".into(), "y - x".into()],
            GREVLEX,
        )
    }

    // A one-worker cohort runs serial F4 even though the default dispatches up to 16 workers.
    #[test]
    fn test_one_worker_limit_runs_serial_forward_elimination() {
        use crate::grobner::ParallelForward;
        let solver = ZeebraSolver::new();
        let options = solver.f4_options_within(&limits().with_workers(1));
        assert_eq!(options.parallel.forward, ParallelForward::Serial);
    }

    // The conversion's two teams obey the worker budget too: the border batches' default asks
    // for 16, and so may a caller's Wiedemann team (#1779).
    #[test]
    fn test_worker_limit_caps_the_conversion_teams() {
        let solver = ZeebraSolver::new().with_fglm_options(
            crate::grobner::fglm::FglmOptions::default().with_wiedemann_workers(16),
        );
        assert!(solver.fglm_options.border_batch.workers > 1);
        let one = solver.fglm_options_within(&limits().with_workers(1));
        assert_eq!(one.wiedemann_workers, 1);
        assert_eq!(one.border_batch.workers, 1);
        let four = solver.fglm_options_within(&limits().with_workers(4));
        assert_eq!(four.wiedemann_workers, 4);
        assert_eq!(four.border_batch.workers, 4);
        let wide = solver.fglm_options_within(&limits().with_workers(1024));
        assert_eq!(wide, solver.fglm_options);
    }

    // #2374: the worker budget caps the size rule's dependence team as it caps a fixed one.
    #[test]
    fn test_worker_limit_caps_the_sized_dependence_team() {
        use crate::grobner::fglm::{DependenceTeam, FglmOptions};
        let solver = ZeebraSolver::new()
            .with_fglm_options(FglmOptions::default().with_sized_dependence_team(16));
        let team = |workers| {
            solver
                .fglm_options_within(&limits().with_workers(workers))
                .dependence_team
        };
        assert_eq!(team(1), DependenceTeam::Sized { workers: 1 });
        assert_eq!(team(8), DependenceTeam::Sized { workers: 8 });
        assert_eq!(team(32), DependenceTeam::Sized { workers: 16 });
    }

    // A worker budget caps the adaptive dispatch rather than being ignored or exceeded.
    #[test]
    fn test_worker_limit_caps_adaptive_and_forced_dispatch() {
        use crate::grobner::{F4Options, F4Parallel, ParallelForward};
        let within = |parallel_forward, workers| {
            ZeebraSolver::new()
                .with_f4_options(F4Options {
                    parallel: F4Parallel {
                        forward: parallel_forward,
                        ..F4Parallel::default()
                    },
                    ..F4Options::default()
                })
                .f4_options_within(&limits().with_workers(workers))
                .parallel
                .forward
        };
        let auto = |max_workers| ParallelForward::Auto { max_workers };
        assert_eq!(within(auto(16), 4), auto(4));
        assert_eq!(within(auto(16), 32), auto(16));
        assert_eq!(within(auto(0), 8), auto(8));
        assert_eq!(
            within(ParallelForward::Forced { workers: 16 }, 4),
            ParallelForward::Forced { workers: 4 }
        );
        assert_eq!(within(ParallelForward::Serial, 16), ParallelForward::Serial);
    }

    // A one-worker cohort also interns serially, although the default team is 16 (#883).
    #[test]
    fn test_one_worker_limit_runs_the_serial_symbolic_closure() {
        use crate::grobner::ParallelSymbolic;
        let options = ZeebraSolver::new().f4_options_within(&limits().with_workers(1));
        assert_eq!(options.parallel.symbolic, ParallelSymbolic::Serial);
        assert_eq!(options.parallel.symbolic.workers(), 1);
    }

    // A worker budget caps the symbolic team as it caps forward dispatch (#883).
    #[test]
    fn test_worker_limit_caps_the_symbolic_team() {
        use crate::grobner::{F4Options, F4Parallel, ParallelSymbolic};
        let within = |parallel_symbolic, workers| {
            ZeebraSolver::new()
                .with_f4_options(F4Options {
                    parallel: F4Parallel {
                        symbolic: parallel_symbolic,
                        ..F4Parallel::default()
                    },
                    ..F4Options::default()
                })
                .f4_options_within(&limits().with_workers(workers))
                .parallel
                .symbolic
        };
        let auto = |max_workers| ParallelSymbolic::Auto { max_workers };
        assert_eq!(within(auto(16), 4), auto(4));
        assert_eq!(
            within(auto(16), 4).workers(),
            4.min(crate::grobner::f4::options::available_parallelism())
        );
        assert_eq!(within(auto(16), 32), auto(16));
        assert_eq!(within(auto(0), 8), auto(8));
        assert_eq!(
            within(ParallelSymbolic::Serial, 16),
            ParallelSymbolic::Serial
        );
        assert_eq!(
            ZeebraSolver::new()
                .f4_options_within(&limits().with_workers(4))
                .parallel
                .symbolic,
            auto(4)
        );
    }

    // Registration adds a previously uncompiled field and width as a measured board row.
    #[test]
    fn test_registered_instantiation_produces_a_measured_board_row() {
        use crate::{
            fields::Zp13,
            grobner::{
                external::{CompetitiveBoard, CompetitiveRecord},
                record::Environment,
            },
        };
        let input = custom_instance();
        assert!(matches!(
            ZeebraSolver::new().supports(&input, Task::ReducedGrobnerBasis),
            Support::No(_)
        ));
        let mut solver = ZeebraSolver::new().with_instantiation::<2, Zp13>().unwrap();
        assert!(matches!(
            solver.supports(&input, Task::ReducedGrobnerBasis),
            Support::Yes
        ));
        let report = solver.run(&input, Task::ReducedGrobnerBasis, &limits());
        let RunStatus::Complete(answer) = &report.status else {
            panic!("{:?}", report.status)
        };
        assert_eq!(answer.invariants.quotient_dimension, Some(2));
        assert!(!report.measurement.wall.is_zero());
        assert!(
            report.command_line.is_none(),
            "custom rows must not name the stock sweep harness"
        );
        let mut board = CompetitiveBoard::new();
        board.add(CompetitiveRecord::of(
            &report,
            &input,
            &Environment::from_git(),
        ));
        assert!(board.rows()[0].is_timing_evidence());
    }

    // Repeated registrations keep the pair usable and extend an existing field at a missing width.
    #[test]
    fn test_registration_extends_existing_field_and_replaces_pair() {
        use crate::{
            fields::{PrimeFieldElement64, Zp32003},
            grobner::external::FieldSpec,
        };
        let mut input = custom_instance();
        input.field = FieldSpec::prime(SMALL_PRIME_CHARACTERISTIC);
        assert!(!compiled_dimensions(SMALL_PRIME_CHARACTERISTIC).contains(&2));
        let mut solver = ZeebraSolver::new()
            .with_instantiation::<2, Zp32003>()
            .unwrap()
            .with_instantiation::<2, PrimeFieldElement64<32003>>()
            .unwrap();
        let report = solver.run(&input, Task::ReducedGrobnerBasis, &limits());
        let RunStatus::Complete(answer) = report.status else {
            panic!("{:?}", report.status)
        };
        assert_eq!(answer.invariants.quotient_dimension, Some(2));
    }

    // Registration rejects zero widths, extension fields and characteristics outside the text contract.
    #[test]
    fn test_registration_rejects_unrepresentable_instantiations() {
        use crate::fields::{Bn254Fr, Gf256, Zp13};
        assert!(ZeebraSolver::new().with_instantiation::<0, Zp13>().is_err());
        assert!(ZeebraSolver::new()
            .with_instantiation::<2, Gf256>()
            .is_err());
        assert!(ZeebraSolver::new()
            .with_instantiation::<2, Bn254Fr>()
            .is_err());
    }

    // Registration preserves shape, field, task and order refusals and compiled defaults.
    #[test]
    fn test_registration_preserves_support_guards_and_defaults() {
        use crate::{fields::Zp13, grobner::external::FieldSpec};
        let solver = ZeebraSolver::new().with_instantiation::<2, Zp13>().unwrap();
        let mut input = custom_instance();
        assert!(matches!(
            solver.supports(&input, Task::OneFiniteFieldSolution),
            Support::No(Unsupported::Task { .. })
        ));
        assert!(matches!(
            solver.supports(&input, Task::LexBasis),
            Support::No(Unsupported::Order { .. })
        ));
        input.variables.push("z".into());
        assert!(matches!(
            solver.supports(&input, Task::ReducedGrobnerBasis),
            Support::No(Unsupported::Representation { .. })
        ));
        input = custom_instance();
        input.field = FieldSpec::prime(17);
        assert!(matches!(
            solver.supports(&input, Task::ReducedGrobnerBasis),
            Support::No(Unsupported::Representation { .. })
        ));
        input.field = FieldSpec::extension(13, 2, "a^2 + 2");
        assert!(matches!(
            solver.supports(&input, Task::ReducedGrobnerBasis),
            Support::No(Unsupported::ExtensionField { .. })
        ));
        let builtin = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).unwrap();
        assert!(matches!(
            solver.supports(&builtin, Task::ReducedGrobnerBasis),
            Support::Yes
        ));
    }

    // Registered solves retain configured resource limits and report invalid generator text.
    #[test]
    fn test_registration_preserves_limits_and_parse_failures() {
        use crate::fields::Zp13;
        let mut input = custom_instance();
        let mut solver = ZeebraSolver::new().with_instantiation::<2, Zp13>().unwrap();
        input.system = vec!["not_a_variable".into()];
        assert!(matches!(
            solver
                .run(&input, Task::ReducedGrobnerBasis, &limits())
                .status,
            RunStatus::Failed(crate::grobner::external::RunFailure::Unparsable { .. })
        ));
        let mut limited = ZeebraSolver::new()
            .with_instantiation::<2, Zp13>()
            .unwrap()
            .with_f4_options(crate::grobner::F4Options {
                limits: crate::grobner::F4Limits {
                    max_basis_elements: Some(0),
                    ..Default::default()
                },
                ..Default::default()
            });
        assert!(matches!(
            limited
                .run(&custom_instance(), Task::ReducedGrobnerBasis, &limits())
                .status,
            RunStatus::StoppedByLimit(_)
        ));
        let mut conversion = ZeebraSolver::new()
            .with_instantiation::<2, Zp13>()
            .unwrap()
            .with_fglm_options(crate::grobner::FglmOptions {
                max_quotient_dimension: 1,
                ..Default::default()
            });
        assert!(matches!(
            conversion
                .run(&custom_instance(), Task::LexBasisByConversion, &limits())
                .status,
            RunStatus::StoppedByLimit(_)
        ));
    }

    /// Zeebra answers a `GF(2)` Cyclic rung, and refuses a width it does not compile there as an
    /// **adapter** limit rather than an engine one.
    #[test]
    fn test_zeebra_answers_a_gf2_cyclic_rung_and_names_its_adapter_limit() {
        use crate::grobner::external::corpus::BINARY_CHARACTERISTIC;

        let cyclic = instance("cyclic-5", BINARY_CHARACTERISTIC, GREVLEX).expect("builds");
        assert_eq!(cyclic.field.characteristic, 2);
        let mut solver = ZeebraSolver::new();
        assert!(matches!(
            solver.supports(&cyclic, Task::ReducedGrobnerBasis),
            Support::Yes
        ));
        let report = solver.run(&cyclic, Task::ReducedGrobnerBasis, &limits());
        let answer = match &report.status {
            RunStatus::Complete(answer) => answer,
            other => panic!("expected Complete, got {:?}", other),
        };
        // The 70 points survive the reduction mod 2, and four external engines agree.
        assert_eq!(answer.invariants.quotient_dimension, Some(70));

        // `katsura-11` has no compiled GF(2) instantiation, because GF(2) is published for Cyclic
        // alone. The refusal must say it is this file's limit and not Zeebra's.
        let katsura = instance("katsura-11", BINARY_CHARACTERISTIC, GREVLEX).expect("builds");
        match solver.supports(&katsura, Task::ReducedGrobnerBasis) {
            Support::No(Unsupported::Representation { detail }) => assert!(
                detail.contains("adapter monomorphization limit"),
                "{}",
                detail
            ),
            other => panic!("expected an adapter-limit refusal, got {:?}", other),
        }
    }

    /// Zeebra answers a corpus rung with a basis and the invariants a cross-check compares.
    #[test]
    fn test_zeebra_answers_a_corpus_rung_with_invariants() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        let report = solver.run(&katsura, Task::ReducedGrobnerBasis, &limits());

        let answer = match &report.status {
            RunStatus::Complete(answer) => answer,
            other => panic!("expected Complete, got {:?}", other),
        };
        assert!(answer.basis.as_ref().is_some_and(|b| !b.is_empty()));
        assert!(answer.invariants.leading_monomials.is_some());
        // 8 = 2^(n-1) at n = 3, which is Katsura's published quotient dimension. Asserting the
        // literature's number rather than whatever this run produced is what makes the row a
        // check on Zeebra rather than a recording of it.
        assert_eq!(
            answer.invariants.quotient_dimension,
            Some(8),
            "katsura-4's quotient dimension is 8"
        );
        assert!(report.status.is_timing_evidence());
        assert_eq!(report.solver, "zeebra");
    }

    /// #1824: the command line's answer is the board's basis, in msolve's layout and msolve's
    /// element order, the same on one worker or four; the invariant is left off only when asked.
    #[test]
    fn test_the_msolve_layout_is_the_same_basis_in_msolves_order() {
        use crate::{fields::PrimeFieldElement64, MultivariatePolynomial};
        type F = PrimeFieldElement64<REFERENCE_CHARACTERISTIC>;
        let answer = |solver: ZeebraSolver, task: Task, order, workers: usize| {
            let rung = instance("katsura-5", REFERENCE_CHARACTERISTIC, order).expect("builds");
            let report = solver
                .clone()
                .run(&rung, task, &limits().with_workers(workers));
            match report.status {
                RunStatus::Complete(answer) => answer,
                other => panic!("expected Complete, got {:?}", other),
            }
        };
        let names = ["x1", "x2", "x3", "x4", "x5"];
        let parse = |text: &String| -> MultivariatePolynomial<5, F> {
            MultivariatePolynomial::parse(text, names).expect("parses")
        };
        let lex = MonomialOrder::Lexicographic;
        for (task, order, printed) in [
            (Task::ReducedGrobnerBasis, GREVLEX, GREVLEX),
            (Task::LexBasisByConversion, GREVLEX, lex),
        ] {
            let board = answer(ZeebraSolver::new(), task, order, 1);
            let command = ZeebraSolver::new()
                .answering_in_msolve_layout()
                .skipping_the_quotient_dimension();
            let serial = answer(command.clone(), task, order, 1);
            let parallel = answer(command, task, order, 4);
            let (serial_basis, board_basis) = (serial.basis.unwrap(), board.basis.unwrap());
            assert_eq!(Some(&serial_basis), parallel.basis.as_ref(), "{:?}", task);
            assert_eq!(
                serial.invariants.leading_monomials,
                board.invariants.leading_monomials
            );
            assert!(board.invariants.quotient_dimension.is_some());
            let expected_dimension = match task {
                Task::ReducedGrobnerBasis => None,
                _ => board.invariants.quotient_dimension,
            };
            assert_eq!(serial.invariants.quotient_dimension, expected_dimension);

            let mut written: Vec<_> = serial_basis.iter().map(parse).collect();
            let leading: Vec<_> = written
                .iter()
                .map(|p| p.leading_monomial(printed))
                .collect();
            assert!(leading
                .windows(2)
                .all(|w| printed.cmp(&w[0], &w[1]).is_lt()));
            for (text, polynomial) in serial_basis.iter().zip(&written) {
                assert!(text.starts_with("1*"), "{}", text);
                let again = super::polynomial_to_msolve_string(polynomial, &names, printed);
                assert_eq!(&again, text);
            }
            let mut contract: Vec<_> = board_basis.iter().map(parse).collect();
            let key = |p: &MultivariatePolynomial<5, F>| p.leading_monomial(printed);
            written.sort_by(|a, b| printed.cmp(&key(a), &key(b)));
            contract.sort_by(|a, b| printed.cmp(&key(a), &key(b)));
            assert_eq!(written, contract, "{:?}", task);
        }
    }

    /// The eliminant task is served, as the projection of a lex basis it is.
    ///
    /// #465's premise: the refusal said "no comparand offers the task at all", and two do — msolve
    /// serves it below `MAX_CHARACTERISTIC_ELIMINANT` and Singular has a dedicated arm. So the
    /// eliminant was the only task the board defines with two external engines and no in-crate
    /// operand, which is a corroboration gain that could not become a row.
    #[test]
    fn test_zeebra_serves_the_eliminant_task_from_the_lex_basis() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        assert_eq!(
            solver.supports(&katsura, Task::UnivariateEliminant),
            Support::Yes
        );

        let report = solver.run(&katsura, Task::UnivariateEliminant, &limits());
        let answer = match &report.status {
            RunStatus::Complete(answer) => answer,
            other => panic!("expected Complete, got {:?}", other),
        };

        // Katsura-4's published quotient dimension is 8, and the ideal is radical and in shape
        // position, so its eliminant has that degree. Asserting the literature's number is what
        // makes this a check rather than a recording — and it is the invariant msolve and Singular
        // can now be compared against.
        assert_eq!(answer.invariants.quotient_dimension, Some(8));
        assert_eq!(answer.invariants.eliminant_degree, Some(8));

        // Univariate in the last variable of the instance's order, which is what the other two
        // engines report. `x1` must not appear anywhere in it.
        let eliminant = answer.eliminant.as_deref().expect("an eliminant");
        assert!(eliminant.contains("x4"), "{}", eliminant);
        for name in &katsura.variables[..katsura.variables.len() - 1] {
            assert!(
                !eliminant.contains(name.as_str()),
                "{} mentions {}",
                eliminant,
                name
            );
        }
        assert!(report.status.is_timing_evidence());
    }

    /// Each refused task carries its own reason, and the eliminant is no longer among them.
    ///
    /// The grouping #465 is about bundled four tasks behind one comment that held for three of
    /// them. The two solution tasks and the witness stay refused for reasons that are still true.
    #[test]
    fn test_the_remaining_refusals_are_the_three_that_have_a_reason() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let solver = ZeebraSolver::new();
        for task in [Task::OneFiniteFieldSolution, Task::AllFiniteFieldSolutions] {
            assert_eq!(
                solver.supports(&katsura, task),
                Support::No(Unsupported::Task { task }),
                "{:?} should still be refused",
                task
            );
            assert_eq!(
                solver
                    .clone()
                    .serving_solution_tasks()
                    .supports(&katsura, task),
                Support::Yes,
                "{:?} should be served on request",
                task
            );
        }
        for task in [
            Task::ReducedGrobnerBasis,
            Task::LexBasisByConversion,
            Task::UnivariateEliminant,
        ] {
            assert_eq!(solver.supports(&katsura, task), Support::Yes, "{:?}", task);
        }
    }

    // #1336: with `monte_carlo` set the basis tasks run `f4_monte_carlo`, and the answer carries
    // the guarantee it was computed under. Without it every answer is exact and carries none.
    #[test]
    fn test_a_monte_carlo_answer_carries_its_guarantee() {
        use crate::grobner::{F4Options, F4Verification, MonteCarloZeros, SeedSource};
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let answer =
            |solver: &mut ZeebraSolver, task| match solver.run(&katsura, task, &limits()).status {
                RunStatus::Complete(answer) => answer,
                other => panic!("{:?}: expected Complete, got {:?}", task, other),
            };
        let mut exact = ZeebraSolver::new();
        let mut screened = ZeebraSolver::new().with_f4_options(F4Options {
            verification: F4Verification {
                monte_carlo: Some(MonteCarloZeros::new(7)),
                ..F4Verification::default()
            },
            ..F4Options::default()
        });
        for task in [
            Task::ReducedGrobnerBasis,
            Task::LexBasisByConversion,
            Task::UnivariateEliminant,
        ] {
            let (exact, screened) = (answer(&mut exact, task), answer(&mut screened, task));
            assert_eq!(exact.probabilistic, None, "{:?}", task);
            let guarantee = screened.probabilistic.expect("a guarantee");
            assert_eq!(guarantee.seed, 7, "{:?}", task);
            assert_eq!(guarantee.seed_source, SeedSource::Fixed, "{:?}", task);
            assert!(
                guarantee.wrong_output_bound() <= 0.5_f64.powi(32),
                "{:?}",
                task
            );
            assert_eq!(screened.basis, exact.basis, "{:?}", task);
            assert_eq!(screened.eliminant, exact.eliminant, "{:?}", task);
        }
    }

    // #1336: a one-point solve takes `monte_carlo` as `SolveOptions::monte_carlo`, whose point is
    // checked by substitution, and an all-points solve stays exact; neither is refused.
    #[test]
    fn test_monte_carlo_options_reach_the_point_solvers() {
        use crate::grobner::{F4Options, F4Verification, MonteCarloZeros};
        let input = crate::grobner::external::Instance::new(
            "two-points",
            "caller",
            crate::grobner::external::FieldSpec::prime(REFERENCE_CHARACTERISTIC),
            vec!["x1".into(), "x2".into(), "x3".into(), "x4".into()],
            vec![
                "x1^2 - 1".into(),
                "x2 - x1".into(),
                "x3 - 2".into(),
                "x4 + x1".into(),
            ],
            GREVLEX,
        );
        let mut solver = ZeebraSolver::new()
            .serving_solution_tasks()
            .with_f4_options(F4Options {
                verification: F4Verification {
                    monte_carlo: Some(MonteCarloZeros::new(7)),
                    ..F4Verification::default()
                },
                ..F4Options::default()
            });
        for (task, count) in [
            (Task::OneFiniteFieldSolution, 1),
            (Task::AllFiniteFieldSolutions, 2),
        ] {
            let RunStatus::Complete(answer) = solver.run(&input, task, &limits()).status else {
                panic!("{:?}", task)
            };
            assert_eq!(answer.solutions.map(|s| s.len()), Some(count), "{:?}", task);
            assert_eq!(answer.probabilistic, None, "{:?}: a point is exact", task);
        }
    }

    // The command-line solver opts in to the solution tasks; the board's default refusal stands.
    #[test]
    fn test_solution_tasks_are_served_only_when_opted_in() {
        let input = crate::grobner::external::Instance::new(
            "two-points",
            "caller",
            crate::grobner::external::FieldSpec::prime(REFERENCE_CHARACTERISTIC),
            vec!["x1".into(), "x2".into(), "x3".into(), "x4".into()],
            vec![
                "x1^2 - 1".into(),
                "x2 - x1".into(),
                "x3 - 2".into(),
                "x4 + x1".into(),
            ],
            GREVLEX,
        );
        let mut solver = ZeebraSolver::new().serving_solution_tasks();
        let report = solver.run(&input, Task::AllFiniteFieldSolutions, &limits());
        let RunStatus::Complete(answer) = report.status else {
            panic!("{:?}", report.status)
        };
        let mut solutions = answer.solutions.expect("solutions reported");
        solutions.sort();
        let minus_one = (REFERENCE_CHARACTERISTIC - 1).to_string();
        assert_eq!(
            solutions,
            vec![
                vec!["1".to_string(), "1".into(), "2".into(), minus_one.clone()],
                vec![minus_one.clone(), minus_one, "2".into(), "1".into()],
            ]
        );

        let report = solver.run(&input, Task::OneFiniteFieldSolution, &limits());
        // #1803: the point task's reply carries its stages inside the `solve` total, after the
        // adapter's own `parse` (#1800).
        let names: Vec<&str> = report
            .measurement
            .stages
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert_eq!(
            names,
            [
                "parse",
                "solve",
                "solve: basis",
                "solve: operators",
                "solve: sequence",
                "solve: dependence",
                "solve: extraction",
                "solve: check"
            ]
        );
        let stage = |name: &str| report.measurement.stages.iter().find(|(n, _)| n == name);
        assert!(stage("solve: basis").unwrap().1 > Duration::ZERO);
        assert!(stage("solve: check").unwrap().1 > Duration::ZERO);
        let RunStatus::Complete(answer) = report.status else {
            panic!("{:?}", report.status)
        };
        assert_eq!(answer.solutions.map(|found| found.len()), Some(1));

        let mut inconsistent = input.clone();
        inconsistent.system.push("x3 - 3".into());
        let report = solver.run(&inconsistent, Task::AllFiniteFieldSolutions, &limits());
        let RunStatus::Complete(answer) = report.status else {
            panic!("{:?}", report.status)
        };
        assert_eq!(answer.solutions, Some(Vec::new()));
    }

    // Every built-in pair the listing names is one `supports` accepts.
    #[test]
    fn test_the_built_in_listing_matches_what_is_supported() {
        let listing = ZeebraSolver::built_in_instantiations();
        assert!(listing.contains(&(
            REFERENCE_CHARACTERISTIC,
            &[4, 5, 6, 7, 8, 9, 10, 11, 14][..]
        )));
        for (characteristic, widths) in listing {
            assert_eq!(compiled_dimensions(characteristic), widths);
        }
    }

    // A built-in width left out of the lib test harness fails naming #2167 rather than solving.
    #[test]
    fn test_a_width_outside_the_harness_fails_naming_the_harness() {
        let koalabear = crate::grobner::external::Instance::new(
            "koalabear-5",
            "harness",
            crate::grobner::external::FieldSpec::prime(KOALABEAR_CHARACTERISTIC),
            (1..=5).map(|i| format!("x{i}")).collect(),
            (1..=5).map(|i| format!("x{i} - {i}")).collect(),
            GREVLEX,
        );
        let mut solver = ZeebraSolver::new();
        assert_eq!(
            solver.supports(&koalabear, Task::ReducedGrobnerBasis),
            Support::Yes
        );
        match solver
            .run(&koalabear, Task::ReducedGrobnerBasis, &limits())
            .status
        {
            RunStatus::Failed(RunFailure::Incomplete { detail }) => {
                assert!(detail.contains("#2167"), "{}", detail)
            }
            other => panic!("expected the harness refusal, got {:?}", other),
        }
    }

    /// The eliminant is refused on a positive-dimensional ideal, as a fact about the ideal.
    #[test]
    fn test_the_eliminant_is_unsupported_on_a_positive_dimensional_ideal() {
        use crate::grobner::external::{FieldSpec, Instance};

        // One equation in four variables: a hypersurface, so there is no univariate eliminant.
        let positive = Instance::new(
            "one-equation",
            "synthetic",
            FieldSpec {
                characteristic: REFERENCE_CHARACTERISTIC,
                extension_degree: 1,
                name: format!("GF({REFERENCE_CHARACTERISTIC})"),
                defining_polynomial: None,
            },
            (1..=4).map(|i| format!("x{i}")).collect(),
            vec!["x1*x2+x3".to_string()],
            GREVLEX,
        );
        let mut solver = ZeebraSolver::new();
        match &solver
            .run(&positive, Task::UnivariateEliminant, &limits())
            .status
        {
            RunStatus::Unsupported(Unsupported::PositiveDimensional { task }) => {
                assert_eq!(*task, Task::UnivariateEliminant);
            }
            other => panic!("expected a positive-dimensional refusal, got {:?}", other),
        }
    }

    /// The projection takes the generator that is univariate in *every* term, not in its leader.
    ///
    /// The silent wrong answer this rules out: a generator whose leading monomial is a power of
    /// the last variable can still carry lower terms in other variables, and reporting it as an
    /// eliminant would be wrong in a way that looks right.
    #[test]
    fn test_the_projection_rejects_a_generator_that_is_univariate_only_in_its_leader() {
        use super::univariate_eliminant;
        use crate::fields::PrimeFieldElement64;
        use crate::MultivariatePolynomial;

        type F = PrimeFieldElement64<REFERENCE_CHARACTERISTIC>;
        let names = ["x1", "x2"];
        // `x2^3 + x1` leads on `x2^3` under lex with x1 > x2? No — lex puts x1 first, so this is
        // chosen for its *shape*: it has a term in x1 and so is not an eliminant whatever leads.
        let decoy =
            MultivariatePolynomial::<2, F>::parse("x2^3+x1", names).expect("the decoy parses");
        let genuine =
            MultivariatePolynomial::<2, F>::parse("x2^2+1", names).expect("the eliminant parses");

        assert!(univariate_eliminant(std::slice::from_ref(&decoy), 1).is_none());
        assert_eq!(
            univariate_eliminant(&[decoy, genuine.clone()], 1),
            Some(&genuine)
        );
    }

    /// An interreduction time stop is reported as a wall clock, not as a capability cap.
    ///
    /// The regression this guards is a silent one. The error match has an `other =>` arm that
    /// reports `LimitStop::ToolCap`, so a time stop the arms do not name is recorded as a limit of
    /// the **engine** rather than of the clock — and #369 is about to populate a board from these
    /// records. `limit_name()` returning `max_wall_time` is not enough on its own, because the
    /// match is on the variant and not on the name.
    ///
    /// The squares of four distinct variables have pairwise coprime leading monomials, so the
    /// product criterion takes every pair, the batch loop never runs, and the stop can only come
    /// from final interreduction (#395).
    #[test]
    fn test_an_interreduction_time_stop_is_a_wall_clock_not_a_tool_cap() {
        use crate::grobner::external::{FieldSpec, Instance, LimitStop};
        use crate::grobner::{F4Limits, F4Options};

        let coprime = Instance::new(
            "coprime-pair",
            "synthetic",
            FieldSpec {
                characteristic: REFERENCE_CHARACTERISTIC,
                extension_degree: 1,
                name: format!("GF({REFERENCE_CHARACTERISTIC})"),
                defining_polynomial: None,
            },
            // Four variables, because the adapter compiles [4, 5, 6, 7, 10, 14] at this
            // characteristic and a two-variable instance is refused before the engine is reached.
            (1..=4).map(|i| format!("x{i}")).collect(),
            (1..=4).map(|i| format!("x{i}^2")).collect(),
            GREVLEX,
        );

        let mut solver = ZeebraSolver::new().with_f4_options(F4Options {
            limits: F4Limits {
                max_wall_time: Some(Duration::ZERO),
                ..F4Limits::default()
            },
            ..F4Options::default()
        });
        let report = solver.run(&coprime, Task::ReducedGrobnerBasis, &limits());

        match &report.status {
            RunStatus::StoppedByLimit(LimitStop::WallClock { limit, elapsed }) => {
                assert_eq!(*limit, Duration::ZERO);
                assert!(*elapsed >= *limit);
            }
            RunStatus::StoppedByLimit(LimitStop::ToolCap { detail }) => {
                panic!("an interreduction time stop was filed as a capability cap: {detail}")
            }
            other => panic!("expected a wall-clock stop, got {other:?}"),
        }
    }

    /// A conversion's memory-ceiling stop is a limit stop that names `memory_ceiling`, not a failure.
    #[test]
    fn test_a_conversion_memory_stop_is_a_limit_that_names_the_ceiling() {
        use crate::grobner::external::LimitStop;
        use crate::grobner::{FglmError, FglmStage};

        let stop = FglmError::MemoryCeilingExceeded {
            stage: FglmStage::ClassicalWalk,
            resident_bytes: 49 << 30,
            limit: 48 << 30,
            ceiling: 64 << 30,
        };
        match super::fglm_stop(stop, Task::ReducedGrobnerBasis) {
            RunStatus::StoppedByLimit(LimitStop::ToolCap { detail }) => {
                assert!(detail.ends_with("(memory_ceiling)"), "{detail}");
            }
            other => panic!("expected a limit stop, got {other:?}"),
        }
    }

    /// Zeebra's quotient dimensions agree with the literature's on three corpus rungs.
    ///
    /// The cross-library check's strength rests on these invariants being right, so they are
    /// checked against **published** values rather than against a previous run of this code:
    /// Katsura-n has `2^(n-1)` solutions and cyclic-5 has 70. An engine agreeing with itself
    /// proves nothing.
    #[test]
    fn test_the_reported_invariants_agree_with_published_values() {
        for (name, published) in [("katsura-4", 8), ("katsura-5", 16), ("cyclic-5", 70)] {
            let built = instance(name, REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
            let report = ZeebraSolver::new().run(&built, Task::ReducedGrobnerBasis, &limits());
            let answer = match &report.status {
                RunStatus::Complete(answer) => answer,
                other => panic!("{} gave {:?}", name, other),
            };
            assert_eq!(
                answer.invariants.quotient_dimension,
                Some(published),
                "{}'s quotient dimension disagrees with the published value",
                name
            );
        }
    }

    /// The small-prime corpus identity solves, and reports the **same** published invariants.
    ///
    /// Two things at once. Zeebra reaches `GF(32003)` through `Zp32003`, a 32-bit Montgomery field
    /// rather than the 64-bit path the reference prime uses, so this is the only test that the
    /// adapter's new dispatch arm is wired at all. And the quotient dimension is an invariant of
    /// the *ideal's geometry*, which does not depend on the prime for these families — so a
    /// small-prime row disagreeing with the reference row's `D` would mean a generator, not a
    /// field, had changed.
    #[test]
    fn test_the_small_prime_rungs_solve_and_report_the_same_invariants() {
        for (name, published) in [("katsura-5", 16), ("katsura-6", 32), ("cyclic-5", 70)] {
            let built = instance(name, SMALL_PRIME_CHARACTERISTIC, GREVLEX).expect("builds");
            assert_eq!(built.field.characteristic, SMALL_PRIME_CHARACTERISTIC);
            let report = ZeebraSolver::new().run(&built, Task::ReducedGrobnerBasis, &limits());
            let answer = match &report.status {
                RunStatus::Complete(answer) => answer,
                other => panic!("{} over GF(32003) gave {:?}", name, other),
            };
            assert_eq!(
                answer.invariants.quotient_dimension,
                Some(published),
                "{} over GF(32003) disagrees with the published quotient dimension",
                name
            );
        }
    }

    /// The version probe reports this build, so a row is attributable to a commit.
    #[test]
    fn test_the_version_probe_reports_this_build() {
        let version = ZeebraSolver::new().probe_version().expect("in-process");
        assert_eq!(version.tool, "zeebra");
        assert_eq!(version.version, env!("CARGO_PKG_VERSION"));
    }

    /// The version probe records the selected `InterreductionRoute`, so two rows taken at one
    /// commit on either side of it are distinguishable in the board file.
    #[test]
    fn test_the_version_probe_records_the_interreduction_route() {
        use crate::grobner::{F4Options, F4Reduction, InterreductionRoute};

        // Both flags named rather than inherited: `F4Options::default()` carries
        // `reduce_batch_rows: true` since #575, so a control taken from it would couple this
        // test's expected string to a default that is allowed to move.
        let probe = |route, reduce_batch_rows| {
            ZeebraSolver::new()
                .with_f4_options(F4Options {
                    reduction: F4Reduction {
                        interreduction: route,
                        reduce_batch_rows,
                        ..F4Reduction::default()
                    },
                    ..F4Options::default()
                })
                .with_fglm_options(crate::grobner::FglmOptions {
                    conversion_strategy: crate::grobner::fglm::ConversionStrategy::Classical,
                    ..crate::grobner::FglmOptions::default()
                })
                .probe_version()
                .expect("in-process")
        };

        for (route, expected) in [
            (InterreductionRoute::ByOrder, "by-order"),
            (InterreductionRoute::Division, "division"),
            (InterreductionRoute::Matrix, "matrix"),
        ] {
            assert_eq!(
                probe(route, false).build.as_deref(),
                Some(
                    format!(
                        "in-process, same build as the harness; \
                         interreduction={expected}, batch-rows=echelon, fglm=classical"
                    )
                    .as_str()
                )
            );
        }

        // The second flag is named too, because the two interact: with batches left reduced the
        // autoreduce matrix the route chooses over is a few hundred columns rather than ~8 000.
        assert_eq!(
            probe(InterreductionRoute::Division, true).build.as_deref(),
            Some(
                "in-process, same build as the harness; \
                 interreduction=division, batch-rows=reduced, fglm=classical"
            )
        );

        assert_ne!(
            probe(InterreductionRoute::Division, false).to_string(),
            probe(InterreductionRoute::Matrix, false).to_string()
        );
    }

    // The version records the conversion strategy independently of the F4 configuration.
    #[test]
    fn test_the_version_probe_records_the_conversion_strategy() {
        use crate::grobner::fglm::{ConversionStrategy, FglmOptions};
        for (strategy, expected) in [
            (ConversionStrategy::Classical, "classical"),
            (ConversionStrategy::Adaptive, "adaptive"),
            (ConversionStrategy::Wiedemann, "wiedemann"),
        ] {
            let version = ZeebraSolver::new()
                .with_fglm_options(FglmOptions {
                    conversion_strategy: strategy,
                    ..FglmOptions::default()
                })
                .probe_version()
                .unwrap();
            assert!(version.build.unwrap().contains(&format!("fglm={expected}")));
        }
    }

    /// No memory figure unless the caller declares this process is doing one row.
    ///
    /// `VmHWM` is process-wide, so in a multi-row process it is a ceiling over all of them. The
    /// figure is withheld rather than approximated.
    #[test]
    fn test_no_memory_figure_unless_the_process_is_doing_one_row() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");

        let mut shared = ZeebraSolver::new();
        let report = shared.run(&katsura, Task::ReducedGrobnerBasis, &limits());
        assert_eq!(report.measurement.peak_rss_bytes, None);
        assert_eq!(report.measurement.rss_basis, RssBasis::Unavailable);

        let mut sole = ZeebraSolver::new().measuring_one_row();
        let report = sole.run(&katsura, Task::ReducedGrobnerBasis, &limits());
        if cfg!(target_os = "linux") {
            assert!(report.measurement.peak_rss_bytes.is_some());
            assert_eq!(report.measurement.rss_basis, RssBasis::SelfHighWater);
        }
    }

    /// A conversion row charges the basis and the conversion as separate stages.
    ///
    /// The report's stage attribution depends on this split: a total is not actionable.
    #[test]
    fn test_a_conversion_row_splits_basis_from_conversion() {
        let katsura = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        let report = solver.run(&katsura, Task::LexBasisByConversion, &limits());
        assert!(
            matches!(report.status, RunStatus::Complete(_)),
            "{:?}",
            report.status
        );

        let names: Vec<&str> = report
            .measurement
            .stages
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();
        assert!(names.contains(&"basis"), "{:?}", names);
        assert!(names.contains(&"conversion"), "{:?}", names);
        assert!(
            names
                .iter()
                .any(|n| n.starts_with("conversion: dependence")),
            "the lex walk is the stage the report attributes the gap to: {:?}",
            names
        );
    }

    /// A basis row reports its quotient dimension even where a *conversion* would be refused.
    ///
    /// The defect this guards cost a real row its invariant. `mq-planted-14`'s basis finishes in
    /// 0.28 ms, but its quotient is 16 384-dimensional, and the dimension was being obtained by
    /// running a full `fglm_to_lex` — which trips the 4 096 conversion cap. So the row went out
    /// with **no dimension at all**, against a Singular row that reported 16 384, and
    /// `Invariants::agree` compares only fields both sides carry: nothing shared is not agreement,
    /// so the row was silently unverified while sitting in a table of rows that agreed.
    ///
    /// A dimension needs the standard monomials enumerated and nothing else, so it gets its own
    /// far higher ceiling and a basis row's verifiability no longer depends on a conversion budget.
    #[test]
    fn test_a_basis_row_reports_its_dimension_above_the_conversion_cap() {
        let built = instance("mq-planted-14", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        let report = solver.run(&built, Task::ReducedGrobnerBasis, &limits());

        let answer = match &report.status {
            RunStatus::Complete(answer) => answer,
            other => panic!("the basis itself succeeds: {:?}", other),
        };
        assert_eq!(
            answer.invariants.quotient_dimension,
            Some(16_384),
            "the basis row must carry the dimension Singular also reports"
        );

        // And the conversion on the same rung is still refused, by the conversion's own budget.
        let conversion = solver.run(&built, Task::LexBasisByConversion, &limits());
        assert!(
            matches!(conversion.status, RunStatus::StoppedByLimit(_)),
            "{:?}",
            conversion.status
        );
    }

    /// An FGLM budget is a **limit stop**, not a failure, so no ratio can use its time.
    ///
    /// Found on the first corpus sweep that reached a rung over the default cap:
    /// `mq-planted-14` has a 16 384-dimensional quotient against `FglmOptions`'s default of 4 096,
    /// and the row was being recorded as `Failed` — putting a declared budget in the bucket
    /// reserved for an engine that broke. `StoppedByLimit` is the honest outcome and, unlike
    /// `Failed`, it is also what keeps the row out of a speedup.
    #[test]
    fn test_an_fglm_budget_is_a_limit_stop_and_not_a_failure() {
        let built = instance("mq-planted-14", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        let report = solver.run(&built, Task::LexBasisByConversion, &limits());

        match &report.status {
            RunStatus::StoppedByLimit(stop) => {
                let detail = stop.to_string();
                assert!(detail.contains("dimension"), "{}", detail);
            }
            other => panic!(
                "a declared quotient-dimension budget must be a limit stop, got {:?}",
                other
            ),
        }
        assert!(
            !report.status.is_timing_evidence(),
            "a limit stop is a lower bound, never a measurement"
        );
    }

    /// Raising the dimension cap surfaces the **memory** budget, by name.
    ///
    /// This is what the test above's stop being a *cap* actually looks like, and #623 is why it is
    /// written this way rather than asserting the rung completes.
    ///
    /// `max_quotient_dimension` is documented as "not the limit that bounds memory ... the
    /// pre-enumeration tripwire", with `max_span_entries` and `max_span_bytes` as the real bound —
    /// see [`RECOMMENDED_MAX_QUOTIENT_DIMENSION`]. `mq-planted-14`'s quotient dimension is 16 384,
    /// and `largest_quotient_dimension_within(RECOMMENDED_MAX_SPAN_ENTRIES)` is **3 162**, so the
    /// rung is 5.2x outside the memory envelope *by design*. **No setting of the tripwire can admit
    /// it**; only disabling the memory budget could, and that `D^2 + D(D+1)` is 536 887 296 cells
    /// — about 4 GB over a 64-bit prime field.
    ///
    /// So the property worth pinning is the one the two-layer design promises and a caller hitting
    /// these caps depends on: raise the tripwire and the *next* cap announces itself, naming
    /// itself, still as a limit stop rather than a failure. The original test asserted completion
    /// instead, which was true only in the window between the corpus growing this rung and
    /// `b2283f1e` adding the dependence-test budget — it has failed ever since, invisibly, because
    /// it was `#[ignore]`d.
    ///
    /// **Not ignored any more.** It was marked "needs minutes and gigabytes", which described the
    /// conversion it no longer reaches: the span budget is checked from `D` before anything is
    /// allocated, so this runs in about 0.2 s. An ignored test is not evidence, which was #623's
    /// complaint; this one now runs in CI.
    #[test]
    fn test_raising_the_dimension_cap_surfaces_the_memory_budget() {
        use crate::grobner::fglm::{
            largest_quotient_dimension_within, RECOMMENDED_MAX_SPAN_ENTRIES,
        };

        // The premise, asserted rather than asserted-in-prose: this rung is outside the memory
        // envelope whatever the tripwire says, so a test expecting completion could not pass.
        const DIMENSION: usize = 16_384;
        let admissible = largest_quotient_dimension_within(RECOMMENDED_MAX_SPAN_ENTRIES);
        assert!(
            DIMENSION > admissible,
            "this rung's dimension {} is within the span budget's {}, so the test no longer \
             describes the situation it was written for",
            DIMENSION,
            admissible
        );

        let built = instance("mq-planted-14", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new().with_fglm_options(crate::grobner::FglmOptions {
            max_quotient_dimension: 32_768,
            ..crate::grobner::FglmOptions::default()
        });
        let report = solver.run(&built, Task::LexBasisByConversion, &limits());

        match &report.status {
            RunStatus::StoppedByLimit(stop) => {
                let detail = stop.to_string();
                // The span budget, not the dimension cap the test above gets.
                assert!(
                    detail.contains("dependence test"),
                    "the stop should now name the dependence-test budget: {}",
                    detail
                );
                // The cell count is `D^2 + D(D+1)`, which is what makes this a fact about the
                // dimension rather than a number to be re-copied when something drifts.
                let cells = DIMENSION * DIMENSION + DIMENSION * (DIMENSION + 1);
                assert!(
                    detail.contains(&cells.to_string()),
                    "the stop should carry the {} cells this dimension needs: {}",
                    cells,
                    detail
                );
                assert!(
                    detail.contains(&RECOMMENDED_MAX_SPAN_ENTRIES.to_string()),
                    "the stop should carry the limit it crossed: {}",
                    detail
                );
            }
            other => panic!(
                "raising the dimension cap should surface the next cap as a limit stop, got {:?}",
                other
            ),
        }
        assert!(
            !report.status.is_timing_evidence(),
            "a limit stop is a lower bound, never a measurement"
        );
    }

    /// A positive-dimensional ideal cannot be converted, and that is a fact about the ideal.
    ///
    /// `cyclic-4` is the corpus's positive-dimensional rung. The outcome is `Unsupported`, not a
    /// failure, and carries no time — so it cannot enter a ratio.
    #[test]
    fn test_conversion_of_a_positive_dimensional_ideal_is_unsupported() {
        let cyclic = instance("cyclic-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new();
        let report = solver.run(&cyclic, Task::LexBasisByConversion, &limits());
        assert!(
            matches!(
                report.status,
                RunStatus::Unsupported(Unsupported::PositiveDimensional {
                    task: Task::LexBasisByConversion
                })
            ),
            "{:?}",
            report.status
        );
        assert!(!report.status.is_timing_evidence());
    }

    /// An uncompiled dimension is refused as an **adapter** limit, naming itself as one.
    ///
    /// A board row reading "unsupported" against Zeebra must not be read as a limit of the engine,
    /// which solves plenty of shapes this file does not instantiate.
    #[test]
    fn test_an_uncompiled_dimension_names_itself_an_adapter_limit() {
        let mut wide = instance("katsura-4", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        // The narrowest width this adapter does **not** compile, found rather than written: the
        // compiled set grows with the ladder, and a literal here went stale the moment #424 added
        // the widths 8 to 11.
        let uncompiled = (1..)
            .find(|width| !compiled_dimensions(REFERENCE_CHARACTERISTIC).contains(width))
            .expect("some width is uncompiled");
        wide.variables = (1..=uncompiled).map(|i| format!("x{}", i)).collect();

        match ZeebraSolver::new().supports(&wide, Task::ReducedGrobnerBasis) {
            Support::No(Unsupported::Representation { detail }) => {
                assert!(detail.contains("adapter"), "{}", detail);
                assert!(
                    detail.contains("not a limit of Zeebra's engine"),
                    "{}",
                    detail
                );
            }
            other => panic!("expected an adapter-limit refusal, got {:?}", other),
        }
    }

    // Every new public-family identity is representable by the ordinary Zeebra comparison adapter.
    #[test]
    fn test_public_family_widths_are_supported() {
        for case in crate::grobner::external::public_corpus::CASES {
            let input =
                crate::grobner::external::public_corpus::instance(case.name, 32003, GREVLEX)
                    .unwrap();
            assert_eq!(
                ZeebraSolver::new().supports(&input, Task::ReducedGrobnerBasis),
                Support::Yes,
                "{}",
                case.name
            );
        }
    }

    // Each field compiles exactly the widths required by its legacy and opt-in public families.
    #[test]
    fn test_each_field_compiles_the_dimensions_its_families_need() {
        use std::collections::BTreeSet;
        // Derived from the ladder rather than written out, so a rung added at a new width fails
        // here until the adapter compiles it — which is the coupling a hard-coded list hid.
        for characteristic in [REFERENCE_CHARACTERISTIC, SMALL_PRIME_CHARACTERISTIC] {
            let mut needed: BTreeSet<usize> = crate::grobner::external::corpus::ladder()
                .into_iter()
                .filter_map(|entry| instance(entry.name, characteristic, GREVLEX))
                .filter(|built| built.field.characteristic == characteristic)
                .map(|built| built.variable_count())
                .collect();
            needed.extend(
                crate::grobner::external::public_corpus::CASES
                    .iter()
                    .filter_map(|case| {
                        crate::grobner::external::public_corpus::instance(
                            case.name,
                            characteristic,
                            GREVLEX,
                        )
                    })
                    .map(|input| input.variable_count()),
            );
            let compiled: BTreeSet<usize> = compiled_dimensions(characteristic)
                .iter()
                .copied()
                .collect();
            assert_eq!(
                compiled, needed,
                "GF({}) compiles {:?} where the ladder needs {:?}",
                characteristic, compiled, needed
            );
        }
        // The alternate prime carries the same families, and is the only field at which an
        // eliminant comparison against msolve exists at all (#465).
        assert_eq!(
            compiled_dimensions(ALTERNATE_CHARACTERISTIC),
            compiled_dimensions(REFERENCE_CHARACTERISTIC)
        );
        // Every prime the corpus generates the const-generic families over has a compiled arm, so
        // a corpus prime added there cannot leave Zeebra as the one engine with no operand.
        for characteristic in crate::grobner::external::corpus::GENERATED_CHARACTERISTICS {
            assert!(
                !compiled_dimensions(characteristic).is_empty(),
                "GF({}) is a generated corpus prime with no compiled Zeebra arm",
                characteristic
            );
        }
        assert!(compiled_dimensions(65521).is_empty());
    }

    /// A wall-clock limit produces a limit stop, not a failure, and carries no publishable time.
    #[test]
    fn test_a_wall_clock_limit_is_a_limit_stop() {
        let katsura = instance("katsura-7", REFERENCE_CHARACTERISTIC, GREVLEX).expect("builds");
        let mut solver = ZeebraSolver::new().with_f4_options(crate::grobner::F4Options {
            limits: crate::grobner::F4Limits {
                // A budget nothing can meet, so the cooperative check fires on the first boundary.
                max_wall_time: Some(Duration::from_nanos(1)),
                ..crate::grobner::F4Limits::default()
            },
            ..crate::grobner::F4Options::default()
        });
        let report = solver.run(&katsura, Task::ReducedGrobnerBasis, &limits());
        assert!(
            matches!(report.status, RunStatus::StoppedByLimit(_)),
            "{:?}",
            report.status
        );
        assert!(
            !report.status.is_timing_evidence(),
            "a limit stop is a lower bound, never a measurement"
        );
    }
}
