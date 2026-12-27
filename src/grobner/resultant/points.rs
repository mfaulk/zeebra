//! From the eliminant to a verified point: roots, back-substitution, lift, verification (#2482).
//!
//! The parent module returns an eliminant and says of itself that nothing in it decides a
//! candidate is a solution: `Res_y(f, g)(a) = 0` is **necessary** for a common root with `x = a`,
//! not sufficient. This module is the rest of the route, and its contract is *necessary, then
//! verified*: every base-field root of the eliminant is a candidate first coordinate, every
//! base-field common root of the specialized pair at it is a candidate point, and a candidate
//! becomes a point only after it has been evaluated in the system it came from. A candidate that
//! fails is counted in [`ResultantPointCounts::rejected`], never dropped silently.
//!
//! # What each stage establishes
//!
//! - **Roots.** The distinct base-field roots of the eliminant, by the existing root finder, with
//!   their multiplicities. Roots in an extension are not sought: they are not base-field points.
//! - **Back-substitution.** At a root `a`, `f(a, y)` and `g(a, y)` are univariate, and their
//!   common roots are the roots of their gcd. A leading coefficient that vanishes at `a` drops the
//!   degree of the specialization, and the gcd does not care: it is the same degree drop the
//!   kernels' `formal_sylvester_determinant` corrects for, met here where it is harmless. A gcd of
//!   degree zero means the eliminant's root came from an extension root or from both leading
//!   coefficients vanishing, and the fibre is empty. Both specializations vanishing identically
//!   means the line `x = a` lies in the variety, and that is refused as positive-dimensional
//!   rather than returned as any finite set of points.
//! - **Lift and verify.** A point of the pair is lifted through the slice's substitution to the
//!   full system by [`AffineElimination::lift`] and checked against **every original generator**
//!   by [`satisfies`]. The pair the resultant was taken of is two generators; the others are
//!   constraints the candidate may fail, and that is what the rejected count is for.
//!
//! # Outcomes and budgets
//!
//! [`ResultantPoints`] has the shape [`SliceOutcome`] has: verified points, no base-field point,
//! or a stop. A stop is a resource verdict, never an answer about the variety. The budgets are
//! inputs, [`ResultantBudget`], and unlimited unless set. A refusal — an input the route cannot
//! take — is a [`ResultantError`].
//!
//! **Opt-in.** Nothing dispatches here; `solve_slice` and the solve entry points are unchanged.
//! Package D's read calls [`resultant_points`] or [`resultant_points_on_slice`] once per row.
//!
//! [`SliceOutcome`]: crate::grobner::transform::SliceOutcome
//! [`AffineElimination::lift`]: crate::grobner::transform::AffineElimination::lift

use std::{
    fmt::{Display, Formatter},
    time::{Duration, Instant},
};

use rand::{CryptoRng, RngCore};

use super::{
    consecutive_route, sylvester_setup, DeterminantKernel, EarlyTermination, ResultantError,
    ResultantOptions, ResultantStages,
};
use crate::{
    grobner::transform::{eliminate_affine, satisfies, Specialization},
    poly::{gcd, roots, Polynomial, UnivariatePolynomial},
    KnownOrder, MultivariatePolynomial,
};

/// Limits on one run of the point route. Every field is unlimited unless set.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ResultantBudget {
    /// Wall clock the sampling may take; checked between batches of determinants.
    pub deadline: Option<Duration>,

    /// Sylvester determinants the sampling may evaluate, off-domain checks excluded.
    pub max_samples: Option<usize>,

    /// Bytes the determinant stage may hold, forecast before the first determinant from the
    /// matrix order, the kernel and the concurrency ([`forecast_bytes`]).
    pub max_bytes: Option<usize>,
}

impl ResultantBudget {
    /// No limit on anything.
    pub const UNLIMITED: Self = Self {
        deadline: None,
        max_samples: None,
        max_bytes: None,
    };

    /// The same budget with a wall-clock limit on the sampling.
    pub fn with_deadline(mut self, deadline: Duration) -> Self {
        self.deadline = Some(deadline);
        self
    }

    /// The same budget with a limit on the determinants evaluated.
    pub fn with_max_samples(mut self, max_samples: usize) -> Self {
        self.max_samples = Some(max_samples);
        self
    }

    /// The same budget with a limit on the forecast memory of the determinant stage.
    pub fn with_max_bytes(mut self, max_bytes: usize) -> Self {
        self.max_bytes = Some(max_bytes);
        self
    }
}

/// Which budget stopped the route, and where.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResultantStop {
    /// The sampling crossed [`ResultantBudget::deadline`].
    Deadline {
        /// The limit.
        limit: Duration,
        /// Wall clock at the stop.
        elapsed: Duration,
        /// Determinants evaluated by then.
        samples: usize,
    },

    /// The next batch would take the sampling past [`ResultantBudget::max_samples`].
    Samples {
        /// The limit.
        limit: usize,
        /// Determinants evaluated by then.
        taken: usize,
        /// Determinants the proven bound would need, `degree_bound + 1`.
        proven: usize,
    },

    /// The forecast footprint of the determinant stage exceeds [`ResultantBudget::max_bytes`].
    /// Decided before any determinant is evaluated.
    Memory {
        /// The limit.
        limit: usize,
        /// The forecast.
        forecast: usize,
    },
}

impl Display for ResultantStop {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Deadline {
                limit,
                elapsed,
                samples,
            } => write!(
                f,
                "deadline of {limit:?} crossed at {elapsed:?} after {samples} determinants"
            ),
            Self::Samples {
                limit,
                taken,
                proven,
            } => write!(
                f,
                "sample budget of {limit} would be crossed after {taken} determinants \
                 ({proven} prove the bound)"
            ),
            Self::Memory { limit, forecast } => {
                write!(f, "forecast {forecast} bytes exceeds the budget of {limit}")
            }
        }
    }
}

/// What the route established about the system a row came from.
///
/// **Only [`Self::Verified`] says anything about the variety**, and it says it by construction:
/// every point in it was evaluated in the original generators before it was admitted. The other
/// variants are facts about this run — on a slice, about the slice, exactly as
/// [`SliceOutcome`](crate::grobner::transform::SliceOutcome) warns.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ResultantPoints<const N: usize, F: KnownOrder> {
    /// Every base-field point the route found, each verified against the original system.
    /// Never empty: no point is [`Self::NoBaseFieldPoint`].
    Verified(Vec<[F; N]>),

    /// The eliminant and the back-substitution produced no verified base-field point.
    ///
    /// The eliminant may have had base-field roots whose fibres are empty over the base field,
    /// and candidates may have been rejected; [`ResultantPointCounts`] says which.
    NoBaseFieldPoint,

    /// A generator reduced to a nonzero constant: the slice is inconsistent and has no point
    /// over any extension either.
    Inconsistent,

    /// A budget was crossed. Not an answer.
    Stopped(ResultantStop),
}

impl<const N: usize, F: KnownOrder> ResultantPoints<N, F> {
    /// The verified points, if there are any.
    pub fn points(&self) -> Option<&[[F; N]]> {
        match self {
            Self::Verified(points) => Some(points),
            _ => None,
        }
    }

    /// Whether this outcome says anything about the original system. True only for
    /// [`Self::Verified`].
    pub fn is_evidence_about_the_original_system(&self) -> bool {
        matches!(self, Self::Verified(_))
    }
}

/// What the stages after the eliminant did, as counts and times.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ResultantPointCounts {
    /// Degree of the eliminant, zero for a constant.
    pub eliminant_degree: usize,
    /// Distinct base-field roots of the eliminant.
    pub roots: usize,
    /// Roots whose specialized pair has no common base-field root: the eliminant vanished for an
    /// extension root or a vanishing leading coefficient, and the root was a candidate only.
    pub empty_fibres: usize,
    /// Points of the pair produced by back-substitution, before lifting and verification.
    pub candidates: usize,
    /// Candidates that did not satisfy the original system after lifting.
    pub rejected: usize,
    /// Candidates that did, and were returned.
    pub verified: usize,
    /// Time in the root finder, multiplicities included.
    pub root_finding: Duration,
    /// Time specializing the pair at each root and taking the gcd and its roots.
    pub back_substitution: Duration,
    /// Time lifting and evaluating every candidate in the original system.
    pub verification: Duration,
}

/// One row, end to end.
#[derive(Clone, Debug)]
pub struct ResultantPointReport<const N: usize, F: KnownOrder> {
    /// What was established.
    pub outcome: ResultantPoints<N, F>,
    /// The eliminant's stage costs, when the eliminant was reached.
    pub stages: Option<ResultantStages>,
    /// The base-field roots of the eliminant with their multiplicities, when it was reached.
    pub eliminant_roots: Vec<(F, usize)>,
    /// The later stages' counts and times.
    pub counts: ResultantPointCounts,
}

/// How the point route runs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ResultantPointOptions {
    /// How the eliminant is sampled: kernel, concurrency, off-domain checks, early termination.
    pub resultant: ResultantOptions,
    /// What the run may spend.
    pub budget: ResultantBudget,
    /// Which of the pair's two variables the resultant eliminates, 0 or 1. The surviving
    /// variable carries the eliminant.
    pub eliminate: usize,
}

impl Default for ResultantPointOptions {
    fn default() -> Self {
        Self {
            resultant: ResultantOptions::default(),
            budget: ResultantBudget::UNLIMITED,
            eliminate: 1,
        }
    }
}

impl ResultantPointOptions {
    /// The same options sampling the eliminant under `resultant`.
    pub fn with_resultant(mut self, resultant: ResultantOptions) -> Self {
        self.resultant = resultant;
        self
    }

    /// The same options under `budget`.
    pub fn with_budget(mut self, budget: ResultantBudget) -> Self {
        self.budget = budget;
        self
    }

    /// The same options eliminating variable `eliminate` of the pair.
    ///
    /// # Panics
    /// If `eliminate` is not 0 or 1.
    pub fn eliminating(mut self, eliminate: usize) -> Self {
        assert!(eliminate < 2, "a bivariate pair has variables 0 and 1");
        self.eliminate = eliminate;
        self
    }
}

/// Bytes the determinant stage is forecast to hold, for the memory budget.
///
/// The dense kernel's `crout_lu_pivoting` holds `L`, `U`, `P` and a clone beside the
/// `order²` matrix, per worker; the remainder-sequence kernels hold two coefficient vectors per
/// worker. Every route holds the samples and their abscissae. A forecast, not a measurement: it
/// exists so a row that cannot fit is refused before it starts, as `ConversionInfeasible` refuses
/// a walk.
pub fn forecast_bytes<F: KnownOrder>(
    matrix_order: usize,
    degree_bound: usize,
    options: &ResultantOptions,
) -> usize {
    let element = std::mem::size_of::<F>();
    let workers = options.concurrency.max(1);
    let per_worker = match options.kernel {
        DeterminantKernel::Dense => 4 * matrix_order * matrix_order * element,
        DeterminantKernel::Euclidean | DeterminantKernel::HalfGcd => {
            2 * (matrix_order + 1) * element
        }
    };
    per_worker * workers + 2 * (degree_bound + 1) * element
}

/// The resultant route on a two-variable pair, to a verified point set.
///
/// `pair` is exactly two polynomials in two variables. The resultant eliminates
/// `options.eliminate`; the eliminant's base-field roots are back-substituted, and every
/// candidate is evaluated in both polynomials before it is returned. The report carries the
/// eliminant's [`ResultantStages`] and the later stages' counts, so a development read has one
/// call per row.
///
/// # Errors
/// [`ResultantError::NotAPair`] unless `pair` has two members; [`ResultantError::IdenticallyZero`]
/// when the pair shares a factor in the eliminated variable; [`ResultantError::PositiveDimensionalFibre`]
/// when both polynomials vanish on a whole line `x = a`; and the sampling's own errors.
///
/// ```
/// use rand::{prelude::StdRng, SeedableRng};
/// use zeebra::{
///     fields::Zp2147483647,
///     grobner::resultant::{resultant_points, ResultantPointOptions, ResultantPoints},
///     FiniteField, MultivariatePolynomial,
/// };
///
/// type F = Zp2147483647;
/// let pair: Vec<MultivariatePolynomial<2, F>> = ["y - x", "y^2 - 4"]
///     .iter()
///     .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
///     .collect();
/// let report = resultant_points(
///     &pair,
///     &ResultantPointOptions::default(),
///     &mut StdRng::seed_from_u64(1),
/// )
/// .unwrap();
/// let points = report.outcome.points().unwrap();
/// assert_eq!(points.len(), 2);
/// assert!(points.contains(&[F::new(2), F::new(2)]));
/// assert!(points.contains(&[-F::new(2), -F::new(2)]));
/// assert_eq!(report.counts.rejected, 0);
/// ```
pub fn resultant_points<F: KnownOrder + Send + Sync, R: RngCore + CryptoRng>(
    pair: &[MultivariatePolynomial<2, F>],
    options: &ResultantPointOptions,
    rng: &mut R,
) -> Result<ResultantPointReport<2, F>, ResultantError> {
    if pair.len() != 2 {
        return Err(ResultantError::NotAPair {
            generators: pair.len(),
        });
    }
    let mut counts = ResultantPointCounts::default();
    let mut rejected = 0usize;
    let verify = |candidate: &[F; 2]| satisfies(pair, candidate);
    let outcome = route(
        &pair[0],
        &pair[1],
        options,
        &mut counts,
        &mut |candidate| {
            if verify(&candidate) {
                Some(candidate)
            } else {
                rejected += 1;
                None
            }
        },
        rng,
    )?;
    counts.rejected = rejected;
    Ok(finish(outcome, counts))
}

/// The resultant route on a slice of a larger system, lifted back and verified against it.
///
/// `slice.apply(system)` substitutes the fixed values and appends the pins `x_i − a_i`;
/// [`eliminate_affine`] then removes every variable an affine generator determines — the pinned
/// ones and any the substitution made affine — and the two survivors are projected to a pair.
/// The resultant is taken of the first two projected generators with positive degree in the
/// eliminated variable; every projected generator and every original one takes part in the
/// verification, because a candidate is lifted by [`AffineElimination::lift`] and evaluated in
/// `system` as given.
///
/// On a slice the outcome is about the slice: see
/// [`SliceOutcome`](crate::grobner::transform::SliceOutcome) for why an empty slice is not
/// evidence about the system.
///
/// # Errors
/// [`ResultantError::NotBivariate`] unless exactly two variables survive the affine
/// elimination; [`ResultantError::NotAPair`] unless two projected generators involve the
/// eliminated variable; otherwise as [`resultant_points`].
///
/// [`AffineElimination::lift`]: crate::grobner::transform::AffineElimination::lift
pub fn resultant_points_on_slice<
    const N: usize,
    F: KnownOrder + Send + Sync,
    R: RngCore + CryptoRng,
>(
    system: &[MultivariatePolynomial<N, F>],
    slice: &Specialization<N, F>,
    options: &ResultantPointOptions,
    rng: &mut R,
) -> Result<ResultantPointReport<N, F>, ResultantError> {
    let sliced = slice.apply(system);
    let (reduced, elimination) = eliminate_affine(&sliced);
    let surviving = elimination.kept().len();
    if surviving != 2 {
        return Err(ResultantError::NotBivariate { surviving });
    }
    let projected: Vec<MultivariatePolynomial<2, F>> = elimination
        .project::<2>(&reduced)
        .expect("exactly two variables survive")
        .into_iter()
        .filter(|p| !p.is_zero())
        .collect();
    if projected.iter().any(|p| p.is_constant()) {
        // A generator reduced to a nonzero constant: `1` is in the ideal of the slice.
        return Ok(ResultantPointReport {
            outcome: ResultantPoints::Inconsistent,
            stages: None,
            eliminant_roots: Vec::new(),
            counts: ResultantPointCounts::default(),
        });
    }
    let eliminate = options.eliminate;
    let mut involving = projected.iter().filter(|p| degree_in(p, eliminate) > 0);
    let (Some(f), Some(g)) = (involving.next(), involving.next()) else {
        return Err(ResultantError::NotAPair {
            generators: projected
                .iter()
                .filter(|p| degree_in(p, eliminate) > 0)
                .count(),
        });
    };

    let mut counts = ResultantPointCounts::default();
    let mut rejected = 0usize;
    let outcome = route(
        f,
        g,
        options,
        &mut counts,
        &mut |candidate| {
            let point = elimination
                .lift::<2>(&candidate)
                .expect("the projection kept two variables");
            let pinned = slice
                .fixed()
                .iter()
                .all(|(index, value)| point[*index] == *value);
            if pinned && satisfies(system, &point) {
                Some(point)
            } else {
                rejected += 1;
                None
            }
        },
        rng,
    )?;
    counts.rejected = rejected;
    Ok(finish(outcome, counts))
}

/// Degree of `p` in variable `index`.
fn degree_in<F: KnownOrder>(p: &MultivariatePolynomial<2, F>, index: usize) -> u32 {
    p.terms()
        .keys()
        .map(|monomial| monomial.exponents()[index])
        .max()
        .unwrap_or(0)
}

/// What [`route`] hands back before the counts are closed.
struct Routed<const N: usize, F: KnownOrder> {
    outcome: ResultantPoints<N, F>,
    stages: Option<ResultantStages>,
    eliminant_roots: Vec<(F, usize)>,
}

fn finish<const N: usize, F: KnownOrder>(
    routed: Routed<N, F>,
    counts: ResultantPointCounts,
) -> ResultantPointReport<N, F> {
    ResultantPointReport {
        outcome: routed.outcome,
        stages: routed.stages,
        eliminant_roots: routed.eliminant_roots,
        counts,
    }
}

/// Eliminant, roots, back-substitution, then `admit` on each candidate of the pair.
///
/// `admit` lifts and verifies: it returns the point to keep, or `None` for a rejected candidate,
/// and counts the rejections itself. Shared by the pair and slice entry points so the algebra is
/// written once and only the lift differs.
fn route<const N: usize, F: KnownOrder + Send + Sync, R: RngCore + CryptoRng>(
    f: &MultivariatePolynomial<2, F>,
    g: &MultivariatePolynomial<2, F>,
    options: &ResultantPointOptions,
    counts: &mut ResultantPointCounts,
    admit: &mut dyn FnMut([F; 2]) -> Option<[F; N]>,
    rng: &mut R,
) -> Result<Routed<N, F>, ResultantError> {
    let eliminate = options.eliminate;
    assert!(eliminate < 2, "a bivariate pair has variables 0 and 1");
    let keep = 1 - eliminate;
    let (fc, gc, degree_bound) = sylvester_setup(f, g, eliminate)?;
    let matrix_order = fc.len() + gc.len() - 2;

    // Memory is forecast before the first determinant, so a row that cannot fit never starts.
    if let Some(limit) = options.budget.max_bytes {
        let forecast = forecast_bytes::<F>(matrix_order, degree_bound, &options.resultant);
        if forecast > limit {
            return Ok(Routed {
                outcome: ResultantPoints::Stopped(ResultantStop::Memory { limit, forecast }),
                stages: None,
                eliminant_roots: Vec::new(),
            });
        }
    }

    // The sampling, under the deadline and the sample budget, checked between batches.
    let started = Instant::now();
    let budget = options.budget;
    let proven = degree_bound + 1;
    let mut stop: Option<ResultantStop> = None;
    let mut allow = |taken: usize, next: usize| -> bool {
        if let Some(limit) = budget.deadline {
            let elapsed = started.elapsed();
            if elapsed > limit {
                stop = Some(ResultantStop::Deadline {
                    limit,
                    elapsed,
                    samples: taken,
                });
                return false;
            }
        }
        if let Some(limit) = budget.max_samples {
            if taken + next > limit {
                stop = Some(ResultantStop::Samples {
                    limit,
                    taken,
                    proven,
                });
                return false;
            }
        }
        true
    };
    let batch = options
        .resultant
        .early_termination
        .map_or(EarlyTermination::DEFAULT_BATCH, |rule| rule.batch)
        .max(options.resultant.concurrency);
    let sampled = consecutive_route(
        &fc,
        &gc,
        degree_bound,
        options.resultant,
        options.resultant.early_termination,
        batch,
        &mut allow,
    )?;
    let Some((eliminant, stages)) = sampled else {
        return Ok(Routed {
            outcome: ResultantPoints::Stopped(stop.expect("a refused batch names its budget")),
            stages: None,
            eliminant_roots: Vec::new(),
        });
    };

    if eliminant.is_zero() {
        return Err(ResultantError::IdenticallyZero);
    }
    counts.eliminant_degree = eliminant.degree() as usize;

    // Roots of the eliminant over the base field, with multiplicities.
    let at = Instant::now();
    let eliminant_roots: Vec<(F, usize)> = roots(&eliminant, rng)
        .into_iter()
        .map(|a| (a, multiplicity(&eliminant, a)))
        .collect();
    counts.root_finding = at.elapsed();
    counts.roots = eliminant_roots.len();

    // Back-substitution: the common roots in the eliminated variable at each root.
    let at = Instant::now();
    let mut candidates: Vec<[F; 2]> = Vec::new();
    for (a, _) in &eliminant_roots {
        let fa = specialize_at(&fc, *a);
        let ga = specialize_at(&gc, *a);
        if fa.is_zero() && ga.is_zero() {
            return Err(ResultantError::PositiveDimensionalFibre);
        }
        let common = gcd(&fa, &ga);
        // A constant gcd, or one whose roots all lie in an extension: the eliminant vanished at
        // `a` for a common root that is not a base-field point.
        let fibre = if common.degree() == 0 {
            Vec::new()
        } else {
            roots(&common, rng)
        };
        if fibre.is_empty() {
            counts.empty_fibres += 1;
            continue;
        }
        for b in fibre {
            let mut candidate = [F::zero(); 2];
            candidate[keep] = *a;
            candidate[eliminate] = b;
            candidates.push(candidate);
        }
    }
    counts.back_substitution = at.elapsed();
    counts.candidates = candidates.len();

    // Lift and verify: the only step that licenses calling a candidate a point.
    let at = Instant::now();
    let verified: Vec<[F; N]> = candidates.into_iter().filter_map(admit).collect();
    counts.verification = at.elapsed();
    counts.verified = verified.len();

    let outcome = if verified.is_empty() {
        ResultantPoints::NoBaseFieldPoint
    } else {
        ResultantPoints::Verified(verified)
    };
    Ok(Routed {
        outcome,
        stages: Some(stages),
        eliminant_roots,
    })
}

/// `p(a, ·)`: the coefficient polynomials evaluated at `a`, as a univariate polynomial in the
/// eliminated variable. Trailing zeros are trimmed by the constructor, which is where a vanishing
/// leading coefficient drops the degree.
fn specialize_at<F: KnownOrder>(
    coefficients: &[UnivariatePolynomial<F>],
    a: F,
) -> UnivariatePolynomial<F> {
    let values: Vec<F> = coefficients.iter().map(|c| c.eval(&a)).collect();
    UnivariatePolynomial::new(&values)
}

/// How many times `x − a` divides `p`. At least one for a root.
fn multiplicity<F: KnownOrder>(p: &UnivariatePolynomial<F>, a: F) -> usize {
    let linear = UnivariatePolynomial::new(&[-a, F::one()]);
    let mut remaining = p.clone();
    let mut count = 0usize;
    // A nonzero constant divided by `x − a` leaves itself as the remainder, which ends the loop.
    while !remaining.is_zero() {
        let (quotient, remainder) = remaining.div_with_remainder(&linear);
        if !remainder.is_zero() {
            break;
        }
        count += 1;
        remaining = quotient;
    }
    count
}

#[cfg(test)]
#[path = "points_tests.rs"]
mod tests;
