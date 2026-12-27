//! Bounded point search by substitution, without a Gröbner basis.

use super::Specialization;
use crate::{
    grobner::first_point::{Certificate, Complete, Stop},
    poly::roots,
    FiniteField, KnownOrder, MultivariatePolynomial, UnivariatePolynomial,
};
use rand::{CryptoRng, RngCore};
use std::collections::HashMap;

/// A slice is available only on an inconclusive stop. Apply it to the input
/// to continue that branch. Its emptiness says nothing about other branches.
#[derive(Debug)]
pub struct Propagation<const N: usize, F: FiniteField> {
    pub outcome: Complete<N, F>,
    pub slice: Option<Specialization<N, F>>,
    /// Extra branches created beyond the first child of each split.
    pub forks: usize,
}

fn support<const N: usize, F: FiniteField>(
    row: &MultivariatePolynomial<N, F>,
) -> impl Iterator<Item = usize> + '_ {
    row.terms().keys().flat_map(|m| m.support().map(|(i, _)| i))
}

/// A generator as (variable, exponent) lists. A dense monomial carries one exponent a variable,
/// so reading a row of the input costs its terms times `N`; a reduction of this copy costs the
/// nonzero exponents only (#2329).
struct SparseRow<F> {
    /// Each term's coefficient and where its factors end in `powers`.
    terms: Vec<(F, usize)>,
    powers: Vec<(usize, u32)>,
}

impl<F: FiniteField> SparseRow<F> {
    fn new<const N: usize>(row: &MultivariatePolynomial<N, F>) -> Self {
        let mut terms = Vec::with_capacity(row.terms().len());
        let mut powers = Vec::new();
        for (m, &coefficient) in row.terms() {
            powers.extend(m.support());
            terms.push((coefficient, powers.len()));
        }
        Self { terms, powers }
    }

    fn iter(&self) -> impl Iterator<Item = (F, &[(usize, u32)])> + '_ {
        let mut start = 0;
        self.terms.iter().map(move |&(coefficient, end)| {
            let factors = &self.powers[start..end];
            start = end;
            (coefficient, factors)
        })
    }
}

#[derive(Clone)]
struct Branch<F> {
    values: Vec<Option<F>>,
    remaining: Vec<usize>,
    ready: Vec<usize>,
    choices: Vec<(usize, Vec<F>)>,
    // Only rows with newly assigned variables can lose support by cancellation.
    dirty: Vec<bool>,
}

impl<F: FiniteField> Branch<F> {
    fn assign(&mut self, i: usize, value: F, incident: &[Vec<usize>]) {
        debug_assert!(self.values[i].is_none());
        self.values[i] = Some(value);
        for &row in &incident[i] {
            self.remaining[row] -= 1;
            if self.remaining[row] == 1 {
                self.ready.push(row);
            }
            self.dirty[row] = self.remaining[row] > 1;
        }
    }

    fn slice<const N: usize>(&self) -> Specialization<N, F> {
        let fixed: Vec<_> = self
            .values
            .iter()
            .enumerate()
            .filter_map(|(i, x)| x.map(|v| (i, v)))
            .collect();
        Specialization::new(&fixed).expect("distinct input coordinates")
    }
}

// Fold equal terms after substitution, including cancellation of every
// occurrence of a variable. Never densify a large sparse exponent.
enum Step<F> {
    Wait,
    TooLarge,
    /// Extracting the roots would pass the work limit.
    OverLimit,
    Dead,
    Choices(usize, Vec<F>),
}

fn reduce<F: KnownOrder, R: RngCore + CryptoRng>(
    row: &SparseRow<F>,
    values: &[Option<F>],
    rng: &mut R,
    work_left: u64,
    work: &mut u64,
) -> Step<F> {
    let mut terms = HashMap::new();
    for (coefficient, factors) in row.iter() {
        let mut c = coefficient;
        let mut powers = Vec::new();
        for &(i, e) in factors {
            if let Some(x) = values[i] {
                c *= x.pow(u128::from(e));
                if c.is_zero() {
                    break;
                }
            } else {
                powers.push((i, e));
            }
        }
        if !c.is_zero() {
            *terms.entry(powers).or_insert(F::zero()) += c;
        }
    }
    let mut variable = None;
    let mut degree = 0;
    for (powers, c) in &terms {
        if c.is_zero() {
            continue;
        }
        for &(i, e) in powers {
            if variable.replace(i).is_some_and(|v| v != i) {
                return Step::Wait;
            }
            degree = degree.max(e);
        }
    }
    let Some(i) = variable else {
        return if terms.values().all(|x| x.is_zero()) {
            Step::Wait
        } else {
            Step::Dead
        };
    };
    if degree > 4096 {
        return Step::TooLarge;
    }
    let mut coefficients = vec![F::zero(); degree as usize + 1];
    for (powers, c) in terms {
        if !c.is_zero() {
            coefficients[powers.first().map_or(0, |&(_, e)| e as usize)] = c;
        }
    }
    if degree == 1 {
        return Step::Choices(i, vec![-coefficients[0] * coefficients[1].inverse()]);
    }
    // Root extraction is charged at the square of the degree, the size of one multiplication
    // modulo the polynomial, so that a high-degree generator cannot hide from the limit.
    let cost = u64::from(degree) * u64::from(degree);
    if cost > work_left {
        return Step::OverLimit;
    }
    *work += cost;
    let choices = roots(&UnivariatePolynomial::new(&coefficients), rng);
    if choices.is_empty() {
        Step::Dead
    } else {
        Step::Choices(i, choices)
    }
}

/// Seek a verified point by repeatedly solving equations in one remaining variable.
///
/// A split into k roots costs k - 1 of the shared `max_forks` allowance.
/// Univariate degrees above 4096 are skipped to bound dense root extraction.
/// Only exhaustion of every case by contradiction certifies absence.
pub fn propagate<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    max_forks: usize,
    rng: &mut R,
) -> Propagation<N, F> {
    propagate_until(system, max_forks, rng, || false)
}

pub(crate) fn propagate_until<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    max_forks: usize,
    rng: &mut R,
    expired: impl Fn() -> bool,
) -> Propagation<N, F> {
    propagate_metered(system, max_forks, rng, u64::MAX, 1, expired).0
}

/// The input's term count, the unit [`propagate_metered`]'s work is counted in.
pub(crate) fn term_count<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> u64 {
    system.iter().map(|row| row.terms().len() as u64).sum()
}

/// [`propagate_until`] under a work limit, returning the work spent beside the result.
///
/// Work is counted in term evaluations: building the incidence lists costs each row's terms
/// once, each reduction of a row costs its terms again, and extracting the roots of a
/// generator of degree `d > 1` in its one variable costs `d^2`. The count depends on the system,
/// `max_forks` and the order roots are returned in, and on no clock, so with `max_forks = 0`,
/// where no root is ever chosen between, a system stops at the same place on every machine. A
/// reduction that would pass `work_limit` is not started and the result is
/// `Unknown(Stop::BoundReached)`. The scan that finds no generator in one variable, and the
/// final substitution of a candidate into every generator, are not counted: each is at most one
/// pass over the input.
///
/// Those two passes over the dense input, the sparse copy of each generator and the final
/// substitution, run on a team of `workers` (#2339); the result and the work are those of one.
pub(crate) fn propagate_metered<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    max_forks: usize,
    rng: &mut R,
    work_limit: u64,
    workers: usize,
    expired: impl Fn() -> bool,
) -> (Propagation<N, F>, u64) {
    let mut work = 0u64;
    let limits = Limits {
        max_forks,
        work_limit,
        workers,
    };
    let result = metered(system, limits, rng, &mut work, expired);
    (result, work)
}

/// What bounds one metered propagation, and the team its dense passes run on.
#[derive(Clone, Copy)]
struct Limits {
    max_forks: usize,
    work_limit: u64,
    workers: usize,
}

/// The sparse copies of `rows`, on a team of `workers` where the field can cross threads.
fn sparse_rows<const N: usize, F: FiniteField>(
    rows: &[MultivariatePolynomial<N, F>],
    workers: usize,
) -> Vec<SparseRow<F>> {
    if workers > 1 && rows.len() > 1 {
        if let Ok(copies) = F::run_concurrent(Copies { rows, workers }) {
            return copies;
        }
    }
    rows.iter().map(SparseRow::new).collect()
}

struct Copies<'a, const N: usize, F: FiniteField> {
    rows: &'a [MultivariatePolynomial<N, F>],
    workers: usize,
}

impl<const N: usize, F: FiniteField> crate::fields::ConcurrentJob<F> for Copies<'_, N, F> {
    type Output = Vec<SparseRow<F>>;

    fn run(self) -> Self::Output
    where
        F: Send + Sync,
    {
        crate::util::team::map(self.workers, self.rows.len(), |index| {
            SparseRow::new(&self.rows[index])
        })
    }
}

fn metered<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    system: &[MultivariatePolynomial<N, F>],
    limits: Limits,
    rng: &mut R,
    work: &mut u64,
    expired: impl Fn() -> bool,
) -> Propagation<N, F> {
    let Limits {
        max_forks,
        work_limit,
        workers,
    } = limits;
    let stopped = |forks| Propagation {
        outcome: Complete::Unknown(Stop::Budget),
        slice: None,
        forks,
    };
    let over_limit = |forks| Propagation {
        outcome: Complete::Unknown(Stop::BoundReached),
        slice: None,
        forks,
    };
    // Avoid constructing the incidence index on dense systems with no starting equation.
    if N > 0
        && !system.iter().any(|row| {
            if expired() {
                return true;
            }
            let mut vars = support(row);
            match vars.next() {
                None => !row.terms().is_empty(),
                Some(i) => vars.all(|j| j == i),
            }
        })
    {
        return Propagation {
            outcome: Complete::Unknown(Stop::Inapplicable),
            slice: Some(Specialization::none()),
            forks: 0,
        };
    }
    let mut incident = vec![Vec::new(); N];
    // The one pass over the dense input; the final check of a full assignment is the other.
    let mut rows = Vec::with_capacity(system.len());
    let mut initial = Branch {
        values: vec![None; N],
        remaining: vec![0; system.len()],
        ready: vec![],
        choices: vec![],
        dirty: vec![false; system.len()],
    };
    // The rows the work limit admits are copied first, on the team; the loop below then charges
    // and stops exactly where it did when it copied each row itself.
    let mut admitted = 0;
    let mut charged = *work;
    for row in system {
        charged = charged.saturating_add(row.terms().len() as u64);
        if charged > work_limit {
            break;
        }
        admitted += 1;
    }
    let mut copies = sparse_rows(&system[..admitted], workers).into_iter();
    for (r, row) in system.iter().enumerate() {
        if expired() {
            return stopped(0);
        }
        let cost = row.terms().len() as u64;
        if work.saturating_add(cost) > work_limit {
            return over_limit(0);
        }
        *work += cost;
        let sparse = copies.next().expect("a copy of every admitted row");
        for &(i, _) in &sparse.powers {
            if incident[i].last() != Some(&r) {
                incident[i].push(r);
                initial.remaining[r] += 1;
            }
        }
        if initial.remaining[r] <= 1 {
            initial.ready.push(r);
        }
        rows.push(sparse);
    }
    let mut stack = vec![initial];
    let mut forks = 0;
    let mut stalled = None;
    'branch: while let Some(mut branch) = stack.pop() {
        let mut bounded = false;
        loop {
            if expired() {
                return stopped(forks);
            }
            while let Some(r) = branch.ready.pop() {
                if expired() {
                    return stopped(forks);
                }
                let cost = rows[r].terms.len() as u64;
                if work.saturating_add(cost) > work_limit {
                    return over_limit(forks);
                }
                *work += cost;
                let left = work_limit - *work;
                match reduce(&rows[r], &branch.values, rng, left, work) {
                    Step::OverLimit => return over_limit(forks),
                    Step::Dead => continue 'branch,
                    Step::Wait => {}
                    Step::TooLarge => bounded = true,
                    Step::Choices(i, choices) if choices.len() == 1 => {
                        branch.assign(i, choices[0], &incident)
                    }
                    Step::Choices(i, choices) => branch.choices.push((i, choices)),
                }
            }
            // Deterministic deductions take precedence over splitting. A
            // subsequent assignment must satisfy every deferred constraint.
            if branch
                .choices
                .iter()
                .any(|(i, roots)| branch.values[*i].is_some_and(|x| !roots.contains(&x)))
            {
                continue 'branch;
            }
            if branch.values.iter().all(Option::is_some) {
                let point = std::array::from_fn(|i| branch.values[i].unwrap());
                return Propagation {
                    outcome: Complete::verify_on(system, point, workers),
                    slice: None,
                    forks,
                };
            }
            // A zero factor or cancellation may have left a row univariate
            // before its static support count fell to one.
            for (r, dirty) in branch.dirty.iter_mut().enumerate() {
                if std::mem::take(dirty) {
                    branch.ready.push(r);
                }
            }
            if !branch.ready.is_empty() {
                continue;
            }
            if let Some(index) = branch
                .choices
                .iter()
                .enumerate()
                .filter(|(_, (i, _))| branch.values[*i].is_none())
                .min_by_key(|(_, (_, roots))| roots.len())
                .map(|(index, _)| index)
            {
                let (i, choices) = branch.choices.swap_remove(index);
                if choices.len() - 1 <= max_forks - forks {
                    forks += choices.len() - 1;
                    for value in choices {
                        let mut child = branch.clone();
                        child.assign(i, value, &incident);
                        stack.push(child);
                    }
                    continue 'branch;
                }
                bounded = true;
            }
            let reason = if bounded {
                Stop::BoundReached
            } else {
                Stop::Inapplicable
            };
            stalled.get_or_insert_with(|| (reason, branch.slice()));
            break;
        }
    }
    match stalled {
        Some((reason, slice)) => Propagation {
            outcome: Complete::Unknown(reason),
            slice: Some(slice),
            forks,
        },
        None => Propagation {
            outcome: Complete::NoneCertified(Certificate::NoBaseFieldPoint),
            slice: None,
            forks,
        },
    }
}
#[cfg(test)]
mod tests {
    use super::*;
    use crate::{fields::Zp13 as F, FiniteField, Zero};
    use rand::{rngs::StdRng, SeedableRng};

    fn run(rows: &[&str], forks: usize) -> Propagation<2, F> {
        let system: Vec<_> = rows
            .iter()
            .map(|p| MultivariatePolynomial::parse(p, ["x", "y"]).unwrap())
            .collect();
        propagate(&system, forks, &mut StdRng::seed_from_u64(5))
    }

    /// #2339: a probe on a team of four spends the work of a probe on one and returns its
    /// outcome, on a chain that propagates to a point, under a work limit that stops it in the
    /// copy, and on a system whose candidate the final substitution rejects.
    #[test]
    fn a_team_probe_matches_the_serial_probe() {
        use crate::fields::Zp2147483647 as P;
        let chain: Vec<MultivariatePolynomial<6, P>> = [
            "a - 3",
            "b - a^2 - 1",
            "c - a*b - 2",
            "d - c^2 - b",
            "e - d*a - c",
            "f - e - d*c",
        ]
        .iter()
        .map(|p| MultivariatePolynomial::parse(p, ["a", "b", "c", "d", "e", "f"]).unwrap())
        .collect();
        let mut contradictory = chain.clone();
        contradictory.push(
            MultivariatePolynomial::parse("a*f - f - 1", ["a", "b", "c", "d", "e", "f"]).unwrap(),
        );
        for system in [&chain, &contradictory] {
            for limit in [u64::MAX, 5, 0] {
                let probe = |workers| {
                    let mut rng = StdRng::seed_from_u64(5);
                    let (result, work) =
                        propagate_metered(system, 0, &mut rng, limit, workers, || false);
                    (format!("{:?}", result.outcome), result.forks, work)
                };
                assert_eq!(probe(4), probe(1), "work limit {limit}");
            }
        }
        let mut rng = StdRng::seed_from_u64(5);
        let (found, _) = propagate_metered(&chain, 0, &mut rng, u64::MAX, 4, || false);
        assert!(matches!(found.outcome, Complete::Found(_)));
    }

    /// #2329: the sparse copy a reduction reads is the generator: it has the generator's value at every point of the plane, zero and repeated factors included.
    #[test]
    fn the_sparse_copy_of_a_row_evaluates_as_the_row() {
        for text in ["x^3*y^2 - 4*x*y + 5*y^4 - 7", "x^2 - 2", "3"] {
            let row = MultivariatePolynomial::<2, F>::parse(text, ["x", "y"]).unwrap();
            let sparse = SparseRow::new(&row);
            assert_eq!(sparse.terms.len(), row.terms().len(), "{text}");
            for x in 0..13 {
                for y in 0..13 {
                    let point = [F::new(x), F::new(y)];
                    let value = sparse.iter().fold(F::zero(), |sum, (c, factors)| {
                        let term = factors
                            .iter()
                            .fold(c, |t, &(i, e)| t * point[i].pow(u128::from(e)));
                        sum + term
                    });
                    assert_eq!(value, row.eval(&point), "{text} at ({x}, {y})");
                }
            }
        }
    }

    #[test]
    fn solves_out_of_order_and_checks_every_equation() {
        let result = run(&["x*y - 6", "x - 2"], 0);
        let Complete::Found(point) = result.outcome else {
            panic!("expected a witness")
        };
        assert_eq!(point.point(), &[F::new(2), F::new(3)]);
        assert_eq!(
            run(&["x*y - 6", "x - 2", "y - 4"], 0).outcome,
            Complete::NoneCertified(Certificate::NoBaseFieldPoint)
        );
    }

    #[test]
    fn dead_branch_does_not_rule_out_its_sibling() {
        let rows = ["x^2 - 1", "x*y - y - 1"];
        assert_eq!(run(&rows, 0).outcome, Complete::Unknown(Stop::BoundReached));
        let Complete::Found(point) = run(&rows, 1).outcome else {
            panic!("one branch works")
        };
        assert_eq!(point.point(), &[F::new(12), F::new(6)]);
        assert_eq!(
            run(&["x^2 - 1", "x*y - y - 1", "x*y + y - 1"], 1).outcome,
            Complete::NoneCertified(Certificate::NoBaseFieldPoint)
        );
    }

    #[test]
    fn every_certificate_agrees_with_exhaustive_search() {
        use crate::grobner::transform::satisfies;
        let rows = [
            "x^2 - 1", "x^2 - 2", "x*y - 1", "x*y - y", "x + y", "y^2 - 4", "x - 1", "1", "0",
        ]
        .map(|p| MultivariatePolynomial::<2, F>::parse(p, ["x", "y"]).unwrap());
        let mut rng = StdRng::seed_from_u64(1983);
        for (a, first) in rows.iter().enumerate() {
            for second in &rows[a..] {
                let system = [first.clone(), second.clone()];
                for budget in [0, 1, 3] {
                    let result = propagate(&system, budget, &mut rng);
                    assert!(result.forks <= budget);
                    match result.outcome {
                        Complete::NoneCertified(_) => {
                            assert!(!(0..13)
                                .any(|x| (0..13)
                                    .any(|y| satisfies(&system, &[F::new(x), F::new(y)]))));
                        }
                        Complete::Found(point) => assert!(satisfies(&system, point.point())),
                        Complete::Unknown(_) => assert!(result.slice.is_some()),
                    }
                }
            }
        }
    }

    #[test]
    fn sparse_high_degree_stops_before_dense_allocation() {
        let report = run(&["x^5000 - 1", "y - 1"], 0);
        assert_eq!(report.outcome, Complete::Unknown(Stop::BoundReached));
        assert_eq!(report.slice.unwrap().fixed(), &[(1, F::new(1))]);
    }

    #[test]
    fn independent_splits_and_cancellation() {
        let result = run(&["x^2 - 1", "y^2 - 1"], 2);
        assert!(matches!(result.outcome, Complete::Found(_)));
        assert_eq!(result.forks, 2);
        assert_eq!(
            run(&["x - 2", "x^2 - 1"], 0).outcome,
            Complete::NoneCertified(Certificate::NoBaseFieldPoint)
        );
        let system = ["x - 2", "x*y - 2*y + z - 4", "y*z - 4"]
            .map(|s| MultivariatePolynomial::<3, F>::parse(s, ["x", "y", "z"]).unwrap());
        let result = propagate(&system, 0, &mut StdRng::seed_from_u64(42));
        assert!(matches!(result.outcome, Complete::Found(_)));
    }

    #[test]
    fn stalled_and_bounded_searches_keep_the_slice() {
        for rows in [["x - 2", "x*y - 2*y"], ["x - 2", "y^2 - 1"]] {
            let report = run(&rows, 0);
            assert!(matches!(report.outcome, Complete::Unknown(_)));
            assert_eq!(report.slice.unwrap().fixed(), &[(0, F::new(2))]);
        }
        assert!(matches!(
            run(&["x^2 - 1", "x*y - y"], 1).outcome,
            Complete::Found(_)
        ));
        assert_eq!(
            run(&["x^2 - 1"], 1).outcome,
            Complete::Unknown(Stop::Inapplicable)
        );
    }
}
