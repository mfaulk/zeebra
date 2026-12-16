//! Affine elimination gated by fill, and a point-task wrapper around it (#1978).
//!
//! [`eliminate_affine`](super::eliminate_affine) substitutes every affine generator it finds. On
//! dense quadratics that makes the solve slower — 3.6x and 6.6x, and one refusal, in
//! `docs/research/sat-and-algebra.md` §4 — because each substitution multiplies the terms of every
//! generator it touches. [`eliminate_affine_gated`] takes a substitution only while an upper bound
//! on the transformed system's term count stays within [`FillGate::max_growth`] of the original's,
//! and re-evaluates every candidate the last step touched, so a generator that becomes affine is
//! a candidate on the next step.
//!
//! The contract is *point-preserving with reconstruction*: the transformed system's points lift to
//! the original's. [`solve_one_projected`] never returns a basis.

use std::{
    collections::HashMap,
    time::{Duration, Instant},
};

use rand::{CryptoRng, RngCore};

use super::affine::{coefficient_of, solve_for, AffineElimination, Elimination};
use crate::grobner::planning::structure::multisets;
use crate::{
    grobner::{
        first_point::{Certificate, Complete, Stop},
        signature_route, solve_one_with_outcome, SignatureRoute, SolveError, SolveOptions,
        SolveOutcome, SolveStrategy,
    },
    FiniteField, KnownOrder, MonomialMap, MonomialOrder, MultivariatePolynomial,
};

/// How much a substitution may grow the system.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FillGate {
    /// A substitution is taken only if the bound on the transformed system's total term count is
    /// at most this multiple of the original's. At `1.0` the system can never be larger than the
    /// input; `f64::INFINITY` takes every affine generator, as `eliminate_affine` does.
    pub max_growth: f64,
}

impl Default for FillGate {
    fn default() -> Self {
        Self { max_growth: 1.0 }
    }
}

impl FillGate {
    /// No bound: every affine generator is substituted.
    pub fn unbounded() -> Self {
        Self {
            max_growth: f64::INFINITY,
        }
    }
}

/// The transformed system, how to undo it, and what the gate saw.
#[derive(Clone, Debug)]
pub struct GatedElimination<const N: usize, F: FiniteField> {
    /// The generators left, mentioning kept variables only.
    pub reduced: Vec<MultivariatePolynomial<N, F>>,
    pub record: AffineElimination<N, F>,
    /// Total terms of the input.
    pub terms_before: usize,
    /// Total terms of `reduced`.
    pub terms_after: usize,
    /// The term-count bound of the best candidate the gate refused, if it stopped on one.
    pub refused_bound: Option<u64>,
}

/// True if a generator is affine and mentions a variable. Exits on the first nonlinear term.
pub(crate) fn is_affine<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
) -> bool {
    let mut linear = false;
    for monomial in polynomial.terms().keys() {
        match monomial.degree() {
            0 => {}
            1 => linear = true,
            _ => return false,
        }
    }
    linear
}

/// True if some generator is affine and mentions a variable: the only systems the gate can change.
pub fn has_affine_generator<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> bool {
    system.iter().any(is_affine)
}

fn support<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
) -> Vec<usize> {
    let mut present = [false; N];
    for monomial in polynomial.terms().keys() {
        for (variable, power) in monomial.exponents().iter().enumerate() {
            if *power > 0 {
                present[variable] = true;
            }
        }
    }
    (0..N).filter(|v| present[*v]).collect()
}

/// `polynomial` with `x_variable` replaced by `powers[1]`. `powers[e]` is the expression to the
/// `e`th power, extended on demand. Terms without the variable are moved over untouched.
fn substitute<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
    variable: usize,
    powers: &mut Vec<MultivariatePolynomial<N, F>>,
) -> MultivariatePolynomial<N, F> {
    let mut out: MonomialMap<N, F> =
        MonomialMap::with_capacity_and_hasher(polynomial.terms().len(), Default::default());
    for (monomial, coefficient) in polynomial.terms() {
        let power = monomial.exponents()[variable] as usize;
        if power == 0 {
            *out.entry(*monomial).or_insert_with(F::zero) += *coefficient;
            continue;
        }
        while powers.len() <= power {
            let next = powers[powers.len() - 1].clone() * powers[1].clone();
            powers.push(next);
        }
        let mut base = *monomial;
        base.exponents[variable] = 0;
        for (factor, scale) in powers[power].terms() {
            let mut product = base;
            for (e, f) in product.exponents.iter_mut().zip(factor.exponents.iter()) {
                *e += *f;
            }
            *out.entry(product).or_insert_with(F::zero) += *coefficient * *scale;
        }
    }
    out.retain(|_, c| !c.is_zero());
    MultivariatePolynomial { terms: out }
}

/// Eliminate affine-determined variables greedily by fill, while the gate allows.
///
/// Each step bounds, for every candidate `(g, x_v)` with `g` affine and `x_v` in it, the term
/// count of the system after substituting `x_v` out of every other generator and dropping `g`. A
/// term `c·m·x_v^e` becomes at most `C(r + e − 1, e)` terms for `r` the terms of `g` without
/// `x_v`, as in [`ScalarSubstitution::fill_bound`](crate::grobner::planning::ScalarSubstitution).
/// The smallest bound is taken if it is at most `max_growth` times the input's term count, ties
/// to the highest-indexed variable (as `eliminate_affine`), and the gate stops at the first
/// refusal. Bounds are recomputed only for candidates the step touched.
///
/// A generator that substitutes to a nonzero constant is kept, so the solve reports the system
/// inconsistent; one that substitutes to zero is dropped.
pub fn eliminate_affine_gated<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    gate: &FillGate,
) -> GatedElimination<N, F> {
    eliminate_until(system, gate, || false).expect("no deadline")
}

pub(crate) fn eliminate_until<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    gate: &FillGate,
    expired: impl Fn() -> bool,
) -> Option<GatedElimination<N, F>> {
    let terms_before: usize = system.iter().map(|p| p.terms().len()).sum();
    let mut record = AffineElimination::<N, F>::none();
    record.input_len = system.len();
    let limit = gate.max_growth * terms_before as f64;

    let mut rows: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    let mut origin: Vec<usize> = Vec::new();
    for (index, p) in system.iter().enumerate() {
        if expired() {
            return None;
        }
        if !p.is_zero() {
            rows.push(p.clone());
            origin.push(index);
        }
    }
    let mut alive = vec![true; rows.len()];
    let mut supports: Vec<Vec<usize>> = rows.iter().map(support).collect();
    let mut affine: Vec<bool> = rows.iter().map(is_affine).collect();
    let mut occurs: Vec<Vec<usize>> = vec![Vec::new(); N];
    for (row, vars) in supports.iter().enumerate() {
        for v in vars {
            occurs[*v].push(row);
        }
    }
    let mut total = terms_before;
    // (row, variable) -> fill bound minus the terms it replaces; the step's bound is
    // `total - terms(row) + delta`.
    let mut deltas: HashMap<(usize, usize), i128> = HashMap::new();
    let mut stamp = vec![0usize; rows.len()];
    let mut stamps = 0usize;
    let mut refused_bound = None;

    loop {
        let mut best: Option<(i128, usize, usize)> = None;
        for g in (0..rows.len()).filter(|g| alive[*g] && affine[*g]) {
            let r = rows[g].terms().len() as u64 - 1;
            for &v in &supports[g] {
                if expired() {
                    return None;
                }
                let delta = *deltas.entry((g, v)).or_insert_with(|| {
                    // A one-term or empty expression maps each term to at most one term.
                    if r <= 1 {
                        return 0;
                    }
                    stamps += 1;
                    let mut delta: i128 = 0;
                    for &q in &occurs[v] {
                        if q == g || !alive[q] || stamp[q] == stamps {
                            continue;
                        }
                        stamp[q] = stamps;
                        if supports[q].binary_search(&v).is_err() {
                            continue;
                        }
                        for monomial in rows[q].terms().keys() {
                            let e = u64::from(monomial.exponents()[v]);
                            delta += i128::from(multisets(r, e)) - 1;
                        }
                    }
                    delta
                });
                let bound = total as i128 - rows[g].terms().len() as i128 + delta;
                let better = match best {
                    None => true,
                    Some((b, bv, bg)) => {
                        (bound, std::cmp::Reverse(v), g) < (b, std::cmp::Reverse(bv), bg)
                    }
                };
                if better {
                    best = Some((bound, v, g));
                }
            }
        }
        let Some((bound, v, g)) = best else {
            break;
        };
        if bound as f64 > limit {
            refused_bound = Some(u64::try_from(bound.max(0)).unwrap_or(u64::MAX));
            break;
        }

        let expression = solve_for(&rows[g], v);
        alive[g] = false;
        total -= rows[g].terms().len();
        let mut dirty_vars: Vec<usize> = supports[g].clone();
        let mut changed: Vec<usize> = vec![g];
        let mut powers = vec![MultivariatePolynomial::one(), expression.clone()];
        let occurrences = std::mem::take(&mut occurs[v]);
        for q in occurrences {
            if expired() {
                return None;
            }
            if !alive[q] || changed.contains(&q) || supports[q].binary_search(&v).is_err() {
                continue;
            }
            changed.push(q);
            let substituted = substitute(&rows[q], v, &mut powers);
            total = total - rows[q].terms().len() + substituted.terms().len();
            let old = std::mem::replace(&mut supports[q], support(&substituted));
            for w in &supports[q] {
                if old.binary_search(w).is_err() {
                    occurs[*w].push(q);
                }
            }
            dirty_vars.extend(old);
            dirty_vars.extend(supports[q].iter().copied());
            affine[q] = is_affine(&substituted);
            if substituted.is_zero() {
                alive[q] = false;
            }
            rows[q] = substituted;
        }
        for earlier in &mut record.steps {
            if expired() {
                return None;
            }
            if !coefficient_of(&earlier.expression, v).is_zero() {
                let mut own = vec![MultivariatePolynomial::one(), expression.clone()];
                earlier.expression = substitute(&earlier.expression, v, &mut own);
            }
        }
        record.kept[v] = false;
        record.sources.push((origin[g], system[origin[g]].clone()));
        record.steps.push(Elimination {
            variable: v,
            expression,
        });

        dirty_vars.sort_unstable();
        dirty_vars.dedup();
        deltas.retain(|(row, var), _| {
            !changed.contains(row) && dirty_vars.binary_search(var).is_err()
        });
    }

    let reduced: Vec<_> = rows
        .into_iter()
        .zip(alive)
        .filter_map(|(row, alive)| alive.then_some(row))
        .collect();
    Some(GatedElimination {
        terms_after: reduced.iter().map(|p| p.terms().len()).sum(),
        reduced,
        record,
        terms_before,
        refused_bound,
    })
}

/// What [`solve_one_projected`] found and what it did to get there.
#[derive(Clone, Debug)]
pub struct ProjectedSolve<const N: usize, F> {
    /// A point is lifted and verified against the original generators. A negative is certified
    /// only under [`AffineElimination::defined_by`].
    pub outcome: Complete<N, F>,
    /// Variables eliminated before the solve; zero means the original system was solved.
    pub eliminated: usize,
    pub terms_before: usize,
    pub terms_after: usize,
    /// The dispatch rule's engine for the original and for the solved system, recorded because a
    /// substitution can move an input to the worse route (#1431). `None` unless the strategy is
    /// graded and something was eliminated.
    pub routes: Option<(SignatureRoute, SignatureRoute)>,
    /// Gate and substitution, and the solve with lifting and verification.
    pub transform: Duration,
    pub solve: Duration,
    /// Why the solve stopped, when it returned an error.
    pub error: Option<SolveError>,
}

/// One point of `original`, solved after fill-gated affine elimination.
///
/// Opt-in; nothing in the default solve path calls it. The gate runs on `original`, the
/// eliminated variables are pinned ([`AffineElimination::pin`]) and the result is solved with
/// `options` by [`solve_one_with_outcome`]. A point is lifted and checked against every original
/// generator. A system with no affine generator is solved as given, after one scan.
pub fn solve_one_projected<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    original: &[MultivariatePolynomial<N, F>],
    gate: &FillGate,
    options: &SolveOptions,
    rng: &mut R,
) -> ProjectedSolve<N, F> {
    let started = Instant::now();
    if !has_affine_generator(original) {
        let terms: usize = original.iter().map(|p| p.terms().len()).sum();
        let transform = started.elapsed();
        return solve(
            original, original, None, terms, terms, None, transform, options, rng,
        );
    }
    let gated = eliminate_affine_gated(original, gate);
    let transform = started.elapsed();
    solve_one_eliminated(original, gated, transform, options, rng)
}

/// [`solve_one_projected`] for an elimination computed by the caller.
///
/// `gated` must have been computed from `original`, possibly with generators added. Whether a
/// negative is certified is decided by [`AffineElimination::defined_by`], so an elimination that
/// consumed an added generator, or was computed from a longer system, returns
/// [`Stop::BoundReached`] instead of a certificate. `transform` is reported as given.
pub fn solve_one_eliminated<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    original: &[MultivariatePolynomial<N, F>],
    gated: GatedElimination<N, F>,
    transform: Duration,
    options: &SolveOptions,
    rng: &mut R,
) -> ProjectedSolve<N, F> {
    let system = gated.record.pin(&gated.reduced);
    let routes = match options.strategy {
        SolveStrategy::GrevlexF4ThenFglm if !gated.record.is_empty() => {
            let order = MonomialOrder::GradedReverseLexicographic;
            signature_route(original, order, &options.f4)
                .ok()
                .zip(signature_route(&system, order, &options.f4).ok())
                .map(|(a, b)| (a.route, b.route))
        }
        _ => None,
    };
    solve(
        original,
        &system,
        Some(&gated.record),
        gated.terms_before,
        gated.terms_after,
        routes,
        transform,
        options,
        rng,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve<const N: usize, F: KnownOrder, R: RngCore + CryptoRng>(
    original: &[MultivariatePolynomial<N, F>],
    system: &[MultivariatePolynomial<N, F>],
    record: Option<&AffineElimination<N, F>>,
    terms_before: usize,
    terms_after: usize,
    routes: Option<(SignatureRoute, SignatureRoute)>,
    transform: Duration,
    options: &SolveOptions,
    rng: &mut R,
) -> ProjectedSolve<N, F> {
    let started = Instant::now();
    let certifies = record.is_none_or(|r| r.defined_by(original));
    let negative = |certificate| {
        if certifies {
            Complete::NoneCertified(certificate)
        } else {
            Complete::Unknown(Stop::BoundReached)
        }
    };
    let mut error = None;
    let outcome = match solve_one_with_outcome(system, rng, options) {
        Ok((SolveOutcome::Point(point), _)) => {
            let lifted = record.map_or(point, |r| r.reconstruct(&point));
            Complete::verify(original, lifted)
        }
        Ok((SolveOutcome::NoBaseFieldPoint, _)) => negative(Certificate::NoBaseFieldPoint),
        Ok((SolveOutcome::Inconsistent, _)) => negative(Certificate::Inconsistent),
        Err(e) => {
            let stop = match e {
                SolveError::PositiveDimensional => Stop::Inapplicable,
                _ => Stop::Budget,
            };
            error = Some(e);
            Complete::Unknown(stop)
        }
    };
    ProjectedSolve {
        outcome,
        eliminated: record.map_or(0, AffineElimination::len),
        terms_before,
        terms_after,
        routes,
        transform,
        solve: started.elapsed(),
        error,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Zp13, Zp2147483647},
        grobner::{benchmark_systems::planted, transform::satisfies, ShippingReason},
        Monomial,
    };
    use rand::{rngs::StdRng, Rng, SeedableRng};

    type F = Zp2147483647;

    fn parse<const N: usize, G: FiniteField>(
        strings: &[&str],
        vars: [&str; N],
    ) -> Vec<MultivariatePolynomial<N, G>> {
        strings
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, vars).expect("parses"))
            .collect()
    }

    fn grevlex() -> SolveOptions {
        SolveOptions::with_strategy(SolveStrategy::GrevlexF4ThenFglm)
    }

    /// Every point of a two-variable system over GF(13), by enumeration.
    fn points(system: &[MultivariatePolynomial<2, Zp13>]) -> Vec<[Zp13; 2]> {
        let mut found = Vec::new();
        for a in 0..13 {
            for b in 0..13 {
                let x = [Zp13::new(a), Zp13::new(b)];
                if satisfies(system, &x) {
                    found.push(x);
                }
            }
        }
        found
    }

    /// Random dense quadratics plus affine forms over about half the variables, vanishing at a
    /// plant: the shape on which blind substitution regressed.
    fn dense_with_affine<const N: usize>(
        seed: u64,
        affine: usize,
    ) -> (Vec<MultivariatePolynomial<N, F>>, [F; N]) {
        let mut rng = StdRng::seed_from_u64(seed);
        let plant: [F; N] = std::array::from_fn(|_| F::new(rng.gen_range(0..1000)));
        let mut system = Vec::new();
        for index in 0..N {
            let mut terms = Vec::new();
            for i in 0..N {
                if index >= N - affine {
                    if i == index || rng.gen_bool(0.5) {
                        terms.push((Monomial::univariate(i, 1), F::new(rng.gen_range(1..100))));
                    }
                    continue;
                }
                for j in i..N {
                    if rng.gen_bool(0.5) {
                        let mut exponents = [0u32; N];
                        exponents[i] += 1;
                        exponents[j] += 1;
                        terms.push((Monomial::new(&exponents), F::new(rng.gen_range(1..100))));
                    }
                }
            }
            let mut p = MultivariatePolynomial::new(&terms);
            let value = p.eval(&plant);
            p += MultivariatePolynomial::new(&[(Monomial::one(), -value)]);
            system.push(p);
        }
        (system, plant)
    }

    /// A substitution that would multiply the terms of dense generators is refused at the default
    /// gate and taken when unbounded.
    #[test]
    fn test_gate_refuses_fill_and_unbounded_takes_it() {
        let system = parse(
            &[
                "x + y + z + w - 1",
                "x^2 + y^2 + z^2 + w^2 - 1",
                "x*y + z*w - 2",
            ],
            ["x", "y", "z", "w"],
        );
        let gated = eliminate_affine_gated::<4, F>(&system, &FillGate::default());
        // Any variable: its square becomes C(5, 2) = 10 terms and its product 4, so 13 - 5 + 12.
        assert!(gated.record.is_empty());
        assert_eq!(gated.refused_bound, Some(20));
        assert_eq!((gated.terms_before, gated.terms_after), (13, 13));
        assert_eq!(gated.reduced, system);

        let blind = eliminate_affine_gated(&system, &FillGate::unbounded());
        assert_eq!(blind.record.len(), 1);
        assert_eq!(blind.refused_bound, None);
    }

    /// The bound holds: the transformed system never exceeds `max_growth` times the input.
    #[test]
    fn test_terms_after_respect_the_gate() {
        for seed in 0..6 {
            let (system, _) = dense_with_affine::<6>(seed, 2);
            for growth in [1.0, 1.25, 2.0] {
                let gated = eliminate_affine_gated(&system, &FillGate { max_growth: growth });
                assert!(
                    gated.terms_after as f64 <= growth * gated.terms_before as f64,
                    "seed {seed}, growth {growth}: {} > {} x {}",
                    gated.terms_after,
                    growth,
                    gated.terms_before
                );
            }
        }
    }

    /// A pinned value that makes another generator affine is taken on the next step, so a chain of
    /// definitions is eliminated completely.
    #[test]
    fn test_reevaluation_cascades() {
        let system = parse(
            &["x - 3", "y - x^2", "z - y*x - 1", "w^2 - z - y"],
            ["x", "y", "z", "w"],
        );
        let gated = eliminate_affine_gated::<4, F>(&system, &FillGate::default());
        assert_eq!(gated.record.kept(), vec![3]);
        assert_eq!(gated.reduced, parse(&["w^2 - 37"], ["x", "y", "z", "w"]));
        let full = gated.record.reconstruct(&[F::new(0); 4]);
        assert_eq!(&full[..3], &[F::new(3), F::new(9), F::new(28)]);
    }

    /// Every eliminated expression mentions kept variables only, after back-substitution.
    #[test]
    fn test_recorded_expressions_mention_kept_variables_only() {
        for seed in 0..6 {
            let (system, _) = dense_with_affine::<6>(seed, 3);
            let gated = eliminate_affine_gated(&system, &FillGate::unbounded());
            assert_eq!(gated.record.len(), 3);
            for step in gated.record.steps() {
                for monomial in step.expression.terms().keys() {
                    for other in gated.record.steps() {
                        assert_eq!(monomial.exponents()[other.variable], 0);
                    }
                }
            }
        }
    }

    /// Solved after elimination, the lifted point satisfies every original generator, at every gate.
    #[test]
    fn test_projected_points_lift_and_verify() {
        for seed in 0..4 {
            let (system, plant) = dense_with_affine::<5>(seed, 2);
            assert!(satisfies(&system, &plant));
            for gate in [FillGate::default(), FillGate::unbounded()] {
                let solved =
                    solve_one_projected(&system, &gate, &grevlex(), &mut StdRng::seed_from_u64(1));
                let Complete::Found(point) = solved.outcome else {
                    panic!("seed {seed}: {:?}", solved.outcome);
                };
                assert!(satisfies(&system, point.point()));
            }
        }
        let point = [F::new(7), F::new(11), F::new(13)];
        let mut system = planted::<3, F>(&point);
        system.push(MultivariatePolynomial::parse("z - x - 6", ["x", "y", "z"]).unwrap());
        let solved = solve_one_projected(
            &system,
            &FillGate::unbounded(),
            &SolveOptions::default(),
            &mut StdRng::seed_from_u64(2),
        );
        // z, then x from `z - x - 6`, then y from `x*y - 77`, which x = 7 leaves affine.
        assert_eq!(solved.eliminated, 3);
        assert_eq!(solved.outcome, Complete::verify(&system, point));
    }

    /// No base-field point after elimination is certified for the original, which enumeration
    /// confirms has none.
    #[test]
    fn test_negative_certified_when_defined_by_the_original() {
        // x = 1 leaves y^2 = 2, a non-residue mod 13.
        let system = parse::<2, Zp13>(&["x - 1", "y^2 - x - 1"], ["x", "y"]);
        assert!(points(&system).is_empty());
        let solved = solve_one_projected(
            &system,
            &FillGate::default(),
            &SolveOptions::default(),
            &mut StdRng::seed_from_u64(3),
        );
        assert_eq!(solved.eliminated, 1);
        assert_eq!(
            solved.outcome,
            Complete::NoneCertified(Certificate::NoBaseFieldPoint)
        );
    }

    /// An elimination that consumed an added equation proves nothing about the original, which
    /// has points.
    #[test]
    fn test_negative_not_certified_when_a_variable_was_defined_by_an_assumption() {
        let original = parse::<2, Zp13>(&["y^2 - x - 1"], ["x", "y"]);
        assert!(!points(&original).is_empty());
        let mut assumed = original.clone();
        assumed.extend(parse::<2, Zp13>(&["x - 1"], ["x", "y"]));
        let gated = eliminate_affine_gated(&assumed, &FillGate::default());
        assert_eq!(gated.record.len(), 1);
        assert!(gated.record.defined_by(&assumed));
        assert!(!gated.record.defined_by(&original));
        let solved = solve_one_eliminated(
            &original,
            gated,
            Duration::ZERO,
            &SolveOptions::default(),
            &mut StdRng::seed_from_u64(4),
        );
        assert_eq!(solved.outcome, Complete::Unknown(Stop::BoundReached));
    }

    /// A same-length system whose defining generator differs is not the original either.
    #[test]
    fn test_defined_by_compares_the_defining_generators() {
        let original = parse::<2, Zp13>(&["x - 1", "y^2 - x"], ["x", "y"]);
        let other = parse::<2, Zp13>(&["x - 2", "y^2 - x"], ["x", "y"]);
        let gated = eliminate_affine_gated(&other, &FillGate::default());
        assert!(gated.record.defined_by(&other));
        assert!(!gated.record.defined_by(&original));
        let (_, record) = crate::grobner::transform::eliminate_affine(&original);
        assert!(record.defined_by(&original));
    }

    /// Inconsistency found after elimination is certified.
    #[test]
    fn test_inconsistent_after_elimination_is_certified() {
        let system = parse::<2, Zp13>(&["x - 1", "x - y", "y^2 - 4"], ["x", "y"]);
        let solved = solve_one_projected(
            &system,
            &FillGate::default(),
            &SolveOptions::default(),
            &mut StdRng::seed_from_u64(5),
        );
        assert_eq!(solved.eliminated, 2);
        assert_eq!(
            solved.outcome,
            Complete::NoneCertified(Certificate::Inconsistent)
        );
    }

    /// Pinning keeps the dimension and appends `x_v` for each eliminated variable.
    #[test]
    fn test_pin_appends_one_generator_per_eliminated_variable() {
        let system = parse::<3, F>(&["z - x - y", "x^2 - 4", "y^2 - 9"], ["x", "y", "z"]);
        let gated = eliminate_affine_gated(&system, &FillGate::default());
        let pinned = gated.record.pin(&gated.reduced);
        assert_eq!(pinned.len(), gated.reduced.len() + 1);
        assert_eq!(
            pinned.last(),
            Some(&parse::<3, F>(&["z"], ["x", "y", "z"])[0])
        );
    }

    /// A system with nothing affine is solved as given and reports no elimination or routes.
    #[test]
    fn test_control_without_affine_generators_is_untouched() {
        let point = [F::new(2), F::new(3), F::new(5), F::new(7)];
        let system = planted::<4, F>(&point);
        assert!(!has_affine_generator(&system));
        let solved = solve_one_projected(
            &system,
            &FillGate::default(),
            &grevlex(),
            &mut StdRng::seed_from_u64(6),
        );
        assert_eq!(solved.eliminated, 0);
        assert_eq!(solved.routes, None);
        assert_eq!(solved.terms_before, solved.terms_after);
        assert!(matches!(solved.outcome, Complete::Found(_)));
    }

    /// Under a graded strategy both dispatch decisions are recorded.
    #[test]
    fn test_routes_recorded_under_grevlex() {
        let (system, _) = dense_with_affine::<5>(9, 2);
        let solved = solve_one_projected(
            &system,
            &FillGate::unbounded(),
            &grevlex(),
            &mut StdRng::seed_from_u64(7),
        );
        assert_eq!(solved.eliminated, 2);
        let (before, after) = solved.routes.expect("graded, and something was eliminated");
        assert_eq!(before, SignatureRoute::Shipping(ShippingReason::Small));
        assert_eq!(after, SignatureRoute::Shipping(ShippingReason::Small));
    }
}
