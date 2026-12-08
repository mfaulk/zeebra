use std::collections::HashSet;

use rand::{prelude::StdRng, SeedableRng};

use super::{
    solve_one_with_options, solve_zero_dimensional_with_options, RootExtraction, SolveError,
    SolveOptions,
};
use crate::{
    fields::{PrimeFieldElement64, Zp2147483647},
    grobner::benchmark_systems::{cyclic, katsura, planted},
    FiniteField, KnownOrder, MultivariatePolynomial, RootStreamError, Zero,
};

const STREAMING: [RootExtraction; 2] = [RootExtraction::Lazy, RootExtraction::GcdFirst];
const ROUTES: [RootExtraction; 3] = [
    RootExtraction::Eager,
    RootExtraction::Lazy,
    RootExtraction::GcdFirst,
];

fn with(route: RootExtraction) -> SolveOptions {
    SolveOptions {
        root_extraction: route,
        ..SolveOptions::default()
    }
}

fn parse<const N: usize, F: FiniteField>(
    polynomials: &[&str],
    names: [&str; N],
) -> Vec<MultivariatePolynomial<N, F>> {
    polynomials
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect()
}

/// y in {3, 4, 5, 6} and x^2 = y over GF(7): only y = 4 is a square, so three of the four
/// candidates for y lead to a dead branch.
fn dead_branches() -> Vec<MultivariatePolynomial<2, PrimeFieldElement64<7>>> {
    // (y - 3)(y - 4)(y - 5)(y - 6), expanded mod 7.
    parse(&["x^2 - y", "y^4 + 3*y^3 + y + 3"], ["x", "y"])
}

/// Every route returns the same solution set, on systems with and without dead branches.
#[test]
fn test_every_route_returns_the_same_solution_set() {
    fn check<const N: usize, F: KnownOrder>(system: &[MultivariatePolynomial<N, F>]) {
        let sets: Vec<HashSet<[F; N]>> = ROUTES
            .iter()
            .map(|route| {
                let mut rng = StdRng::seed_from_u64(1);
                let (found, _) =
                    solve_zero_dimensional_with_options(system, &mut rng, &with(*route))
                        .expect("within limits");
                found.into_iter().collect()
            })
            .collect();
        assert_eq!(sets[0], sets[1], "lazy differs from eager");
        assert_eq!(sets[0], sets[2], "gcd-first differs from eager");
    }
    type F = Zp2147483647;
    let point: Vec<F> = (0..4).map(|i| F::new(5 * i as u64 + 2)).collect();
    check(&planted::<4, F>(&point));
    check(&katsura::<4, F>());
    check(&cyclic::<5, F>());
    check(&dead_branches());
}

/// The full solution set agrees with trying every point of GF(7)^2.
#[test]
fn test_streaming_routes_agree_with_exhaustive_enumeration() {
    type F7 = PrimeFieldElement64<7>;
    let system = dead_branches();
    let expected: HashSet<[F7; 2]> = (0..49)
        .map(|i| [F7::new(i / 7), F7::new(i % 7)])
        .filter(|p| system.iter().all(|f| f.eval(p).is_zero()))
        .collect();
    assert_eq!(expected.len(), 2, "x = 2 and x = 5, both with y = 4");
    for route in STREAMING {
        let mut rng = StdRng::seed_from_u64(2);
        let (found, _) = solve_zero_dimensional_with_options(&system, &mut rng, &with(route))
            .expect("within limits");
        assert_eq!(found.into_iter().collect::<HashSet<_>>(), expected);
    }
}

/// A first candidate that dies resumes the stream, and the point is still found.
#[test]
fn test_solve_one_resumes_the_stream_after_a_dead_branch() {
    for route in STREAMING {
        let mut resumed = false;
        for seed in 0..16 {
            let mut rng = StdRng::seed_from_u64(seed);
            let (point, statistics) =
                solve_one_with_options(&dead_branches(), &mut rng, &with(route))
                    .expect("within limits");
            let point = point.expect("y = 4 extends");
            assert_eq!(point[1], PrimeFieldElement64::new(4));
            // More than two branches means at least one y died before y = 4 was reached.
            resumed |= statistics.branches > 2;
        }
        assert!(
            resumed,
            "no seed tried a dead branch first under {:?}",
            route
        );
    }
}

/// Stopping at the first point leaves most of a 64-root eliminant unsplit.
#[test]
fn test_first_point_avoids_splitting_the_other_roots() {
    type F = Zp2147483647;
    // y has 64 roots, each extending to the single point x = y + 1.
    let eliminant = (1..=64).fold(MultivariatePolynomial::<2, F>::one(), |acc, i| {
        &acc * &parse::<2, F>(&[&format!("y - {}", i)], ["x", "y"])[0]
    });
    let mut system = parse::<2, F>(&["x - y - 1"], ["x", "y"]);
    system.push(eliminant);

    let mut rng = StdRng::seed_from_u64(3);
    let (point, first) = solve_one_with_options(&system, &mut rng, &with(RootExtraction::Lazy))
        .expect("within limits");
    let point = point.expect("a point");
    assert_eq!(point[0], point[1] + F::new(1));

    let (all, every) =
        solve_zero_dimensional_with_options(&system, &mut rng, &with(RootExtraction::Lazy))
            .expect("within limits");
    assert_eq!(all.len(), 64);
    assert_eq!(
        every.roots.splits, 63,
        "every root of y, split out one at a time"
    );
    assert!(
        first.roots.splits <= 16,
        "{} splits for one root of 64",
        first.roots.splits
    );
    assert_eq!(first.roots.roots_available, 64 + 1, "64 for y, one for x");
}

/// The default route is the original one and counts nothing.
#[test]
fn test_the_default_is_eager_and_uncounted() {
    assert_eq!(
        SolveOptions::default().root_extraction,
        RootExtraction::Eager
    );
    let mut rng = StdRng::seed_from_u64(4);
    let (_, statistics) =
        solve_one_with_options(&dead_branches(), &mut rng, &SolveOptions::default())
            .expect("within limits");
    assert_eq!(statistics.roots, Default::default());
}

/// A split that runs out of attempts is a typed error, never a missing solution.
#[test]
fn test_retry_exhaustion_is_a_typed_solve_error() {
    for route in STREAMING {
        let options = SolveOptions {
            max_split_attempts: Some(0),
            ..with(route)
        };
        let mut rng = StdRng::seed_from_u64(5);
        let error = solve_one_with_options(&dead_branches(), &mut rng, &options).unwrap_err();
        assert!(
            matches!(
                error,
                SolveError::RootExtraction(RootStreamError::RetryExhausted { attempts: 0, .. })
            ),
            "{:?}",
            error
        );
        assert!(error.is_resource_failure());
    }
}
