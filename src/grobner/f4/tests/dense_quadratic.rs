use super::*;
use crate::grobner::{BatchOrder, ReducerSelection};

type P = Zp2147483647;

/// A square quadratic system with every monomial of degree at most two, from a fixed LCG.
fn dense_quadratic<const N: usize>(seed: u64) -> Vec<MultivariatePolynomial<N, P>> {
    let mut state = seed;
    let mut next = || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        P::new((state >> 33) % 2_147_483_646 + 1)
    };
    let mut exponents: Vec<[u32; N]> = vec![[0; N]];
    for i in 0..N {
        let mut linear = [0; N];
        linear[i] = 1;
        exponents.push(linear);
        for j in i..N {
            let mut quadratic = [0; N];
            quadratic[i] += 1;
            quadratic[j] += 1;
            exponents.push(quadratic);
        }
    }
    (0..N)
        .map(|_| {
            let terms: Vec<(Monomial<N>, P)> = exponents
                .iter()
                .map(|e| (Monomial::new(e), next()))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn serial_conventional() -> F4Options {
    F4Options::conventional().configured(|options| options.parallel = F4Parallel::baseline())
}

fn with_rule(on: bool) -> F4Options {
    serial_conventional().configured(|options| options.reduction.dense_quadratic_fewest_fl = on)
}

fn forced_fewest_fl() -> F4Options {
    serial_conventional().configured(|options| {
        options.reduction.reducer_selection = ReducerSelection::FewestTerms;
        options.reduction.batch_order = BatchOrder::FaugereLachartre;
    })
}

/// The counters that tell the reducer rule and the batch order apart.
fn work<const N: usize>(
    system: &[MultivariatePolynomial<N, P>],
    order: MonomialOrder,
    options: &F4Options,
) -> (Vec<MultivariatePolynomial<N, P>>, [usize; 4]) {
    let (basis, statistics) = f4_reported(system, order, options);
    (
        basis.expect("within limits"),
        [
            statistics.row_operations,
            statistics.reducer_rows,
            statistics.total_initial_nonzeros,
            statistics.max_live_nonzeros,
        ],
    )
}

/// The rule admits a dense square quadratic system under grevlex and under no other order.
#[test]
fn test_the_rule_admits_dense_quadratic_input_under_grevlex_only() {
    let system = dense_quadratic::<5>(1);
    assert!(F4Reduction::admits_dense_quadratic(
        &system,
        MonomialOrder::GradedReverseLexicographic
    ));
    for order in [
        MonomialOrder::GradedLexicographic,
        MonomialOrder::Lexicographic,
    ] {
        assert!(!F4Reduction::admits_dense_quadratic(&system, order));
    }
}

/// Cyclic (degrees past two), Katsura and the planted MQ family (sparse) are refused.
#[test]
fn test_the_rule_refuses_higher_degree_and_sparse_quadratic_input() {
    let grevlex = MonomialOrder::GradedReverseLexicographic;
    assert!(!F4Reduction::admits_dense_quadratic(
        &cyclic::<6, P>(),
        grevlex
    ));
    assert!(!F4Reduction::admits_dense_quadratic(
        &katsura::<6, P>(),
        grevlex
    ));
    let point: Vec<P> = (0..8).map(|i| P::new(2 * i + 3)).collect();
    assert!(!F4Reduction::admits_dense_quadratic(
        &planted::<8, P>(&point),
        grevlex
    ));
}

/// A random quadratic system as sparse as MQ10 (a sixth of its monomials) is admitted.
#[test]
fn test_the_rule_admits_quadratic_input_as_sparse_as_mq10() {
    let thinned: Vec<MultivariatePolynomial<6, P>> = dense_quadratic::<6>(4)
        .iter()
        .enumerate()
        .map(|(g, p)| {
            let terms: Vec<(Monomial<6>, P)> = p
                .terms()
                .iter()
                .enumerate()
                .filter(|(t, _)| (t + g) % 6 == 0)
                .map(|(_, (m, c))| (*m, *c))
                .chain(std::iter::once((
                    Monomial::new(&[1, 1, 0, 0, 0, 0]),
                    P::new(1),
                )))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    assert!(F4Reduction::admits_dense_quadratic(
        &thinned,
        MonomialOrder::GradedReverseLexicographic
    ));
}

/// A linear generator, as Katsura's, takes a dense quadratic system out of the regime.
#[test]
fn test_the_rule_refuses_a_quadratic_system_with_a_linear_generator() {
    let mut system = dense_quadratic::<5>(5);
    system.push(MultivariatePolynomial::new(&[
        (Monomial::new(&[1, 0, 0, 0, 0]), P::new(1)),
        (Monomial::new(&[0, 1, 0, 0, 0]), P::new(2)),
        (Monomial::one(), P::new(3)),
    ]));
    assert!(!F4Reduction::admits_dense_quadratic(
        &system,
        MonomialOrder::GradedReverseLexicographic
    ));
}

/// Fewer generators than variables is not MQ-shaped, however dense.
#[test]
fn test_the_rule_refuses_an_underdetermined_dense_quadratic_system() {
    let system = dense_quadratic::<5>(2);
    assert!(!F4Reduction::admits_dense_quadratic(
        &system[..4],
        MonomialOrder::GradedReverseLexicographic
    ));
}

/// Admitted input runs exactly the forced fewest-terms + FL configuration, with the shipping basis.
#[test]
fn test_the_switch_on_admitted_input_runs_fewest_terms_and_fl() {
    let system = dense_quadratic::<5>(3);
    let grevlex = MonomialOrder::GradedReverseLexicographic;
    let (shipping, shipping_work) = work(&system, grevlex, &with_rule(false));
    let (ruled, ruled_work) = work(&system, grevlex, &with_rule(true));
    let (_, forced_work) = work(&system, grevlex, &forced_fewest_fl());
    assert_eq!(ruled, shipping);
    assert_eq!(ruled_work, forced_work);
    assert_ne!(
        ruled_work, shipping_work,
        "the system must tell the arms apart"
    );
}

/// Refused input, and admitted input under grlex, keep the shipping rule's work exactly.
#[test]
fn test_the_switch_on_refused_input_keeps_the_shipping_rule() {
    let grevlex = MonomialOrder::GradedReverseLexicographic;
    let cyclic = cyclic::<6, P>();
    assert_eq!(
        work(&cyclic, grevlex, &with_rule(true)),
        work(&cyclic, grevlex, &with_rule(false))
    );
    let dense = dense_quadratic::<5>(3);
    let grlex = MonomialOrder::GradedLexicographic;
    assert_eq!(
        work(&dense, grlex, &with_rule(true)),
        work(&dense, grlex, &with_rule(false))
    );
}

/// The switch is off at every preset.
#[test]
fn test_the_switch_is_off_at_every_preset() {
    for options in [
        F4Options::baseline(),
        F4Options::recommended(),
        F4Options::conventional(),
        F4Options::default(),
    ] {
        assert!(!options.reduction.dense_quadratic_fewest_fl);
    }
}
