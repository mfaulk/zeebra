//! #2459: the dispatch rules of M46 package R, each as its decision table.

use super::*;
use crate::{
    fields::BabyBear,
    grobner::{sigf4::tests::chandrasekhar_h, DispatchFeatures},
};

/// The decision at `count` workers under `configure`.
fn decided<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
    configure: impl FnOnce(&mut F4Options),
) -> (F4Options, SignatureDispatch) {
    let options = workers(count).configured(configure);
    let decision = signature_route(system, GREVLEX, &options).expect("graded");
    (options, decision)
}

fn coprime_rule(options: &mut F4Options) {
    options.signature.coprime_stop_on_overdetermined = true;
}

fn bilinear_rule(options: &mut F4Options) {
    options.signature.sparse_bilinear_parallel = true;
}

/// M40's guard shapes at one field: Eco-12 to -14, Katsura-12 and -13, Noon-9 and -10, dense
/// MQ-11 and -12, Chandrasekhar-H 11 to 14.
fn guards<F: FiniteField>(mut each: impl FnMut(&dyn Fn(usize, fn(&mut F4Options)) -> Decision)) {
    macro_rules! shape {
        ($system:expr) => {{
            let system = $system;
            each(&|count, rule| {
                let (options, on) = decided(&system, count, rule);
                let off = decide(&system, count);
                Decision {
                    stop: routed_options::<F>(&options, &on).coprime_stop,
                    moved: (&on.route, on.workers) != (&off.route, off.workers),
                    on,
                }
            });
        }};
    }
    shape!(eco::<12, F>());
    shape!(eco::<13, F>());
    shape!(eco::<14, F>());
    shape!(katsura::<12, F>());
    shape!(katsura::<13, F>());
    shape!(noon::<9, F>());
    shape!(noon::<10, F>());
    shape!(dense_quadratic::<11, F>(1));
    shape!(dense_quadratic::<12, F>(1));
    shape!(chandrasekhar_h::<11, F>());
    shape!(chandrasekhar_h::<12, F>());
    shape!(chandrasekhar_h::<13, F>());
    shape!(chandrasekhar_h::<14, F>());
}

struct Decision {
    on: SignatureDispatch,
    /// Whether the routed signature options carry the coprime stop.
    stop: bool,
    /// Whether the rule changed the route or the team.
    moved: bool,
}

/// Both dispatch rules are the default: with no option set a planted shape carries the stop at
/// every count, and a sparse bilinear row keeps the signature route with the stop below the
/// worker floor and ships from it.
#[test]
fn test_the_default_options_carry_both_dispatch_rules() {
    let shipping = |count| F4Options {
        parallel: workers(count).parallel,
        ..F4Options::default()
    };
    let planted = dense::<12, Zp32003>(24, 2, 7);
    let sparse = sparse_seeded::<14, BabyBear>(7, 17, 150, 3);
    for count in [1, 8, 32] {
        let decision = signature_route(&planted, GREVLEX, &shipping(count)).expect("graded");
        assert!(decision.coprime_stop_on_overdetermined, "{count}");
        let decision = signature_route(&sparse, GREVLEX, &shipping(count)).expect("graded");
        if count >= DispatchFeatures::SPARSE_BILINEAR_MIN_WORKERS {
            let shipped = SignatureRoute::Shipping(ShippingReason::SparseBilinear);
            assert_eq!(decision.route, shipped, "{count}");
            assert!(!decision.coprime_stop_on_overdetermined);
        } else {
            assert_eq!(decision.route, SignatureRoute::Signature, "{count}");
            assert!(decision.coprime_stop_on_overdetermined);
        }
    }
}

/// The coprime-stop rule fires on overdetermined input the dispatcher keeps on the signature
/// route, at every count, and moves no route or team: planted MQ's shape (24 dense quadratics in
/// 12 variables), MinRank's minors (28 dense sextics in 7) and a sparse bilinear row of 17
/// equations in 14.
#[test]
fn test_the_coprime_rule_fires_on_overdetermined_signature_input() {
    fn fires<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (options, on) = decided(system, count, coprime_rule);
            let off = decide(system, count);
            assert_eq!(on.route, SignatureRoute::Signature, "{count}");
            assert_eq!((&on.route, on.workers), (&off.route, off.workers));
            assert!(on.features.overdetermined() && on.coprime_stop_on_overdetermined);
            assert!(!off.coprime_stop_on_overdetermined);
            assert!(routed_options::<F>(&options, &on).coprime_stop);
            assert!(!routed_options::<F>(&workers(count), &off).coprime_stop);
        }
    }
    fires(&dense::<12, Zp32003>(24, 2, 7));
    fires(&dense::<12, BabyBear>(13, 2, 7));
    fires(&dense::<7, Zp32003>(28, 6, 1784));
    fires(&sparse_seeded::<14, BabyBear>(7, 17, 150, 3));
}

/// The coprime-stop rule fires on no square input and on none the dispatcher ships: M40's 24
/// guard shapes (13 at a 31-bit field, 11 at a 64-bit one; Chandrasekhar-H 13 and Katsura-12 are
/// the two that blocked the unconditioned switch), the square seeded bilinear 4x12 row, and an
/// overdetermined Kipnis-Shamir row, which takes conventional F4.
#[test]
fn test_the_coprime_rule_fires_on_no_guard_and_no_shipped_input() {
    let quiet = |decide: &dyn Fn(usize, fn(&mut F4Options)) -> Decision| {
        for count in [1, 8, 32] {
            let decision = decide(count, coprime_rule);
            assert!(!decision.on.features.overdetermined(), "{count}");
            assert!(!decision.on.coprime_stop_on_overdetermined && !decision.stop);
            assert!(!decision.moved, "{count}");
        }
    };
    guards::<BabyBear>(quiet);
    guards::<Goldilocks>(quiet);
    for count in [1, 8, 32] {
        let (options, square) =
            decided(&seeded_bilinear::<16, BabyBear>(4, 0), count, coprime_rule);
        assert_eq!(square.route, SignatureRoute::Signature);
        assert!(!square.coprime_stop_on_overdetermined);
        assert!(!routed_options::<BabyBear>(&options, &square).coprime_stop);
        let (options, shipped) = decided(
            &kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1),
            count,
            coprime_rule,
        );
        assert_eq!(
            shipped.route,
            SignatureRoute::Shipping(ShippingReason::Bilinear)
        );
        assert!(shipped.features.overdetermined() && !shipped.coprime_stop_on_overdetermined);
        assert!(!routed_options::<Zp32003>(&options, &shipped).coprime_stop);
    }
}

/// With the coprime-stop rule set the entry point returns conventional F4's basis, on a planted
/// overdetermined system where the stop can fire and on a square one where the rule is silent.
#[test]
fn test_entry_point_equals_shipping_f4_under_the_coprime_rule() {
    // Ten dense quadratics in six variables through the point (1, 2, 3, 4, 5, 6).
    let point: Vec<Zp32003> = (1..=6).map(Zp32003::new).collect();
    let planted: Vec<MultivariatePolynomial<6, Zp32003>> = dense::<6, Zp32003>(10, 2, 11)
        .into_iter()
        .map(|g| {
            let value = g.eval(&point);
            g - MultivariatePolynomial::new(&[(crate::Monomial::new(&[0; 6]), value)])
        })
        .collect();
    for system in [planted, katsura::<6, Zp32003>()] {
        let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
            .expect("completes")
            .0;
        for count in [1, 2] {
            let (options, decision) = decided(&system, count, coprime_rule);
            assert_eq!(decision.route, SignatureRoute::Signature);
            assert_eq!(
                f4_signature(&system, GREVLEX, &options),
                Ok(expected.clone())
            );
        }
    }
}

/// The sparse bilinear rule's worker table: a row #1858's shape admits keeps the signature route
/// below `SPARSE_BILINEAR_MIN_WORKERS` and takes conventional F4 from it; the unconditioned
/// switch takes it at every count, one worker included, which is the cell that blocked it.
#[test]
fn test_the_sparse_bilinear_rule_holds_from_its_worker_floor() {
    assert_eq!(DispatchFeatures::SPARSE_BILINEAR_MIN_WORKERS, 8);
    let system = sparse_seeded::<14, BabyBear>(7, 17, 150, 3);
    let shipped = SignatureRoute::Shipping(ShippingReason::SparseBilinear);
    for count in [1, 2, 4, 7, 8, 16, 32] {
        let (_, on) = decided(&system, count, bilinear_rule);
        assert!(on.features.sparse_bilinear(), "{count}");
        assert_eq!(
            on.features.sparse_bilinear_parallel(),
            count >= 8,
            "{count}"
        );
        if count >= 8 {
            assert_eq!(on.route, shipped, "{count}");
        } else {
            assert_eq!(on.route, SignatureRoute::Signature, "{count}");
            assert_eq!((on.route, on.workers), {
                let off = decide(&system, count);
                (off.route, off.workers)
            });
        }
        assert_eq!(decide_sparse_bilinear(&system, count, false).route, shipped);
    }
}

/// The sparse bilinear rule moves no input its shape does not admit: the guard shapes, the full
/// seeded 4x12 row, the square phosphorylation model, and a sparse row of 12 variables, under
/// #1858's floor of 14.
#[test]
fn test_the_sparse_bilinear_rule_moves_no_other_shape() {
    let unmoved = |decide: &dyn Fn(usize, fn(&mut F4Options)) -> Decision| {
        for count in [1, 8, 32] {
            assert!(!decide(count, bilinear_rule).moved, "{count}");
        }
    };
    guards::<BabyBear>(unmoved);
    guards::<Goldilocks>(unmoved);
    fn same<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (on, off) = (
                decided(system, count, bilinear_rule).1,
                decide(system, count),
            );
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    same(&seeded_bilinear::<16, BabyBear>(4, 0));
    same(&phosphorylation::<24, crate::fields::Mersenne31>(7));
    same(&sparse_seeded::<12, BabyBear>(6, 18, 100, 2));
}

/// On the route the sparse bilinear rule takes, the entry point returns the shipping F4's basis.
#[test]
fn test_entry_point_equals_shipping_f4_under_the_sparse_bilinear_rule() {
    let system = sparse_seeded::<14, Zp32003>(7, 28, 150, 3);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    let options = workers(8).configured(bilinear_rule);
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseBilinear)
    );
    assert_eq!(basis, Ok(expected));
}
