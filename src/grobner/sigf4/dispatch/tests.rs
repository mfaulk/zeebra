use std::time::Duration;

use super::{
    f4_signature, f4_signature_reported, routed_options, signature_options, signature_route,
    Cascade, DispatchFeatures, ShippingReason, SignatureDispatch, SignatureRoute,
    SIGNATURE_CROSSOVER_TERMS, SIGNATURE_CROSSOVER_VARIABLES, SIGNATURE_CROSSOVER_WIDE_WORKERS,
    SIGNATURE_CROSSOVER_WORKERS, SIGNATURE_MIN_VARIABLES, SIGNATURE_SMALL_TEAM,
    SIGNATURE_SMALL_TEAM_TERMS, SIGNATURE_SMALL_TEAM_VARIABLES,
    SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS, SIGNATURE_SPARSE_CUBIC_MIN_DEGREE,
    SIGNATURE_SPARSE_CUBIC_WORKERS, SIGNATURE_SPARSE_DENSITY, SIGNATURE_SPARSE_MIN_DEGREE,
};
use crate::{
    fields::{Gf256, PrimeFieldElement64, Zp2, Zp2147483647, Zp32003},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura, noon, reimer},
        f4::{
            certify_f4_output, f4_with_options, F4Error, F4Lanes, F4Limits, F4Options, F4Parallel,
            F4Reduction, F4Verification, Gf2Elimination, ParallelForward, ParallelSymbolic,
        },
        sigf4::{SigF4Error, SigF4Options},
    },
    poly::{BlockOrder, BlockOrderKind, MonomialOrder, WeightedTieBreak},
    FiniteField, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GRADED: [MonomialOrder; 2] = [
    MonomialOrder::GradedReverseLexicographic,
    MonomialOrder::GradedLexicographic,
];

fn route<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> SignatureRoute {
    signature_route(system, GREVLEX, &workers(1))
        .expect("graded")
        .route
}

/// The dispatch decision at `count` workers.
fn decide<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    signature_route(system, GREVLEX, &workers(count)).expect("graded")
}

/// `N` generators, each with every monomial of degree at most two and a nonzero pseudorandom
/// coefficient: the dense MQ shape.
fn dense_quadratic<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let mut state = seed;
    let mut monomials = vec![[0u32; N]];
    for i in 0..N {
        let mut e = [0; N];
        e[i] = 1;
        monomials.push(e);
        for j in i..N {
            let mut e = [0; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(e);
        }
    }
    (0..N)
        .map(|_| {
            let terms: Vec<_> = monomials
                .iter()
                .map(|e| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (crate::Monomial::new(e), F::new(1 + (state >> 33) % 30000))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// `count` generators in `N` variables, each with every monomial of degree at most `degree` and a
/// nonzero pseudorandom coefficient: the shape of gamba's MinRank minors (all of one degree, dense).
fn dense<const N: usize, F: FiniteField>(
    count: usize,
    degree: u32,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut monomials = vec![[0u32; N]];
    for _ in 0..degree {
        let mut next = monomials.clone();
        for e in &monomials {
            for i in 0..N {
                let mut f = *e;
                f[i] += 1;
                if f.iter().sum::<u32>() <= degree {
                    next.push(f);
                }
            }
        }
        next.sort_unstable();
        next.dedup();
        monomials = next;
    }
    let mut state = seed;
    (0..count)
        .map(|_| {
            let terms: Vec<_> = monomials
                .iter()
                .map(|e| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (crate::Monomial::new(e), F::new(1 + (state >> 33) % 30000))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// Options capping both the forward and the symbolic team at `count`, with M46's two dispatch
/// rules cleared: the tables in this file are the dispatcher's without them, and `tests/rules.rs`
/// has each rule's table against these.
fn workers(count: usize) -> F4Options {
    F4Options {
        parallel: F4Parallel {
            forward: ParallelForward::Forced { workers: count },
            symbolic: if count == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto { max_workers: count }
            },
        },
        ..F4Options::conventional()
    }
    .configured(|options| {
        options.signature.coprime_stop_on_overdetermined = false;
        options.signature.sparse_bilinear_parallel = false;
    })
}

fn non_graded<const N: usize>() -> Vec<MonomialOrder> {
    vec![
        MonomialOrder::Lexicographic,
        MonomialOrder::weighted(&[1; N], WeightedTieBreak::ReverseLexicographic)
            .expect("positive weights"),
        MonomialOrder::Block(
            BlockOrder::checked(
                N,
                N / 2,
                BlockOrderKind::GradedReverseLexicographic,
                BlockOrderKind::GradedReverseLexicographic,
            )
            .expect("two blocks"),
        ),
    ]
}

/// The entry point's basis equals the shipping F4's under the same options, and certifies.
fn agrees<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
    for order in GRADED {
        for count in [1, 4] {
            let options = F4Options {
                verification: F4Verification {
                    certify: true,
                    max_certify_time: Some(Duration::from_secs(600)),
                    ..workers(count).verification
                },
                ..workers(count)
            };
            let expected = f4_with_options(system, order, &workers(count))
                .expect("shipping F4 finishes")
                .0;
            let (actual, report) = f4_signature_reported(system, order, &options);
            let actual = actual.expect("entry point finishes");
            assert_eq!(
                actual, expected,
                "{order:?}, {count} workers, {:?}",
                report.route
            );
            assert!(certify_f4_output(system, &actual, order).checks_passed());
        }
    }
}

/// Lex, `Weighted` and `Block` are refused with `Unsupported` before either engine runs, whichever
/// route the input would take, at two fields.
#[test]
fn test_every_non_graded_order_is_unsupported_on_every_route() {
    fn refused<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for order in non_graded::<N>() {
            let (result, report) = f4_signature_reported(system, order, &F4Options::conventional());
            assert!(
                matches!(result, Err(SigF4Error::Unsupported { .. })),
                "{order:?}"
            );
            assert_eq!(report.features.generators, 0, "no feature was read");
            assert!(matches!(
                signature_route(system, order, &F4Options::conventional()),
                Err(SigF4Error::Unsupported { .. })
            ));
        }
    }
    refused(&katsura::<4, Zp32003>());
    refused(&katsura::<7, Zp32003>());
    refused(&cyclic::<6, Goldilocks>());
    refused(&katsura::<7, Goldilocks>());
}

/// One generator per entry of `degrees`, holding one monomial in `stride` of those of degree at
/// most its own, the pure power of the first variable always among them, with nonzero pseudorandom
/// coefficients: the planted mixed-degree shape (#1151) at density about `1 / stride`.
fn mixed_degrees<const N: usize, F: FiniteField>(
    degrees: &[u32],
    stride: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    fn extend<const N: usize>(at: usize, left: u32, e: &mut [u32; N], out: &mut Vec<[u32; N]>) {
        if at == N {
            out.push(*e);
            return;
        }
        for k in (0..=left).rev() {
            e[at] = k;
            extend(at + 1, left - k, e, out);
        }
        e[at] = 0;
    }
    let mut state = seed;
    degrees
        .iter()
        .map(|&degree| {
            let mut monomials = Vec::new();
            extend(0, degree, &mut [0; N], &mut monomials);
            let terms: Vec<_> = monomials
                .iter()
                .step_by(stride)
                .map(|e| {
                    state = state
                        .wrapping_mul(6364136223846793005)
                        .wrapping_add(1442695040888963407);
                    (crate::Monomial::new(e), F::new(1 + (state >> 33) % 30000))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// Every spread-degree shape #1249 and #1151 read stays on the shipping F4 at every worker count:
/// Cyclic (degrees 1..n), Reimer (2..n+1) and dense planted mixed-degree systems.
#[test]
fn test_spread_degrees_route_to_shipping() {
    let expected = SignatureRoute::Shipping(ShippingReason::DegreeSpread);
    assert_eq!(route(&cyclic::<6, Zp32003>()), expected);
    let dense = mixed_degrees::<7, Zp2147483647>(&[2, 2, 2, 2, 4, 4, 4], 1, 7);
    assert_eq!(decide(&dense, 1).features.density(), 1.0);
    for count in [1, 2, 16] {
        assert_eq!(decide(&cyclic::<7, Goldilocks>(), count).route, expected);
        assert_eq!(decide(&cyclic::<8, Zp2147483647>(), count).route, expected);
        assert_eq!(decide(&reimer::<6, Zp2147483647>(), count).route, expected);
        assert_eq!(decide(&dense, count).route, expected);
    }
}

/// Inputs in fewer than six variables go to the shipping F4, counting only variables that appear.
#[test]
fn test_small_inputs_route_to_shipping() {
    let small = SignatureRoute::Shipping(ShippingReason::Small);
    assert_eq!(route(&katsura::<4, Zp32003>()), small);
    assert_eq!(route(&cyclic::<5, Goldilocks>()), small);
    let embedded: Vec<MultivariatePolynomial<8, Zp32003>> = katsura::<4, Zp32003>()
        .iter()
        .map(|p| {
            MultivariatePolynomial::new(
                &p.terms()
                    .iter()
                    .map(|(m, c)| {
                        let mut e = [0; 8];
                        e[..4].copy_from_slice(m.exponents());
                        (crate::Monomial::new(&e), *c)
                    })
                    .collect::<Vec<_>>(),
            )
        })
        .collect();
    assert_eq!(route(&embedded), small);
    assert_eq!(SIGNATURE_MIN_VARIABLES, 6);
}

/// A linear system has no signature work to save and goes to the shipping F4.
#[test]
fn test_linear_inputs_route_to_shipping() {
    let linear: Vec<_> = katsura::<7, Zp32003>()
        .into_iter()
        .filter(|p| p.degree() == 1)
        .collect();
    assert_eq!(
        route(&linear),
        SignatureRoute::Shipping(ShippingReason::Linear)
    );
}

/// Katsura (degree 2), Eco (degrees 2 and 3) and Noon (degree 3) take the signature engine.
#[test]
fn test_near_uniform_degrees_route_to_signature() {
    assert_eq!(route(&katsura::<7, Zp32003>()), SignatureRoute::Signature);
    assert_eq!(route(&eco::<7, Goldilocks>()), SignatureRoute::Signature);
    assert_eq!(route(&noon::<6, Zp32003>()), SignatureRoute::Signature);
    let features = decide(&eco::<7, Goldilocks>(), 1).features;
    assert_eq!((features.min_nonlinear_degree, features.max_degree), (2, 3));
}

/// #1674: an input conventional F4 may eliminate bit-packed (characteristic two, every coefficient
/// one) routes to it at every worker count, over GF(2) and GF(2⁸) alike, and returns its basis; a
/// coefficient outside GF(2), or the packed route switched off, keeps the signature engine.
#[test]
fn test_packable_inputs_route_to_shipping() {
    let packed = SignatureRoute::Shipping(ShippingReason::Packed);
    for count in [1, 4, 16] {
        assert_eq!(decide(&eco::<8, Zp2>(), count).route, packed);
        assert_eq!(decide(&katsura::<8, Gf256>(), count).route, packed);
    }
    assert!(decide(&eco::<8, Zp2>(), 1).features.unit_characteristic_two);
    assert!(
        !decide(&eco::<8, Zp32003>(), 1)
            .features
            .unit_characteristic_two
    );
    // One generator scaled by an element outside the prime subfield.
    let mut mixed = katsura::<8, Gf256>();
    let scaled: Vec<_> = mixed[1]
        .terms()
        .iter()
        .map(|(m, c)| (*m, *c * Gf256::new(2)))
        .collect();
    mixed[1] = MultivariatePolynomial::new(&scaled);
    assert!(!decide(&mixed, 1).features.unit_characteristic_two);
    assert_eq!(route(&mixed), SignatureRoute::Signature);
    let generic = F4Options {
        reduction: F4Reduction {
            gf2_elimination: Gf2Elimination::Generic,
            ..workers(1).reduction
        },
        ..workers(1)
    };
    let unpacked = signature_route(&eco::<8, Zp2>(), GREVLEX, &generic).expect("graded");
    assert_eq!(unpacked.route, SignatureRoute::Signature);
    agrees(&eco::<7, Zp2>());
}

/// On every route, at one and four workers and both graded orders, the entry point returns the
/// shipping F4's reduced basis and it certifies.
#[test]
fn test_entry_point_equals_shipping_f4_on_every_route() {
    agrees(&katsura::<4, Zp32003>());
    agrees(&cyclic::<6, Goldilocks>());
    agrees(&katsura::<6, Zp32003>());
    agrees(&eco::<6, Goldilocks>());
    agrees(&noon::<6, Goldilocks>());
    agrees(&mixed_degrees::<6, Zp2147483647>(&[2, 2, 2, 2, 2, 4], 1, 9));
}

/// A zero wall budget on the signature route is the shipping F4's typed time stop.
#[test]
fn test_wall_budget_is_a_typed_error() {
    for count in [1, 4] {
        let options = F4Options {
            limits: F4Limits {
                max_wall_time: Some(Duration::ZERO),
                ..workers(count).limits
            },
            ..workers(count)
        };
        let (result, report) = f4_signature_reported(&katsura::<7, Zp32003>(), GREVLEX, &options);
        assert_eq!(report.route, SignatureRoute::Signature);
        assert!(matches!(
            result,
            Err(SigF4Error::Budget(F4Error::TimeBudgetExceeded { .. }))
        ));
    }
}

/// The signature route's certificate runs under `max_certify_time`, and its stop is typed and not a
/// rejection (#912).
#[test]
fn test_certification_budget_is_a_typed_stop() {
    let options = F4Options {
        verification: F4Verification {
            certify: true,
            max_certify_time: Some(Duration::ZERO),
            ..workers(2).verification
        },
        ..workers(2)
    };
    let (result, report) = f4_signature_reported(&katsura::<7, Goldilocks>(), GREVLEX, &options);
    assert_eq!(report.route, SignatureRoute::Signature);
    let Err(SigF4Error::Budget(error)) = result else {
        panic!("expected a stop, got {result:?}");
    };
    assert!(matches!(
        error,
        F4Error::CertificationTimeBudgetExceeded { .. }
    ));
    assert_eq!(error.limit_name(), "max_certify_time");
}

/// A signature-engine size refusal reruns the shipping F4 with the caller's options and reports the
/// limit that was crossed; the shipping F4's own refusal comes back typed.
#[test]
fn test_signature_size_limit_falls_back_to_shipping() {
    let system = katsura::<7, Zp32003>();
    let options = F4Options {
        limits: F4Limits {
            max_matrix_rows: 1,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let (result, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert!(matches!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::Fallback(F4Error::TooManyRows { .. }))
    ));
    assert_eq!(
        result,
        f4_with_options(&system, GREVLEX, &options)
            .map(|(basis, _)| basis)
            .map_err(SigF4Error::Budget)
    );
}

/// The dispatch reads features only: computing them takes well under a millisecond on Katsura-7.
#[test]
fn test_dispatch_is_cheap_and_recorded() {
    let (result, report) = f4_signature_reported(
        &katsura::<7, Zp32003>(),
        GREVLEX,
        &F4Options::conventional(),
    );
    assert!(result.is_ok());
    assert_eq!(report.features.generators, 7);
    assert_eq!(report.features.variables, 7);
    assert!(
        report.dispatch < Duration::from_millis(50),
        "{:?}",
        report.dispatch
    );
    assert_eq!(
        f4_signature(
            &katsura::<7, Zp32003>(),
            GREVLEX,
            &F4Options::conventional()
        ),
        result
    );
}

/// `system` with every term `x_k^2` removed: no top form has a pure power of `x_k`, so the
/// coordinate point `e_k` is a zero of every top form.
fn without_square<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    k: usize,
) -> Vec<MultivariatePolynomial<N, F>> {
    system
        .iter()
        .map(|p| {
            let terms: Vec<_> = p
                .terms()
                .iter()
                .filter(|(m, _)| m.exponents()[k] != 2)
                .map(|(m, c)| (*m, *c))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// A dense quadratic in the crossover band with one square removed (650 terms, a coordinate zero
/// of every top form) takes the signature engine below `SIGNATURE_CROSSOVER_WIDE_WORKERS` workers
/// and the shipping F4 from there up, at three fields. Quadratics just outside the band, and dense
/// quadratics inside it (every top form has every square, so there is no witness), keep the
/// signature engine at every worker count (#978: mq-random-10 / Goldilocks is the dense shape).
#[test]
fn test_quadratic_in_the_band_crosses_to_shipping_at_the_worker_threshold() {
    fn crosses<const N: usize, F: FiniteField>() {
        let dense = dense_quadratic::<N, F>(N as u64);
        let witnessed = without_square(&dense, N / 2);
        assert_eq!(decide(&dense, 16).features.infinity_witness, None);
        assert_eq!(
            decide(&witnessed, 16).features.infinity_witness,
            Some(N / 2)
        );
        for count in 1..=16 {
            let report = decide(&dense, count);
            assert_eq!(
                report.route,
                SignatureRoute::Signature,
                "dense, {N} variables, {count} workers"
            );
            assert_eq!(report.features.workers, count);
            let report = decide(&witnessed, count);
            let expected = if SIGNATURE_CROSSOVER_VARIABLES.contains(&N)
                && count >= SIGNATURE_CROSSOVER_WIDE_WORKERS
            {
                SignatureRoute::Shipping(ShippingReason::WorkerCrossover)
            } else {
                SignatureRoute::Signature
            };
            assert_eq!(
                report.route, expected,
                "witnessed, {N} variables, {count} workers"
            );
        }
    }
    assert_eq!(SIGNATURE_CROSSOVER_WORKERS, 4);
    assert_eq!(SIGNATURE_CROSSOVER_WIDE_WORKERS, 16);
    assert_eq!(SIGNATURE_CROSSOVER_VARIABLES, 10..=10);
    crosses::<10, Zp32003>();
    crosses::<10, Zp2147483647>();
    crosses::<10, Goldilocks>();
    crosses::<9, Zp32003>();
    crosses::<11, Goldilocks>();
}

/// `N` quadratics with exactly `terms` terms between them: `x_i^2 + c*x_(i+1)` plus distinct mixed
/// monomials. With `witness`, the first leads with `x0*x2` in place of `x0^2`, so no top form has
/// a pure power of `x0`.
fn sparse_quadratic<const N: usize, F: FiniteField>(
    terms: usize,
    witness: bool,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut extra = terms.checked_sub(2 * N).expect("two terms per generator");
    let system: Vec<_> = (0..N)
        .map(|i| {
            let mut lead = [0; N];
            lead[i] = 2;
            if i == 0 && witness {
                lead = [0; N];
                lead[0] = 1;
                lead[2] = 1;
            }
            let mut linear = [0; N];
            linear[(i + 1) % N] = 1;
            let mut list = vec![
                (crate::Monomial::new(&lead), F::one()),
                (crate::Monomial::new(&linear), F::new(i as u64 + 1)),
            ];
            for a in 0..N {
                for b in a + 1..N {
                    if extra > 0 && (i, a, b) != (0, 0, 2) {
                        let mut e = [0; N];
                        e[a] = 1;
                        e[b] = 1;
                        list.push((crate::Monomial::new(&e), F::new((a + b) as u64 + 2)));
                        extra -= 1;
                    }
                }
            }
            MultivariatePolynomial::new(&list)
        })
        .collect();
    assert_eq!(extra, 0, "{terms} terms do not fit");
    system
}

/// #1141: an in-band input (ten variables, quadratic, infinity witness) with fewer than
/// `SIGNATURE_CROSSOVER_TERMS` terms keeps the signature engine at one to three workers and takes
/// the shipping F4 at 4, 8 and 16, at two fields.
#[test]
fn test_in_band_below_the_term_threshold_crosses_from_four_workers() {
    fn check<F: FiniteField>() {
        for terms in [20, 95, SIGNATURE_CROSSOVER_TERMS - 1] {
            let system = sparse_quadratic::<10, F>(terms, true);
            for count in [1, 2, 3, 4, 8, 15, 16, 32] {
                let report = decide(&system, count);
                assert_eq!(report.features.terms, terms);
                assert_eq!(report.features.infinity_witness, Some(0));
                let expected = if count >= SIGNATURE_CROSSOVER_WORKERS {
                    SignatureRoute::Shipping(ShippingReason::WorkerCrossover)
                } else {
                    SignatureRoute::Signature
                };
                assert_eq!(report.route, expected, "{terms} terms, {count} workers");
            }
        }
    }
    assert_eq!(SIGNATURE_CROSSOVER_TERMS, 114);
    check::<Zp32003>();
    check::<Zp2147483647>();
}

/// #1141: an in-band input with `SIGNATURE_CROSSOVER_TERMS` terms or more keeps the signature
/// engine at 1, 4 and 8 workers, on the caller's full team, and takes the shipping F4 only from
/// `SIGNATURE_CROSSOVER_WIDE_WORKERS` (16) up, at two fields.
#[test]
fn test_in_band_at_or_above_the_term_threshold_crosses_only_at_sixteen_workers() {
    fn check<F: FiniteField>() {
        for terms in [SIGNATURE_CROSSOVER_TERMS, 115, 154] {
            let system = sparse_quadratic::<10, F>(terms, true);
            for count in [1, 2, 4, 8, 15, 16, 32] {
                let report = decide(&system, count);
                assert_eq!(report.features.terms, terms);
                assert_eq!(report.features.infinity_witness, Some(0));
                let expected = if count >= SIGNATURE_CROSSOVER_WIDE_WORKERS {
                    SignatureRoute::Shipping(ShippingReason::WorkerCrossover)
                } else {
                    SignatureRoute::Signature
                };
                assert_eq!(report.route, expected, "{terms} terms, {count} workers");
                assert_eq!(report.workers, count);
            }
        }
    }
    check::<Zp32003>();
    check::<Zp2147483647>();
}

/// #1141: the term threshold moves nothing outside the band. On either side of it, at 1, 4, 8 and
/// 16 workers, a quadratic keeps the signature engine without the infinity witness or at 9 or 11
/// variables, and a ten-variable witness-bearing input under graded-lex stays on `Order`.
#[test]
fn test_term_threshold_leaves_inputs_outside_the_band_alone() {
    for terms in [SIGNATURE_CROSSOVER_TERMS - 1, SIGNATURE_CROSSOVER_TERMS] {
        for count in [1, 4, 8, 16] {
            let signature = SignatureRoute::Signature;
            let no_witness = sparse_quadratic::<10, Zp32003>(terms, false);
            assert_eq!(decide(&no_witness, count).features.infinity_witness, None);
            assert_eq!(decide(&no_witness, count).route, signature);
            let nine = sparse_quadratic::<9, Zp32003>(terms, true);
            assert_eq!(decide(&nine, count).route, signature);
            let eleven = sparse_quadratic::<11, Goldilocks>(terms, true);
            assert_eq!(decide(&eleven, count).route, signature);
            let in_band = sparse_quadratic::<10, Zp32003>(terms, true);
            let graded_lex = signature_route(
                &in_band,
                MonomialOrder::GradedLexicographic,
                &workers(count),
            )
            .expect("graded");
            assert_eq!(
                graded_lex.route,
                SignatureRoute::Shipping(ShippingReason::Order)
            );
        }
    }
}

/// Katsura-10 is quadratic in ten variables, but each of its quadratics carries `x_k^2` for some
/// `k` and together they carry every square, so it has no coordinate zero at infinity and keeps
/// the signature engine at every worker count. At GF(2³¹−1) and 16 workers that engine is 0.601×
/// conventional F4 (#978).
#[test]
fn test_katsura10_keeps_the_signature_engine_at_every_worker_count() {
    fn keeps<F: FiniteField>() {
        let system = katsura::<10, F>();
        for count in [1, 2, 4, 8, 16] {
            let report = decide(&system, count);
            assert_eq!(report.features.variables, 10);
            assert_eq!(report.features.infinity_witness, None);
            assert_eq!(report.route, SignatureRoute::Signature, "{count} workers");
        }
    }
    keeps::<Zp32003>();
    keeps::<Zp2147483647>();
}

/// #1271: the smallest live budget that keeps Katsura-7 on the signature route at one worker keeps
/// it there at every team size, with the same basis, so a refusal does not depend on the CPUs
/// the caller granted.
#[test]
fn test_live_budget_that_suffices_at_one_worker_suffices_at_every_team() {
    let system = katsura::<7, Zp32003>();
    let budget = |count: usize, bytes: usize| F4Options {
        limits: F4Limits {
            max_live_bytes: bytes,
            ..workers(count).limits
        },
        ..workers(count)
    };
    let completes = |count: usize, bytes: usize| {
        let (result, report) = f4_signature_reported(&system, GREVLEX, &budget(count, bytes));
        (report.route == SignatureRoute::Signature).then(|| result.expect("it completed"))
    };
    let (mut refused, mut enough) = (0, F4Options::conventional().limits.max_live_bytes);
    while enough - refused > 1 {
        let middle = refused + (enough - refused) / 2;
        if completes(1, middle).is_some() {
            enough = middle;
        } else {
            refused = middle;
        }
    }
    assert!(refused > 0, "some budget refuses");
    let basis = completes(1, enough).expect("the bisection's upper end completes");
    for count in [2, 4, 8, 16] {
        assert_eq!(
            decide(&system, count).workers,
            count.min(SIGNATURE_SMALL_TEAM)
        );
        // Not `assert_eq!`: a failure would print two whole bases.
        assert!(
            completes(count, enough).as_ref() == Some(&basis),
            "{count} workers: refused, or a different basis"
        );
        assert_eq!(completes(count, refused), None, "{count} workers");
    }
}

/// #1186: the default live budget reaches the signature engine whole, at every team size and
/// entry width, and is the forced engine's own default.
#[test]
fn test_default_live_budget_reaches_the_signature_engine() {
    let shipping = F4Options::conventional();
    assert_eq!(shipping.limits.max_live_bytes, 3_000_000_000);
    assert_eq!(
        SigF4Options::default().max_live_bytes,
        Some(shipping.limits.max_live_bytes)
    );
    for count in [1, 4, 16] {
        assert_eq!(
            signature_options::<Goldilocks>(&shipping, count).max_live_bytes,
            Some(shipping.limits.max_live_bytes)
        );
        assert_eq!(
            signature_options::<crate::fields::Bn254Fr>(&shipping, count).max_live_bytes,
            Some(shipping.limits.max_live_bytes)
        );
    }
}

/// #1186, a limit-only row scaled down: `mq-random-12-s12` at 2^31 - 1 charges 1,112,930,624
/// bytes, so the signature route was refused at 512 MB and conventional F4 finished the row.
/// Katsura-7 under budgets in the same proportion to its own charge is refused at the old default
/// and completes on the signature route at the present one, with conventional F4's basis.
#[test]
fn test_default_live_budget_admits_a_limit_only_row_scaled_down() {
    const ROW_CHARGE: u128 = 1_112_930_624;
    const OLD_DEFAULT: u128 = 512_000_000;
    let system = katsura::<7, Zp32003>();
    let unbounded = SigF4Options {
        max_live_bytes: None,
        ..SigF4Options::default()
    };
    let (basis, statistics) = crate::grobner::sigf4::sig_f4_reported(&system, GREVLEX, &unbounded);
    let basis = basis.expect("Katsura-7 completes");
    let charge = statistics.claim_peak_live_bytes as u128;
    let scaled = |budget: u128| F4Options {
        limits: F4Limits {
            max_live_bytes: usize::try_from(budget * charge / ROW_CHARGE).expect("fits"),
            ..workers(1).limits
        },
        ..workers(1)
    };
    let (_, report) = f4_signature_reported(&system, GREVLEX, &scaled(OLD_DEFAULT));
    assert!(matches!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::Fallback(F4Error::TooManyLiveBytes { .. }))
    ));
    let present = F4Options::conventional().limits.max_live_bytes as u128;
    let (result, report) = f4_signature_reported(&system, GREVLEX, &scaled(present));
    assert_eq!(report.route, SignatureRoute::Signature);
    assert!(
        result.as_ref() == Ok(&basis),
        "the signature route's basis differs"
    );
}

/// The witness reads each generator's top form only: a pure power of `x_k` below the generator's
/// degree does not cover `x_k`, a linear generator covers the variables it contains, a nonzero
/// constant covers every variable, and a variable that appears nowhere is never a witness.
#[test]
fn test_infinity_witness_reads_pure_powers_in_the_top_forms() {
    type F = Zp32003;
    let m = |e: [u32; 3]| crate::Monomial::new(&e);
    let poly = |terms: &[([u32; 3], u64)]| {
        let terms: Vec<_> = terms.iter().map(|&(e, c)| (m(e), F::new(c))).collect();
        MultivariatePolynomial::<3, F>::new(&terms)
    };
    let witness = |system: &[MultivariatePolynomial<3, F>]| {
        signature_route(system, GREVLEX, &workers(1))
            .expect("graded")
            .features
            .infinity_witness
    };
    // x0^2 + x1*x2, x1^2 + x0 (x0 below the top degree), x2^2: e_0 zeros every top form.
    let system = [
        poly(&[([2, 0, 0], 1), ([0, 1, 1], 1)]),
        poly(&[([0, 2, 0], 1), ([1, 0, 0], 1)]),
        poly(&[([0, 0, 2], 1)]),
    ];
    assert_eq!(witness(&system[1..]), Some(0));
    assert_eq!(witness(&system), None);
    // x0*x1 + x2^2 and the linear x0 + x2: x1 has no pure power, x0 and x2 do.
    let system = [
        poly(&[([1, 1, 0], 1), ([0, 0, 2], 1)]),
        poly(&[([1, 0, 0], 1), ([0, 0, 1], 1)]),
    ];
    assert_eq!(witness(&system), Some(1));
    // A nonzero constant generator covers every variable.
    let system = [
        poly(&[([1, 1, 0], 1), ([0, 0, 2], 1)]),
        poly(&[([0, 0, 0], 5)]),
    ];
    assert_eq!(witness(&system), None);
    // Only x0 and x2 appear, and both have pure powers: the absent x1 is not a witness.
    let system = [
        poly(&[([2, 0, 0], 1)]),
        poly(&[([0, 0, 2], 1), ([1, 0, 1], 1)]),
    ];
    assert_eq!(witness(&system), None);
}

/// Every #961 row shape goes to the shipping F4 under graded-lex at every worker count and two
/// fields, with no cascade; grevlex never reports the `Order` reason.
#[test]
fn test_graded_lex_routes_to_shipping_on_every_961_row() {
    fn rule<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 4, 8, 16] {
            let options = workers(count);
            let grlex = signature_route(system, MonomialOrder::GradedLexicographic, &options)
                .expect("graded");
            assert_eq!(
                grlex.route,
                SignatureRoute::Shipping(ShippingReason::Order),
                "{N} variables, {count} workers"
            );
            assert_eq!(grlex.cascade, None);
            assert_eq!(grlex.workers, count);
            let grevlex = signature_route(system, GREVLEX, &options).expect("graded");
            assert_ne!(
                grevlex.route,
                SignatureRoute::Shipping(ShippingReason::Order)
            );
        }
    }
    fn rows<F: FiniteField>() {
        rule(&katsura::<9, F>());
        rule(&katsura::<10, F>());
        rule(&katsura::<11, F>());
        rule(&eco::<11, F>());
        rule(&eco::<12, F>());
        rule(&dense_quadratic::<10, F>(10));
        rule(&dense_quadratic::<11, F>(11));
    }
    rows::<Zp32003>();
    rows::<Goldilocks>();
}

/// Under graded-lex the entry point reports the `Order` route and returns the shipping F4's basis,
/// at one and four workers.
#[test]
fn test_graded_lex_entry_point_runs_the_shipping_f4() {
    let system = katsura::<7, Goldilocks>();
    let order = MonomialOrder::GradedLexicographic;
    for count in [1, 4] {
        let (result, report) = f4_signature_reported(&system, order, &workers(count));
        assert_eq!(
            report.route,
            SignatureRoute::Shipping(ShippingReason::Order)
        );
        assert_eq!(
            result.expect("finishes"),
            f4_with_options(&system, order, &workers(count))
                .expect("shipping F4 finishes")
                .0
        );
    }
}

/// The crossover leaves every other signature input where it was at 16 workers: Katsura-9 and -11
/// on either side of the band, cubics (Noon, Eco), and MQ11's dense shape.
#[test]
fn test_crossover_leaves_other_signature_inputs_alone() {
    let signature = SignatureRoute::Signature;
    assert_eq!(decide(&katsura::<9, Goldilocks>(), 16).route, signature);
    assert_eq!(decide(&katsura::<11, Zp32003>(), 16).route, signature);
    assert_eq!(decide(&noon::<8, Goldilocks>(), 16).route, signature);
    assert_eq!(decide(&eco::<12, Zp32003>(), 16).route, signature);
    let mq11 = dense_quadratic::<11, Goldilocks>(11);
    assert_eq!(decide(&mq11, 16).route, signature);
}

/// The dispatch reports term count, density, the caller's worker cap and the field's width.
#[test]
fn test_dispatch_reports_density_workers_and_field_width() {
    let dense = decide(&dense_quadratic::<6, Zp32003>(6), 3).features;
    assert_eq!(dense.terms, 6 * 28);
    assert_eq!(dense.monomials, 6 * 28);
    assert_eq!(dense.density(), 1.0);
    assert_eq!(dense.workers, 3);
    assert_eq!(dense.field_bits, 32);
    let sparse = decide(&katsura::<9, Goldilocks>(), 1).features;
    assert!(sparse.density() < 0.2, "{}", sparse.density());
    assert_eq!(sparse.field_bits, 64);
}

/// The team never exceeds the caller's cap; the cascade is parallel exactly when the signature
/// route has more than one worker, and absent on the shipping route.
#[test]
fn test_team_never_exceeds_max_workers() {
    fn check<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in 1..=16 {
            let report = decide(system, count);
            assert!(report.workers >= 1 && report.workers <= count);
            let cascade = match report.route {
                SignatureRoute::Signature if report.workers > 1 => Some(Cascade::Parallel),
                SignatureRoute::Signature => Some(Cascade::Serial),
                SignatureRoute::Shipping(_) => None,
            };
            assert_eq!(report.cascade, cascade, "{count} workers");
        }
    }
    check(&katsura::<4, Zp32003>());
    check(&katsura::<7, Goldilocks>());
    check(&katsura::<11, Zp32003>());
    check(&cyclic::<7, Goldilocks>());
    check(&dense_quadratic::<10, Zp32003>(10));
}

/// Signature inputs in fewer than `SIGNATURE_SMALL_TEAM_VARIABLES` variables and
/// `SIGNATURE_SMALL_TEAM_TERMS` terms run on at most `SIGNATURE_SMALL_TEAM` workers; larger ones
/// and the shipping route keep the caller's cap.
#[test]
fn test_small_signature_inputs_cap_the_team() {
    assert_eq!(
        (
            SIGNATURE_SMALL_TEAM_VARIABLES,
            SIGNATURE_SMALL_TEAM_TERMS,
            SIGNATURE_SMALL_TEAM
        ),
        (10, 1_000, 8)
    );
    for count in [1, 2, 4, 8, 16] {
        let small = count.min(SIGNATURE_SMALL_TEAM);
        assert_eq!(decide(&katsura::<9, Goldilocks>(), count).workers, small);
        assert_eq!(decide(&noon::<7, Zp32003>(), count).workers, small);
        assert_eq!(decide(&katsura::<11, Zp32003>(), count).workers, count);
        assert_eq!(decide(&eco::<12, Goldilocks>(), count).workers, count);
        assert_eq!(decide(&cyclic::<7, Goldilocks>(), count).workers, count);
    }
}

/// #1784: the cap is for short calls, not narrow inputs. gamba's MinRank d = 3, q = 8 (seven
/// variables, 28 dense sextics) ran 443 s at one worker, and its team of eight held it at 63 s where
/// the forced signature route took 19 s at 32. An input of that shape keeps the caller's count;
/// Katsura-9 and Noon-7, the rows the cap was set on, stay capped.
#[test]
fn test_a_long_small_variable_input_keeps_the_callers_team() {
    let minrank = dense::<7, Zp32003>(28, 6, 1784);
    for count in [1, 2, 4, 8, 16, 32, 64] {
        let decided = decide(&minrank, count);
        assert_eq!(decided.route, SignatureRoute::Signature);
        assert_eq!(decided.features.variables, 7);
        assert_eq!(decided.features.terms, 48_048);
        assert_eq!(decided.workers, count, "{count} workers");
        let small = count.min(SIGNATURE_SMALL_TEAM);
        assert_eq!(decide(&katsura::<9, Goldilocks>(), count).workers, small);
        assert_eq!(decide(&noon::<7, Zp32003>(), count).workers, small);
    }
}

/// `N` generators `x_i^degree + x_{i+1} + i + 1`: one pure power and two lower terms each, the
/// sparse high-degree shape of a round-structured system.
fn sparse_powers<const N: usize, F: FiniteField>(degree: u32) -> Vec<MultivariatePolynomial<N, F>> {
    (0..N)
        .map(|i| {
            let (mut power, mut next) = ([0; N], [0; N]);
            power[i] = degree;
            next[(i + 1) % N] = 1;
            MultivariatePolynomial::new(&[
                (crate::Monomial::new(&power), F::one()),
                (crate::Monomial::new(&next), F::one()),
                (crate::Monomial::new(&[0; N]), F::new(i as u64 + 1)),
            ])
        })
        .collect()
}

/// The dispatch decision at `count` workers with #1805's row-sized rules cleared: the rules
/// that read the variable count.
fn decide_off<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.narrow_by_terms = false;
    options.signature.sparse_high_degree = false;
    // #1878's rule takes a sparse input of degree five or more too once #1769's is cleared.
    options.signature.sparse_cubic = false;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// The dispatch decision at `count` workers with #1769's switch set.
fn decide_sparse<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.sparse_high_degree = true;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// #1769: with the switch set a sparse input of degree at least `SIGNATURE_SPARSE_MIN_DEGREE`
/// goes to the shipping F4 at every count, on the caller's workers; without it the route is the
/// signature engine's, as before.
#[test]
fn test_a_sparse_high_degree_input_is_not_started_on_the_signature_engine() {
    assert_eq!(
        (SIGNATURE_SPARSE_MIN_DEGREE, SIGNATURE_SPARSE_DENSITY),
        (5, 100)
    );
    let shipped = SignatureRoute::Shipping(ShippingReason::SparseHighDegree);
    for count in [1, 8, 32] {
        for degree in [5, 7] {
            let system = sparse_powers::<9, Goldilocks>(degree);
            assert_eq!(decide_off(&system, count).route, SignatureRoute::Signature);
            let decided = decide_sparse(&system, count);
            assert!(decided.features.sparse_high_degree());
            assert_eq!(decided.route, shipped, "degree {degree}, {count} workers");
            assert_eq!((decided.cascade, decided.workers), (None, count));
        }
    }
}

/// #1769: the switch moves no input outside the shape. Sparse cubics and quartics, dense sextics
/// (MinRank's shape), Katsura, Noon and dense quadratics keep the route they have without it.
#[test]
fn test_the_sparse_high_degree_rule_leaves_other_shapes_alone() {
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (off, on) = (decide(system, count), decide_sparse(system, count));
            assert!(!on.features.sparse_high_degree());
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    unmoved(&sparse_powers::<9, Goldilocks>(3));
    unmoved(&sparse_powers::<9, Goldilocks>(4));
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
    unmoved(&katsura::<9, Goldilocks>());
    unmoved(&noon::<9, Zp32003>());
    unmoved(&dense_quadratic::<11, Zp32003>(11));
    unmoved(&cyclic::<7, Goldilocks>());
}

/// #1769: on the sparse high-degree route the entry point returns the shipping F4's basis, with
/// the switch on and off.
#[test]
fn test_entry_point_equals_shipping_f4_on_the_sparse_high_degree_route() {
    let system = sparse_powers::<6, Zp32003>(5);
    let mut options = workers(2);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    assert_eq!(
        f4_signature(&system, GREVLEX, &options).as_ref(),
        Ok(&expected)
    );
    options.signature.sparse_high_degree = true;
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseHighDegree)
    );
    assert_eq!(basis, Ok(expected));
}

/// The dispatch decision at `count` workers with #1878's rule cleared.
fn decide_without_cubic<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.sparse_cubic = false;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// #1878, #1895: a sparse cubic input goes to the shipping F4 on the caller's workers, by default
/// from two workers and with the linear-generator switch cleared at one too; with the rule
/// cleared the route is the signature engine's. In 12 variables `sparse_powers` holds 36 of
/// 5,460 dense terms (0.66%); in 9 it holds 1.4% and stays.
#[test]
fn test_a_sparse_cubic_input_is_not_started_on_the_signature_engine() {
    assert_eq!(
        (
            SIGNATURE_SPARSE_CUBIC_MIN_DEGREE,
            SIGNATURE_SPARSE_CUBIC_WORKERS
        ),
        (3, 1)
    );
    assert!(F4Options::default().signature.sparse_cubic);
    let system = sparse_powers::<12, Zp2147483647>(3);
    for count in [1, 2, 8, 32] {
        let off = decide_without_cubic(&system, count);
        assert_eq!(off.route, SignatureRoute::Signature, "{count} workers");
        let decided = decide_cubic_unnarrowed(&system, count);
        assert!(decided.features.sparse_cubic() && !decided.features.sparse_high_degree());
        assert_eq!(
            decided.route,
            SignatureRoute::Shipping(ShippingReason::SparseCubic),
            "{count} workers"
        );
        assert_eq!((decided.cascade, decided.workers), (None, count));
        if count > 1 {
            let default = decide(&system, count);
            assert_eq!((default.route, default.workers), (decided.route, count));
        }
    }
}

/// #1878: the rule moves no input outside the shape, and leaves #1805's sparse high-degree
/// rows to their own reason. Denser cubics (`sparse_powers` in 9 variables at 1.4%, Noon),
/// quadratics (Katsura, dense MQ), Cyclic's degree spread and dense sextics keep their route.
#[test]
fn test_the_sparse_cubic_rule_leaves_other_shapes_alone() {
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (off, on) = (decide_without_cubic(system, count), decide(system, count));
            assert!(!on.features.sparse_cubic());
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    unmoved(&sparse_powers::<9, Zp2147483647>(3));
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
    unmoved(&katsura::<9, Goldilocks>());
    unmoved(&noon::<9, Zp32003>());
    // M40's guard sizes: Noon-10 is the cubic guard row at 3.8%, Eco-12 has quadratics.
    unmoved(&noon::<10, Zp2147483647>());
    unmoved(&eco::<12, Zp2147483647>());
    unmoved(&dense_quadratic::<11, Zp32003>(11));
    unmoved(&cyclic::<7, Goldilocks>());
    let high = sparse_powers::<9, Goldilocks>(7);
    for count in [1, 8] {
        assert_eq!(
            decide(&high, count).route,
            SignatureRoute::Shipping(ShippingReason::SparseHighDegree)
        );
    }
}

/// #1878, #1895: on the sparse cubic route, at one worker with the linear-generator switch
/// cleared and at two by default, the entry point returns the shipping F4's basis.
#[test]
fn test_entry_point_equals_shipping_f4_on_the_sparse_cubic_route() {
    let system = sparse_powers::<12, Zp32003>(3);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    let mut serial = workers(1);
    serial.signature.sparse_cubic_linear = false;
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &serial);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseCubic)
    );
    assert_eq!(basis, Ok(expected.clone()));
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &workers(2));
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseCubic)
    );
    assert_eq!(basis, Ok(expected));
}

/// `sparse_powers(3)` with one linear generator, `x_0 + x_1 + 1`, added: the coupled AIR chain's
/// shape, cubics beside linear generators. In 12 variables it holds 39 of 5,473 dense terms.
fn sparse_powers_and_a_line<const N: usize, F: FiniteField>() -> Vec<MultivariatePolynomial<N, F>> {
    let (mut first, mut second) = ([0; N], [0; N]);
    (first[0], second[1]) = (1, 1);
    let mut system = sparse_powers::<N, F>(3);
    system.push(MultivariatePolynomial::new(&[
        (crate::Monomial::new(&first), F::one()),
        (crate::Monomial::new(&second), F::one()),
        (crate::Monomial::new(&[0; N]), F::one()),
    ]));
    system
}

/// The dispatch decision at `count` workers with the linear-generator switch set.
fn decide_cubic_linear<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.sparse_cubic_linear = true;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// The dispatch decision at `count` workers with the linear-generator switch cleared.
fn decide_cubic_unnarrowed<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.sparse_cubic_linear = false;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// The linear-generator switch is on by default (#1878), and the default decision is the one
/// with the switch set, at every count.
#[test]
fn test_the_linear_generator_switch_is_on_by_default() {
    assert!(F4Options::default().signature.sparse_cubic_linear);
    assert!(F4Options::conventional().signature.sparse_cubic_linear);
    let cubic = sparse_powers::<12, Zp2147483647>(3);
    let chain = sparse_powers_and_a_line::<12, Zp2147483647>();
    for count in [1, 2, 8, 32] {
        for (shipped, on) in [
            (decide(&cubic, count), decide_cubic_linear(&cubic, count)),
            (decide(&chain, count), decide_cubic_linear(&chain, count)),
        ] {
            assert_eq!(
                (shipped.route, shipped.cascade, shipped.workers),
                (on.route, on.cascade, on.workers),
                "{count} workers"
            );
        }
    }
    assert_eq!(decide(&cubic, 1).route, SignatureRoute::Signature);
}

/// With the switch set, a sparse cubic input without a linear generator (Poseidon2 at
/// KoalaBear's shape) keeps the signature engine at one worker and goes to the shipping F4 from
/// two; one with a linear generator (the AIR chain's shape) goes to the shipping F4 at every
/// count. With the switch cleared both go at every count.
#[test]
fn test_the_linear_generator_switch_keeps_the_signature_engine_at_one_worker() {
    assert_eq!(SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS, 2);
    let cubic = sparse_powers::<12, Zp2147483647>(3);
    let chain = sparse_powers_and_a_line::<12, Zp2147483647>();
    assert_eq!(decide(&cubic, 1).features.linear_generators, 0);
    assert_eq!(decide(&chain, 1).features.linear_generators, 1);
    let shipped = SignatureRoute::Shipping(ShippingReason::SparseCubic);
    for count in [1, 2, 8, 32] {
        assert_eq!(
            decide_cubic_unnarrowed(&cubic, count).route,
            shipped,
            "{count} workers"
        );
        assert_eq!(
            decide_cubic_unnarrowed(&chain, count).route,
            shipped,
            "{count} workers"
        );
        let on = decide_cubic_linear(&chain, count);
        assert!(on.features.sparse_cubic_linear());
        assert_eq!((on.route, on.workers), (shipped.clone(), count));
    }
    let serial = decide_cubic_linear(&cubic, 1);
    assert!(serial.features.sparse_cubic() && !serial.features.sparse_cubic_linear());
    assert_eq!(
        (serial.route, serial.cascade, serial.workers),
        (SignatureRoute::Signature, Some(Cascade::Serial), 1)
    );
    for count in [2, 8, 32] {
        let on = decide_cubic_linear(&cubic, count);
        assert!(on.features.sparse_cubic_linear());
        assert_eq!((on.route, on.workers), (shipped.clone(), count));
    }
}

/// The linear-generator switch changes no route outside the sparse cubic shape at one worker:
/// denser cubics with and without a linear generator, quadratics that have one (Katsura, Eco),
/// Cyclic's degree spread, dense sextics, and a sparse septic, which keeps #1805's reason.
#[test]
fn test_the_linear_generator_switch_leaves_other_shapes_alone() {
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (off, on) = (
                decide_cubic_unnarrowed(system, count),
                decide_cubic_linear(system, count),
            );
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    // In 9 variables the sparse cubic shapes hold 1.3-1.4% of a dense input's terms.
    unmoved(&sparse_powers::<9, Zp2147483647>(3));
    unmoved(&sparse_powers_and_a_line::<9, Zp2147483647>());
    let katsura = katsura::<9, Goldilocks>();
    assert_eq!(decide(&katsura, 1).features.linear_generators, 1);
    unmoved(&katsura);
    unmoved(&eco::<12, Zp2147483647>());
    unmoved(&noon::<10, Zp2147483647>());
    unmoved(&dense_quadratic::<11, Zp32003>(11));
    unmoved(&cyclic::<7, Goldilocks>());
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
    let high = sparse_powers::<9, Goldilocks>(7);
    unmoved(&high);
    assert_eq!(
        decide_cubic_linear(&high, 1).route,
        SignatureRoute::Shipping(ShippingReason::SparseHighDegree)
    );
}

/// With the linear-generator switch set, the entry point at one worker returns the shipping F4's
/// basis on both routes: the shipping F4 for an input with a linear generator, and the signature
/// engine for one without.
#[test]
fn test_entry_point_equals_shipping_f4_on_both_routes_of_the_linear_generator_switch() {
    let mut options = workers(1);
    options.signature.sparse_cubic_linear = true;
    let chain = sparse_powers_and_a_line::<12, Zp32003>();
    let expected = f4_with_options(&chain, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    let (basis, report) = f4_signature_reported(&chain, GREVLEX, &options);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseCubic)
    );
    assert_eq!(basis, Ok(expected));
    let cubic = sparse_powers::<12, Zp32003>(3);
    let expected = f4_with_options(&cubic, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    let (basis, report) = f4_signature_reported(&cubic, GREVLEX, &options);
    assert_eq!(report.route, SignatureRoute::Signature);
    assert_eq!(basis, Ok(expected));
}

/// #1805: narrow is not small. gamba's MinRank d = 3, q = 6 (five variables, 15 dense sextics,
/// 6,930 terms) took the shipping F4 as `Small` and ran 4.9-6.2 times slower there than on the
/// signature engine. Under `narrow_by_terms` it takes the signature route on the caller's count;
/// Katsura-5 and Noon-5, rows `Small` was set for, stay on the shipping F4.
#[test]
fn test_a_narrow_dense_input_is_not_small_under_the_term_rule() {
    let minrank = dense::<5, Zp32003>(15, 6, 1805);
    let small = SignatureRoute::Shipping(ShippingReason::Small);
    let decide_by_terms = |system: &[MultivariatePolynomial<5, Zp32003>], count| {
        let mut options = workers(count);
        options.signature.narrow_by_terms = true;
        signature_route(system, GREVLEX, &options).expect("graded")
    };
    for count in [1, 8, 32] {
        let off = decide_off(&minrank, count);
        assert_eq!((off.features.variables, off.features.terms), (5, 6_930));
        assert_eq!(off.route, small);
        let on = decide_by_terms(&minrank, count);
        assert_eq!((on.route, on.workers), (SignatureRoute::Signature, count));
        assert_eq!(
            decide_by_terms(&katsura::<5, Zp32003>(), count).route,
            small
        );
        assert_eq!(decide_by_terms(&noon::<5, Zp32003>(), count).route, small);
    }
}

/// On the crossover route the entry point returns the shipping F4's basis, which certifies.
#[test]
fn test_entry_point_equals_shipping_f4_on_the_crossover_route() {
    fn squares<F: FiniteField>() -> Vec<MultivariatePolynomial<10, F>> {
        (0..10)
            .map(|i| {
                // x_i^2, except x0*x2 in place of x0^2, so e_0 is a zero of every top form.
                let mut e = [0; 10];
                e[i] = 2;
                if i == 0 {
                    e = [1, 0, 1, 0, 0, 0, 0, 0, 0, 0];
                }
                let mut f = [0; 10];
                f[(i + 1) % 10] = 1;
                MultivariatePolynomial::new(&[
                    (crate::Monomial::new(&e), F::one()),
                    (crate::Monomial::new(&f), F::new(i as u64 + 1)),
                ])
            })
            .collect()
    }
    let system = squares::<Zp32003>();
    assert_eq!(
        decide(&system, 4).route,
        SignatureRoute::Shipping(ShippingReason::WorkerCrossover)
    );
    agrees(&system);
    agrees(&squares::<Goldilocks>());
}

/// #1186, Noon-10 in small: the caller's matrix limits are sized for conventional F4's matrices,
/// and the signature engine reads them in proportion to its own defaults. Noon-6's signature
/// matrices peak at 999 rows and 1,511 columns, conventional F4's at 3,817 and 4,432; at a limit of
/// 1,000 both engines stopped when the signature engine was held to it unscaled, as Noon-10 does at
/// the default 200,000.
#[test]
fn test_noon_completes_on_the_signature_route_under_a_conventional_matrix_limit() {
    let system = noon::<6, Zp2147483647>();
    let tight = F4Options {
        limits: F4Limits {
            max_matrix_rows: 1_000,
            max_matrix_columns: 1_000,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    assert!(matches!(
        f4_with_options(&system, GREVLEX, &tight),
        Err(F4Error::TooManyRows { .. } | F4Error::TooManyColumns { .. })
    ));
    let (result, report) = f4_signature_reported(&system, GREVLEX, &tight);
    assert_eq!(report.route, SignatureRoute::Signature);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .unwrap()
        .0;
    assert_eq!(result.unwrap(), expected);
}

/// #1354: `max_basis_elements` counts each engine's own working basis. A cap the signature basis
/// passes and conventional F4's does not falls back and completes with conventional F4's basis.
#[test]
fn test_a_basis_cap_the_signature_basis_passes_falls_back_to_a_completion() {
    let system = eco::<7, Zp2147483647>();
    let capped = F4Options {
        limits: F4Limits {
            max_basis_elements: Some(64),
            ..F4Limits::default()
        },
        ..workers(1)
    };
    let expected = f4_with_options(&system, GREVLEX, &capped)
        .expect("conventional F4 completes inside the cap")
        .0;
    let (result, report) = f4_signature_reported(&system, GREVLEX, &capped);
    assert!(
        matches!(
            report.route,
            SignatureRoute::Shipping(ShippingReason::Fallback(
                F4Error::TooManyBasisElements { .. }
            ))
        ),
        "{:?}",
        report.route
    );
    assert_eq!(result.expect("the fallback completes"), expected);
}

/// The signature engine's matrix limits scale with the caller's: the default maps to the
/// signature engine's own default, a tightened limit tightens it, and nothing overflows.
#[test]
fn test_signature_matrix_limits_scale_with_the_callers() {
    let defaults = SigF4Options::default();
    let at_default = signature_options::<Zp32003>(&F4Options::conventional(), 1);
    assert_eq!(at_default.max_matrix_rows, defaults.max_matrix_rows);
    assert_eq!(at_default.max_matrix_columns, defaults.max_matrix_columns);
    let tight = F4Options {
        limits: F4Limits {
            max_matrix_rows: 1,
            max_matrix_columns: 20_000,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let scaled = signature_options::<Zp32003>(&tight, 1);
    assert_eq!(scaled.max_matrix_rows, 10);
    assert_eq!(scaled.max_matrix_columns, 200_000);
    let wide = F4Options {
        limits: F4Limits {
            max_matrix_rows: usize::MAX,
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    assert_eq!(
        signature_options::<Zp32003>(&wide, 1).max_matrix_rows,
        usize::MAX
    );
}

/// #1183, #1273: `crate::grobner::sigf4::SignatureTuning::prime31_lane` alone decides the lane of the signature
/// engine Adaptive dispatches to: on by default, and conventional F4's `prime31_lane` does not
/// set it.
#[test]
fn test_signature_prime31_lane_reaches_the_dispatched_signature_engine() {
    assert!(signature_options::<Zp32003>(&F4Options::conventional(), 1).prime31_lane);
    let off = F4Options {
        signature: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: false,
            ..(F4Options::conventional()).signature
        },
        lanes: F4Lanes {
            prime31_lane: true,
            ..F4Lanes::default()
        },
        ..F4Options::conventional()
    };
    assert!(!signature_options::<Zp32003>(&off, 1).prime31_lane);
}

/// #1607: `crate::grobner::sigf4::SignatureTuning::band` alone decides the band of the signature engine Adaptive
/// dispatches to, and it is on by default (#1610).
#[test]
fn test_signature_band_reaches_the_dispatched_signature_engine() {
    assert!(F4Options::conventional().signature.band);
    assert!(signature_options::<Zp32003>(&F4Options::conventional(), 1).band);
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                band: on,
                ..(F4Options::conventional()).signature
            },
            lanes: F4Lanes {
                ..F4Lanes::default()
            },
            ..F4Options::conventional()
        };
        assert_eq!(signature_options::<Zp32003>(&options, 1).band, on);
    }
}

/// #1641: `crate::grobner::sigf4::SignatureTuning::band_cascade` alone decides the cascade band of the signature
/// engine Adaptive dispatches to, and it is off at every preset.
#[test]
fn test_signature_band_cascade_reaches_the_dispatched_signature_engine() {
    assert!(F4Options::default().signature.band_cascade);
    assert!(!F4Options::baseline().signature.band_cascade);
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                band_cascade: on,
                ..(F4Options::default()).signature
            },
            lanes: F4Lanes {
                ..F4Lanes::default()
            },
            ..F4Options::default()
        };
        assert_eq!(signature_options::<Zp32003>(&options, 8).band_cascade, on);
    }
}

/// #1655: `crate::grobner::sigf4::SignatureTuning::interreduction_team` alone decides whether the signature engine
/// Adaptive dispatches to sweeps its final interreduction on the team; it is on by default and
/// off at the baseline.
#[test]
fn test_signature_interreduction_team_reaches_the_dispatched_signature_engine() {
    assert!(F4Options::default().signature.interreduction_team);
    assert!(!F4Options::baseline().signature.interreduction_team);
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                interreduction_team: on,
                ..(F4Options::conventional()).signature
            },
            lanes: F4Lanes {
                ..F4Lanes::default()
            },
            ..F4Options::conventional()
        };
        assert_eq!(
            signature_options::<Zp32003>(&options, 8).interreduction_team,
            on
        );
    }
}

/// #1408: `crate::grobner::sigf4::SignatureTuning::prime64_lane` alone decides the 64-bit lane of the signature
/// engine Adaptive dispatches to.
#[test]
fn test_signature_prime64_lane_reaches_the_dispatched_signature_engine() {
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                prime64_lane: on,
                ..(F4Options::conventional()).signature
            },
            lanes: F4Lanes {
                ..F4Lanes::default()
            },
            ..F4Options::conventional()
        };
        assert_eq!(signature_options::<Zp32003>(&options, 1).prime64_lane, on);
    }
}

/// #1817: `crate::grobner::sigf4::SignatureTuning::wide_lane` and its threshold alone decide the
/// 9-limb lane of the signature engine Adaptive dispatches to; conventional F4's
/// `F4Lanes::wide_lane` does not set it, and it is off at every preset. An Adaptive solve over
/// BN254's scalar field with it on takes the signature route and returns the basis it returns
/// with it off.
#[test]
fn test_signature_wide_lane_reaches_the_dispatched_signature_engine() {
    use crate::fields::Bn254Fr;
    for preset in [
        F4Options::default(),
        F4Options::conventional(),
        F4Options::recommended(),
        F4Options::baseline(),
    ] {
        assert!(!preset.signature.wide_lane && !preset.lanes.wide_lane);
        assert!(!signature_options::<Bn254Fr>(&preset, 1).wide_lane);
    }
    let options = |on: bool, min_reuse: u32| F4Options {
        signature: crate::grobner::sigf4::SignatureTuning {
            wide_lane: on,
            wide_lane_min_reuse: min_reuse,
            ..(workers(1)).signature
        },
        ..workers(1)
    };
    for on in [false, true] {
        let reached = signature_options::<Bn254Fr>(&options(on, 7), 1);
        assert_eq!((reached.wide_lane, reached.wide_lane_min_reuse), (on, 7));
    }
    let forward_only = F4Options {
        lanes: F4Lanes {
            wide_lane: true,
            ..F4Lanes::default()
        },
        ..F4Options::default()
    };
    assert!(!signature_options::<Bn254Fr>(&forward_only, 1).wide_lane);

    let system = katsura::<7, Bn254Fr>();
    let (off, _) = f4_signature_reported(&system, GREVLEX, &options(false, 0));
    let (on, report) = f4_signature_reported(&system, GREVLEX, &options(true, 0));
    assert_eq!(report.route, SignatureRoute::Signature);
    assert_eq!(on.unwrap(), off.unwrap());
}

/// #1240: `crate::grobner::sigf4::SignatureTuning::id_terms` alone decides the term layout of the signature engine
/// Adaptive dispatches to, and the basis is the same either way.
#[test]
fn test_signature_id_terms_reach_the_dispatched_signature_engine() {
    let system = katsura::<7, Zp32003>();
    let mut bases = Vec::new();
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                id_terms: on,
                ..(workers(1)).signature
            },
            reduction: F4Reduction {
                ..workers(1).reduction
            },
            ..workers(1)
        };
        assert_eq!(signature_options::<Zp32003>(&options, 1).id_terms, on);
        let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
        assert_eq!(report.route, SignatureRoute::Signature);
        bases.push(basis.unwrap());
    }
    assert_eq!(bases[0], bases[1]);
}

/// #1649: `crate::grobner::sigf4::SignatureTuning::keep_cascade` alone decides whether the signature engine
/// Adaptive dispatches to keeps a cascade's rows at a promotion, and it is on at every preset.
#[test]
fn test_signature_keep_cascade_reaches_the_dispatched_signature_engine() {
    assert!(F4Options::default().signature.keep_cascade);
    assert!(F4Options::baseline().signature.keep_cascade);
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                keep_cascade: on,
                ..(F4Options::default()).signature
            },
            reduction: F4Reduction {
                ..F4Reduction::default()
            },
            ..F4Options::default()
        };
        assert_eq!(signature_options::<Zp32003>(&options, 8).keep_cascade, on);
    }
}

/// #2156: `crate::grobner::sigf4::SignatureTuning::ranked_cascade` reaches the signature engine
/// Adaptive dispatches to, and it is off at every preset until the M44 baseline is frozen.
#[test]
fn test_signature_ranked_cascade_reaches_the_dispatched_signature_engine() {
    assert!(!F4Options::default().signature.ranked_cascade);
    assert!(!F4Options::baseline().signature.ranked_cascade);
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                ranked_cascade: on,
                ..(F4Options::default()).signature
            },
            ..F4Options::default()
        };
        assert_eq!(signature_options::<Zp32003>(&options, 8).ranked_cascade, on);
    }
}

/// #1415: `crate::grobner::sigf4::SignatureTuning::shared_coefficients` alone decides whether the signature engine
/// Adaptive dispatches to shares its reducer rows' coefficients, and the basis is the same.
#[test]
fn test_signature_shared_coefficients_reach_the_dispatched_signature_engine() {
    let system = katsura::<7, Zp32003>();
    let mut bases = Vec::new();
    for on in [false, true] {
        let options = F4Options {
            signature: crate::grobner::sigf4::SignatureTuning {
                shared_coefficients: on,
                ..(workers(1)).signature
            },
            reduction: F4Reduction {
                ..workers(1).reduction
            },
            ..workers(1)
        };
        assert_eq!(
            signature_options::<Zp32003>(&options, 1).shared_coefficients,
            on
        );
        let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
        assert_eq!(report.route, SignatureRoute::Signature);
        bases.push(basis.unwrap());
    }
    assert_eq!(bases[0], bases[1]);
}

/// #1273: a default Adaptive solve over BabyBear takes the signature route, where the lane is on,
/// and returns the basis it returns with the lane off.
#[test]
fn test_default_adaptive_solve_over_babybear_keeps_the_basis_with_the_lane() {
    use crate::fields::BabyBear;
    let system = katsura::<7, BabyBear>();
    let off = F4Options {
        signature: crate::grobner::sigf4::SignatureTuning {
            prime31_lane: false,
            ..(workers(1)).signature
        },
        lanes: F4Lanes { ..workers(1).lanes },
        ..workers(1)
    };
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &workers(1));
    let (field, _) = f4_signature_reported(&system, GREVLEX, &off);
    assert_eq!(report.route, SignatureRoute::Signature);
    assert_eq!(basis.unwrap(), field.unwrap());
}

/// #1639: an Adaptive solve reports the targets its signature engine swept in bands. The switch
/// off sweeps none, and above one worker the parallel cascade leaves the band nothing.
#[test]
fn test_adaptive_solve_reports_the_rows_its_band_swept() {
    use crate::grobner::{f4::f4_reported, GradedEngine};
    let system = katsura::<7, Zp2147483647>();
    let adaptive = |count: usize, band: bool| F4Options {
        signature: crate::grobner::sigf4::SignatureTuning {
            band,
            ..(workers(count)).signature
        },
        reduction: F4Reduction {
            graded_engine: GradedEngine::Adaptive,
            ..workers(count).reduction
        },
        lanes: F4Lanes {
            ..workers(count).lanes
        },
        ..workers(count)
    };
    let rows = |options: &F4Options| {
        let (basis, statistics) = f4_reported(&system, GREVLEX, options);
        let route = statistics.graded_route.expect("a graded order is routed");
        assert_eq!(route.route, SignatureRoute::Signature);
        (basis.unwrap(), statistics.signature_band_rows)
    };
    let (on, swept) = rows(&adaptive(1, true));
    assert!(swept > 0);
    assert_eq!(rows(&adaptive(1, false)), (on.clone(), 0));
    assert_eq!(rows(&adaptive(4, true)), (on, 0));
}

/// #1123: `F4Lanes::small_prime_lane` and its batch threshold reach the signature engine
/// Adaptive dispatches to.
#[test]
fn test_small_prime_lane_and_threshold_reach_the_dispatched_signature_engine() {
    let at_default = signature_options::<Zp32003>(&F4Options::conventional(), 1);
    assert!(at_default.small_prime_lane);
    assert_eq!(at_default.small_prime_lane_min_reuse, 4);
    assert_eq!(at_default.lane_min_entries, 0);
    let lanes = |small_prime_lane| F4Options {
        lanes: F4Lanes {
            small_prime_lane,
            min_entries: 5_000,
            ..F4Lanes::default()
        },
        ..F4Options::conventional()
    };
    let options = signature_options::<Zp32003>(&lanes(true), 1);
    assert!(options.small_prime_lane);
    assert_eq!(options.lane_min_entries, 5_000);
    assert!(!signature_options::<Zp32003>(&lanes(false), 1).small_prime_lane);
}

/// A Kipnis-Shamir system in `N = k + r (n - r)` variables: M(x) [I; Y] = 0 for an `m x n`
/// pencil M(x) = M0 + x_1 M1 + ... + x_k Mk with pseudorandom entries and Y unknown,
/// `r x (n - r)`. Planted at x = 0 and a pseudorandom Y*: M0's first n - r columns are
/// -C Y* for C its last r columns. Equation (i, l) holds x and column l of Y.
fn kipnis_shamir<const N: usize, F: FiniteField>(
    m: usize,
    n: usize,
    k: usize,
    r: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    assert_eq!(N, k + r * (n - r));
    let mut state = seed;
    let mut entry = || {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        F::new(1 + (state >> 33) % 30000)
    };
    let pencil: Vec<Vec<Vec<F>>> = (0..k)
        .map(|_| (0..m).map(|_| (0..n).map(|_| entry()).collect()).collect())
        .collect();
    let c: Vec<Vec<F>> = (0..m).map(|_| (0..r).map(|_| entry()).collect()).collect();
    let planted: Vec<Vec<F>> = (0..r)
        .map(|_| (0..n - r).map(|_| entry()).collect())
        .collect();
    let monomial = |vars: &[usize]| {
        let mut e = [0; N];
        vars.iter().for_each(|&v| e[v] += 1);
        crate::Monomial::new(&e)
    };
    let mut system = Vec::new();
    for i in 0..m {
        for l in 0..n - r {
            // M(x)[i][l] + sum_t M(x)[i][n - r + t] Y[t][l].
            let constant = (0..r).fold(F::zero(), |sum, t| sum - c[i][t] * planted[t][l]);
            let mut terms = vec![(monomial(&[]), constant)];
            terms.extend((0..k).map(|s| (monomial(&[s]), pencil[s][i][l])));
            for t in 0..r {
                let y = k + t * (n - r) + l;
                terms.push((monomial(&[y]), c[i][t]));
                terms.extend((0..k).map(|s| (monomial(&[s, y]), pencil[s][i][n - r + t])));
            }
            system.push(MultivariatePolynomial::new(&terms));
        }
    }
    system
}

/// The seeded bilinear family as the M41 panel states it (affine, full support, planted, as many
/// equations as variables), with `perturbation` same-block products per generator.
fn seeded_bilinear<const N: usize, F: FiniteField>(
    x: usize,
    perturbation: usize,
) -> Vec<MultivariatePolynomial<N, F>> {
    use crate::grobner::benchmark_systems::{bilinear, BilinearSpec};
    let spec = BilinearSpec {
        x_variables: x,
        equations: N,
        affine: true,
        support_per_mille: 1000,
        perturbation,
        planted: true,
        seed: 1,
    };
    bilinear::<N, F>(&spec).generators
}

/// The dispatch decision at `count` workers with #1850's switch cleared: the dispatcher as it was
/// before the rule became a default.
fn decide_without_bilinear<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.bilinear_conventional = false;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// #1850, #2277: the rule is on at every preset, so an overdetermined Kipnis-Shamir row takes the
/// shipping F4 with no option set; clearing the switch gives the signature route back.
#[test]
fn test_the_bilinear_rule_is_on_by_default() {
    for options in [
        F4Options::default(),
        F4Options::recommended(),
        F4Options::conventional(),
    ] {
        assert!(options.signature.bilinear_conventional);
    }
    assert!(crate::grobner::sigf4::SignatureTuning::default().bilinear_conventional);
    let system = kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1);
    for count in [1, 8, 32] {
        assert_eq!(
            decide(&system, count).route,
            SignatureRoute::Shipping(ShippingReason::Bilinear),
            "{count}"
        );
        assert_eq!(
            decide_without_bilinear(&system, count).route,
            SignatureRoute::Signature,
            "{count}"
        );
    }
}

/// The dispatch decision at `count` workers with #1850's switch set.
fn decide_bilinear<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.bilinear_conventional = true;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// #1850: the feature holds on Kipnis-Shamir rows and the seeded bilinear family, and not on a
/// square, a same-block product, an odd cycle of products, a cubic or the dense controls.
#[test]
fn test_the_bilinear_feature_reads_the_block_split() {
    use crate::fields::BabyBear;
    let features = |system: &[MultivariatePolynomial<14, Zp32003>]| decide(system, 1).features;
    assert!(features(&kipnis_shamir::<14, _>(6, 6, 5, 3, 1)).bilinear);
    assert!(
        decide(&kipnis_shamir::<16, Zp32003>(7, 7, 4, 4, 1), 1)
            .features
            .bilinear
    );
    assert!(features(&seeded_bilinear::<14, _>(7, 0)).bilinear);
    assert!(
        decide(&seeded_bilinear::<16, BabyBear>(4, 0), 1)
            .features
            .bilinear
    );
    assert!(!features(&seeded_bilinear::<14, _>(7, 1)).bilinear);
    // The share: an overdetermined Kipnis-Shamir row holds k + r of its variables per equation,
    // the seeded family every variable, and the square Kipnis-Shamir rung (5, 5, 4, 3) 7 of 10.
    let ks = features(&kipnis_shamir::<14, _>(6, 6, 5, 3, 1));
    assert_eq!(
        (ks.generators, ks.variables, ks.generator_variables),
        (18, 14, 18 * 8)
    );
    assert!(ks.partial_bilinear());
    let seeded = features(&seeded_bilinear::<14, _>(7, 0));
    assert_eq!(seeded.generator_variables, 14 * 14);
    assert!(!seeded.partial_bilinear());
    let square = decide(&kipnis_shamir::<10, Zp32003>(5, 5, 4, 3, 1), 1).features;
    assert_eq!(square.generator_variables, 10 * 7);
    assert!(square.bilinear && !square.partial_bilinear());
    // x0 x1 and x1 x2 split as {x1}, {x0, x2}; an odd cycle of products does not split, and a
    // square or a cubic is not bilinear.
    let read = |terms: &[&[usize]]| {
        let system: Vec<MultivariatePolynomial<3, Zp32003>> = terms
            .iter()
            .map(|vars| {
                let mut e = [0; 3];
                vars.iter().for_each(|&v| e[v] += 1);
                MultivariatePolynomial::new(&[
                    (crate::Monomial::new(&e), Zp32003::new(1)),
                    (crate::Monomial::new(&[0; 3]), Zp32003::new(1)),
                ])
            })
            .collect();
        decide(&system, 1).features.bilinear
    };
    assert!(read(&[&[0, 1], &[1, 2], &[0], &[2]]));
    assert!(!read(&[&[0, 1], &[1, 2], &[2, 0]]));
    assert!(!read(&[&[0, 1], &[1, 1], &[2]]));
    assert!(!read(&[&[0, 1], &[1, 2], &[0, 1, 2]]));
    for f in [
        decide(&katsura::<10, Zp32003>(), 1).features,
        decide(&eco::<10, Zp32003>(), 1).features,
        decide(&noon::<9, Zp32003>(), 1).features,
        decide(&cyclic::<7, Zp32003>(), 1).features,
        decide(&dense_quadratic::<11, Zp32003>(11), 1).features,
        decide(&dense::<7, Zp32003>(28, 6, 1784), 1).features,
    ] {
        assert!(!f.bilinear && !f.partial_bilinear(), "{f:?}");
    }
}

/// #1850: with the switch set, the Kipnis-Shamir shapes of #1791's rows (14 and 16 variables,
/// where the signature engine ran 7-37 times slower than conventional F4) go to the shipping F4
/// on the caller's count at every count; without it they take the signature route, as before.
#[test]
fn test_the_bilinear_rule_sends_a_bilinear_input_to_the_shipping_f4() {
    fn moved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            assert_eq!(
                decide_without_bilinear(system, count).route,
                SignatureRoute::Signature
            );
            let on = decide_bilinear(system, count);
            assert_eq!(
                on.route,
                SignatureRoute::Shipping(ShippingReason::Bilinear),
                "{count}"
            );
            assert_eq!((on.cascade, on.workers), (None, count));
        }
    }
    moved(&kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1));
    moved(&kipnis_shamir::<16, Zp32003>(7, 7, 4, 4, 1));
}

/// #1850: the switch moves no input outside the shape. The seeded bilinear family (the M41 panel's
/// row among them), a square Kipnis-Shamir rung, a perturbed bilinear system, dense MQ, Katsura,
/// Eco, Noon, Cyclic and MinRank's dense sextics keep the route and team they have without it.
#[test]
fn test_the_bilinear_rule_leaves_other_shapes_alone() {
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let off = decide_without_bilinear(system, count);
            let on = decide_bilinear(system, count);
            assert!(!on.features.partial_bilinear());
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    unmoved(&seeded_bilinear::<16, crate::fields::BabyBear>(4, 0));
    unmoved(&seeded_bilinear::<12, crate::fields::BabyBear>(6, 0));
    unmoved(&kipnis_shamir::<10, Zp32003>(5, 5, 4, 3, 1));
    unmoved(&seeded_bilinear::<12, crate::fields::BabyBear>(6, 1));
    unmoved(&dense_quadratic::<11, Zp32003>(11));
    unmoved(&katsura::<10, Zp32003>());
    unmoved(&eco::<11, Zp32003>());
    unmoved(&noon::<9, Zp32003>());
    unmoved(&cyclic::<7, Goldilocks>());
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
}

/// The steady states of the `n`-site phosphorylation network as `tools/m34_public_corpus.py`
/// generates `gen-phosphorylation-<n>`: `N = 3n + 3` variables and as many equations. Every
/// product is a substrate times an enzyme, so the system is bilinear and square.
fn phosphorylation<const N: usize, F: FiniteField>(n: usize) -> Vec<MultivariatePolynomial<N, F>> {
    assert_eq!(N, 3 * n + 3);
    let (s, e, f) = (|i: usize| i, n + 1, n + 2);
    let (c, d) = (|i: usize| n + 3 + i, |i: usize| 2 * n + 3 + i);
    let monomial = |vars: &[usize]| {
        let mut exponents = [0; N];
        vars.iter().for_each(|&v| exponents[v] += 1);
        crate::Monomial::new(&exponents)
    };
    let mut rhs: Vec<Vec<(Vec<usize>, i64)>> = vec![Vec::new(); N];
    let mut react = |rate: i64, reactants: &[usize], products: &[usize]| {
        let signed = reactants
            .iter()
            .map(|&v| (v, -1))
            .chain(products.iter().map(|&v| (v, 1)));
        for (v, sign) in signed {
            rhs[v].push((reactants.to_vec(), sign * rate));
        }
    };
    for i in 0..n {
        let rate = i as i64;
        react(rate + 2, &[s(i), e], &[c(i)]);
        react(1, &[c(i)], &[s(i), e]);
        react(rate + 1, &[c(i)], &[s(i + 1), e]);
        react(rate + 1, &[s(i + 1), f], &[d(i)]);
        react(2, &[d(i)], &[s(i + 1), f]);
        react(rate + 3, &[d(i)], &[s(i), f]);
    }
    let coefficient = |value: i64| {
        let magnitude = F::new(value.unsigned_abs());
        if value < 0 {
            F::zero() - magnitude
        } else {
            magnitude
        }
    };
    let mut system: Vec<MultivariatePolynomial<N, F>> = (0..n)
        .map(c)
        .chain((0..n).map(d))
        .chain((0..n).map(s))
        .map(|v| {
            let terms: Vec<_> = rhs[v]
                .iter()
                .map(|(vars, rate)| (monomial(vars), coefficient(*rate)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    let laws: [(Vec<usize>, i64); 3] = [
        ((0..n).map(c).chain([e]).collect(), 7),
        ((0..n).map(d).chain([f]).collect(), 11),
        (
            (0..=n)
                .map(s)
                .chain((0..n).map(c))
                .chain((0..n).map(d))
                .collect(),
            10 * n as i64 + 3,
        ),
    ];
    for (group, total) in laws {
        let mut terms: Vec<_> = group.iter().map(|&v| (monomial(&[v]), F::one())).collect();
        terms.push((monomial(&[]), coefficient(-total)));
        system.push(MultivariatePolynomial::new(&terms));
    }
    system
}

/// #1850: with the switch set, a square input of the rule's share stays on the signature route at
/// every count: `gen-phosphorylation-7@p31`'s shape (24 generators in 24 variables, share 0.22),
/// which #2067 read 1.41 slower on conventional F4 at one worker, and its 4-site rung.
#[test]
fn test_the_bilinear_rule_leaves_a_square_input_to_the_signature_engine() {
    fn square<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 16, 32] {
            let off = decide_without_bilinear(system, count);
            let on = decide_bilinear(system, count);
            let f = on.features;
            assert!(f.bilinear && f.generators == f.variables, "{f:?}");
            assert!(
                3 * f.generator_variables < 2 * f.generators * f.variables,
                "{f:?}"
            );
            assert!(!f.partial_bilinear(), "{f:?}");
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    let seven = phosphorylation::<24, crate::fields::Mersenne31>(7);
    assert_eq!(decide(&seven, 1).features.generator_variables, 126);
    square(&seven);
    square(&phosphorylation::<15, Zp32003>(4));
}

/// #1850: one equation fewer or more decides it. The 7-site system with a conservation law
/// dropped stays where it was, and with a duplicate of one equation added, scaled, it moves.
#[test]
fn test_the_bilinear_rule_needs_more_generators_than_variables() {
    let mut system = phosphorylation::<24, crate::fields::Mersenne31>(7);
    let extra = system[0].scale(&crate::fields::Mersenne31::new(2));
    system.pop();
    let under = decide_bilinear(&system, 1);
    assert!(under.features.generators < under.features.variables);
    assert_eq!(under.route, decide_without_bilinear(&system, 1).route);
    system.push(extra);
    system.push(
        phosphorylation::<24, crate::fields::Mersenne31>(7)
            .pop()
            .expect("a law"),
    );
    let over = decide_bilinear(&system, 1);
    assert_eq!(over.features.generators, over.features.variables + 1);
    assert_eq!(
        over.route,
        SignatureRoute::Shipping(ShippingReason::Bilinear)
    );
}

/// #1850: on the bilinear route the entry point returns the shipping F4's basis, with the switch
/// on and off.
#[test]
fn test_entry_point_equals_shipping_f4_on_the_bilinear_route() {
    let system = kipnis_shamir::<10, Zp32003>(5, 5, 4, 2, 7);
    let mut options = workers(2);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    options.signature.bilinear_conventional = false;
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(report.route, SignatureRoute::Signature);
    assert_eq!(basis.as_ref(), Ok(&expected));
    assert!(expected.len() > 1, "a planted system's basis is not {{1}}");
    options.signature.bilinear_conventional = true;
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::Bilinear)
    );
    assert_eq!(basis, Ok(expected));
}

/// The seeded bilinear family affine and planted, with `equations` generators and the given
/// support per mille.
fn sparse_seeded<const N: usize, F: FiniteField>(
    x: usize,
    equations: usize,
    support_per_mille: u32,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    use crate::grobner::benchmark_systems::{bilinear, BilinearSpec};
    let spec = BilinearSpec {
        x_variables: x,
        equations,
        affine: true,
        support_per_mille,
        perturbation: 0,
        planted: true,
        seed,
    };
    bilinear::<N, F>(&spec).generators
}

/// The dispatch decision at `count` workers with #1858's switch set, and #1850's when `both`.
fn decide_sparse_bilinear<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
    both: bool,
) -> SignatureDispatch {
    let mut options = workers(count);
    options.signature.sparse_bilinear_conventional = true;
    options.signature.bilinear_conventional = both;
    signature_route(system, GREVLEX, &options).expect("graded")
}

/// #1858: the top share counts the degree-two part alone. The seeded family's affine part holds
/// every variable, so its full share is 1.00 at any support; its top share falls with the
/// support. On a Kipnis-Shamir row every variable an equation holds is in a product, so the two
/// agree.
#[test]
fn test_the_top_share_reads_the_degree_two_part() {
    use crate::fields::BabyBear;
    let sparse = decide(&sparse_seeded::<12, BabyBear>(6, 18, 100, 2), 1).features;
    assert_eq!(sparse.generator_variables, 18 * 12);
    assert!(sparse.top_variables < 18 * 12 * 2 / 3, "{sparse:?}");
    assert!(sparse.bilinear && !sparse.partial_bilinear());
    let band = decide(&sparse_seeded::<14, BabyBear>(7, 17, 150, 3), 1).features;
    assert!(band.bilinear && !band.partial_bilinear() && band.sparse_bilinear());
    let full = decide(&seeded_bilinear::<12, BabyBear>(6, 0), 1).features;
    assert_eq!(full.top_variables, 12 * 12);
    assert!(!full.sparse_bilinear());
    let ks = decide(&kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1), 1).features;
    assert_eq!(ks.top_variables, ks.generator_variables);
    // A linear generator's top form is its linear part; the constant holds no variable.
    let linear: Vec<MultivariatePolynomial<2, Zp32003>> = vec![MultivariatePolynomial::new(&[
        (crate::Monomial::new(&[1, 0]), Zp32003::new(1)),
        (crate::Monomial::new(&[0, 1]), Zp32003::new(1)),
        (crate::Monomial::new(&[0, 0]), Zp32003::new(1)),
    ])];
    assert_eq!(decide(&linear, 1).features.top_variables, 2);
    for f in [
        decide(&katsura::<10, Zp32003>(), 1).features,
        decide(&dense_quadratic::<11, Zp32003>(11), 1).features,
        decide(&seeded_bilinear::<12, BabyBear>(6, 1), 1).features,
    ] {
        assert!(!f.sparse_bilinear(), "{f:?}");
    }
}

/// #1858: with the switch set, the seeded family sparse and overdetermined at 14 variables goes
/// to the shipping F4 on the caller's count at every count, from 6/5 generators a variable:
/// `bilinear-7x7-s3-m17-d150` (1.21, where conventional F4 ran 3.6-10x faster) among them.
/// Without it they take the signature route.
#[test]
fn test_the_sparse_bilinear_rule_sends_the_sparse_overdetermined_family_to_the_shipping_f4() {
    use crate::fields::BabyBear;
    for system in [
        sparse_seeded::<14, BabyBear>(7, 17, 150, 3),
        sparse_seeded::<14, BabyBear>(7, 19, 100, 4),
        sparse_seeded::<14, BabyBear>(7, 28, 150, 3),
    ] {
        for count in [1, 8, 32] {
            assert_eq!(decide(&system, count).route, SignatureRoute::Signature);
            for both in [false, true] {
                let on = decide_sparse_bilinear(&system, count, both);
                assert_eq!(
                    on.route,
                    SignatureRoute::Shipping(ShippingReason::SparseBilinear),
                    "{count}"
                );
                assert_eq!((on.cascade, on.workers), (None, count));
            }
        }
    }
}

/// #1858: at 16 variables the rule takes a row whose degree-two parts hold about half the
/// variables (`bilinear-8x8-s4-m22-d100`, where the signature route did not finish in 120 s).
#[test]
fn test_the_sparse_bilinear_rule_takes_sixteen_variables() {
    use crate::fields::BabyBear;
    let system = sparse_seeded::<16, BabyBear>(8, 22, 100, 4);
    assert_eq!(
        decide_sparse_bilinear(&system, 1, false).route,
        SignatureRoute::Shipping(ShippingReason::SparseBilinear)
    );
}

/// #1858: the refit leaves on the signature route the sub-second rows of 12 variables where the
/// fitted rule lost at one worker (`6x6-s1-m15-d200` 3.4x, `4x8-s3-m18-d100` 2.2x,
/// `4x8-s3-m15-d100` and `6x6-s1-m15-d100` 1.5x) and the rows of 14 variables whose degree-two
/// parts hold 2/3 of the variables or more (`7x7-s4-m19-d300`, which the signature route took
/// 3.6x faster at one worker).
#[test]
fn test_the_sparse_bilinear_rule_leaves_small_calls_and_wide_parts_alone() {
    use crate::fields::BabyBear;
    for system in [
        sparse_seeded::<12, BabyBear>(6, 15, 200, 1),
        sparse_seeded::<12, BabyBear>(4, 18, 100, 3),
        sparse_seeded::<12, BabyBear>(4, 15, 100, 3),
        sparse_seeded::<12, BabyBear>(6, 15, 100, 1),
    ] {
        let on = decide_sparse_bilinear(&system, 1, false);
        assert!(!on.features.sparse_bilinear(), "{:?}", on.features);
        assert_eq!(on.route, SignatureRoute::Signature);
    }
    for system in [
        sparse_seeded::<14, BabyBear>(7, 19, 300, 4),
        sparse_seeded::<14, BabyBear>(7, 17, 300, 5),
    ] {
        let on = decide_sparse_bilinear(&system, 1, false);
        assert!(!on.features.sparse_bilinear(), "{:?}", on.features);
        assert_eq!(on.route, SignatureRoute::Signature);
    }
}

/// #1858: the switch leaves the square sparse rows (`bilinear-6x6-s2-d100`, which the signature
/// engine won 5x at one worker), the full-support family square and overdetermined, and the
/// controls on the route and team they have without it. With #1850's switch also set, #1850's
/// Kipnis-Shamir rows keep #1850's decision.
#[test]
fn test_the_sparse_bilinear_rule_leaves_other_shapes_alone() {
    use crate::fields::BabyBear;
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (off, on) = (
                decide(system, count),
                decide_sparse_bilinear(system, count, false),
            );
            assert!(!on.features.sparse_bilinear());
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    unmoved(&sparse_seeded::<12, BabyBear>(6, 12, 100, 2));
    unmoved(&sparse_seeded::<12, BabyBear>(6, 12, 50, 1));
    unmoved(&sparse_seeded::<12, BabyBear>(6, 18, 1000, 1));
    unmoved(&sparse_seeded::<14, BabyBear>(7, 21, 1000, 1));
    unmoved(&seeded_bilinear::<12, BabyBear>(6, 0));
    unmoved(&seeded_bilinear::<16, BabyBear>(4, 0));
    unmoved(&seeded_bilinear::<12, BabyBear>(6, 1));
    unmoved(&kipnis_shamir::<10, Zp32003>(5, 5, 4, 3, 1));
    unmoved(&dense_quadratic::<11, Zp32003>(11));
    unmoved(&katsura::<10, Zp32003>());
    unmoved(&eco::<11, Zp32003>());
    unmoved(&noon::<9, Zp32003>());
    unmoved(&cyclic::<7, Goldilocks>());
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
    for count in [1, 8] {
        for system in [
            kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1),
            kipnis_shamir::<14, Zp32003>(8, 6, 5, 3, 1),
        ] {
            assert_eq!(
                decide_sparse_bilinear(&system, count, true).route,
                decide_bilinear(&system, count).route
            );
        }
    }
}

/// #1858: on the sparse-bilinear route the entry point returns the shipping F4's basis.
#[test]
fn test_entry_point_equals_shipping_f4_on_the_sparse_bilinear_route() {
    let system = sparse_seeded::<14, Zp32003>(7, 28, 150, 3);
    let mut options = workers(2);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    options.signature.sparse_bilinear_conventional = true;
    let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(
        report.route,
        SignatureRoute::Shipping(ShippingReason::SparseBilinear)
    );
    assert_eq!(basis, Ok(expected));
}

/// With the three off-by-default route switches set (the linear-generator switch and both
/// bilinear rules), M40's guard families at their guard sizes (Eco-12 to -14, Katsura-12 and -13,
/// Noon-9 and -10, dense MQ-11 and -12, at a 31-bit and a 64-bit field) and stand-ins for M42's
/// panel rows (dense MQ-14, the seeded bilinear 4x12 and 8x8, MinRank's dense sextics, a sparse
/// septic) keep the route and team of the default options.
#[test]
fn test_the_frontier_route_switches_move_no_guard_or_panel_shape() {
    use crate::fields::BabyBear;
    fn unmoved<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 16, 32] {
            let mut options = workers(count);
            options.signature.sparse_cubic_linear = true;
            options.signature.bilinear_conventional = true;
            options.signature.sparse_bilinear_conventional = true;
            let on = signature_route(system, GREVLEX, &options).expect("graded");
            let off = decide(system, count);
            assert_eq!((on.route, on.workers), (off.route, off.workers), "{count}");
        }
    }
    fn guards<F: FiniteField>() {
        unmoved(&eco::<12, F>());
        unmoved(&eco::<13, F>());
        unmoved(&eco::<14, F>());
        unmoved(&katsura::<12, F>());
        unmoved(&katsura::<13, F>());
        unmoved(&noon::<9, F>());
        unmoved(&noon::<10, F>());
        unmoved(&dense_quadratic::<11, F>(11));
        unmoved(&dense_quadratic::<12, F>(12));
    }
    guards::<BabyBear>();
    guards::<Goldilocks>();
    unmoved(&dense_quadratic::<14, BabyBear>(14));
    unmoved(&seeded_bilinear::<16, BabyBear>(4, 0));
    unmoved(&seeded_bilinear::<16, BabyBear>(8, 0));
    unmoved(&dense::<7, Zp32003>(28, 6, 1784));
    unmoved(&sparse_powers::<12, Goldilocks>(7));
}

/// The dispatch decision at `count` workers with #2277's `ranked_on_bilinear` set to `rule`.
fn decide_with_rule<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
    rule: bool,
) -> (F4Options, SignatureDispatch) {
    let mut options = workers(count);
    options.signature.ranked_on_bilinear = rule;
    let decided = signature_route(system, GREVLEX, &options).expect("graded");
    (options, decided)
}

/// The dispatch decision at `count` workers with #2277's `ranked_on_bilinear` set.
fn decide_ranked<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    count: usize,
) -> (F4Options, SignatureDispatch) {
    decide_with_rule(system, count, true)
}

/// #2254: the rule is on in the default and conventional presets and off in the baseline, a bilinear input kept on the signature route gets the ranked cascade with no option set, and clearing the rule gives it the kept cascade.
#[test]
fn test_ranked_on_bilinear_is_on_by_default() {
    use crate::fields::BabyBear;
    assert!(F4Options::default().signature.ranked_on_bilinear);
    assert!(F4Options::conventional().signature.ranked_on_bilinear);
    assert!(!F4Options::baseline().signature.ranked_on_bilinear);
    let system = seeded_bilinear::<16, BabyBear>(4, 0);
    let options = workers(8);
    let decided = decide(&system, 8);
    assert_eq!(decided.route, SignatureRoute::Signature);
    assert!(decided.features.bilinear && decided.ranked_on_bilinear);
    assert!(routed_options::<BabyBear>(&options, &decided).ranked_cascade);
    let (options, cleared) = decide_with_rule(&system, 8, false);
    assert_eq!(cleared.route, SignatureRoute::Signature);
    assert!(cleared.features.bilinear && !cleared.ranked_on_bilinear);
    assert!(!routed_options::<BabyBear>(&options, &cleared).ranked_cascade);
}

/// #2277: with the rule set, the bilinear inputs the dispatcher keeps on the signature route get
/// the ranked cascade at every count: the seeded 4x12 and 8x8 rows of M45's read, at both guard
/// fields, and the square phosphorylation shape #1850's rule leaves there.
#[test]
fn test_ranked_on_bilinear_fires_on_the_bilinear_signature_rows() {
    use crate::fields::BabyBear;
    fn fires<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (options, on) = decide_ranked(system, count);
            let off = decide_with_rule(system, count, false).1;
            assert_eq!(on.route, SignatureRoute::Signature, "{count}");
            assert_eq!(
                (&on.route, on.workers),
                (&off.route, off.workers),
                "{count}"
            );
            assert!(on.features.bilinear && on.ranked_on_bilinear, "{count}");
            assert!(routed_options::<F>(&options, &on).ranked_cascade);
        }
    }
    fires(&seeded_bilinear::<16, BabyBear>(4, 0));
    fires(&seeded_bilinear::<16, Goldilocks>(4, 0));
    fires(&seeded_bilinear::<16, BabyBear>(8, 0));
    fires(&phosphorylation::<24, crate::fields::Mersenne31>(7));
}

/// #2277: the rule fires on no input the dispatcher ships and on none that is not bilinear. An
/// overdetermined Kipnis-Shamir row goes to conventional F4 under #1850's default; M40's 24
/// guard shapes (13 at a 31-bit field, 11 at a 64-bit one), dense MQ-14 and a perturbed bilinear
/// system keep the kept cascade.
#[test]
fn test_ranked_on_bilinear_fires_on_no_guard_and_no_shipped_input() {
    use crate::{fields::BabyBear, grobner::sigf4::tests::chandrasekhar_h};
    fn quiet<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        for count in [1, 8, 32] {
            let (options, on) = decide_ranked(system, count);
            let off = decide_with_rule(system, count, false).1;
            assert_eq!(
                (&on.route, on.workers),
                (&off.route, off.workers),
                "{count}"
            );
            assert!(!on.ranked_on_bilinear, "{count}: {:?}", on.features);
            if on.route == SignatureRoute::Signature {
                assert!(!on.features.bilinear, "{count}");
                assert!(!routed_options::<F>(&options, &on).ranked_cascade);
            }
        }
    }
    fn guards<F: FiniteField>() {
        quiet(&eco::<12, F>());
        quiet(&eco::<13, F>());
        quiet(&chandrasekhar_h::<11, F>());
        quiet(&chandrasekhar_h::<12, F>());
        quiet(&chandrasekhar_h::<13, F>());
        quiet(&katsura::<12, F>());
        quiet(&katsura::<13, F>());
        quiet(&noon::<9, F>());
        quiet(&noon::<10, F>());
        quiet(&dense_quadratic::<11, F>(11));
        quiet(&dense_quadratic::<12, F>(12));
    }
    guards::<BabyBear>();
    guards::<Goldilocks>();
    quiet(&eco::<14, BabyBear>());
    quiet(&chandrasekhar_h::<14, BabyBear>());
    quiet(&dense_quadratic::<14, BabyBear>(14));
    quiet(&seeded_bilinear::<12, BabyBear>(6, 1));
    let shipped = kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1);
    let (_, on) = decide_ranked(&shipped, 8);
    assert_eq!(on.route, SignatureRoute::Shipping(ShippingReason::Bilinear));
    assert!(on.features.bilinear && !on.ranked_on_bilinear);
}

/// #2277: the rule changes no basis. At four workers a seeded bilinear system returns the basis
/// conventional F4 returns with the rule set and without it.
#[test]
fn test_ranked_on_bilinear_keeps_the_basis() {
    let system = seeded_bilinear::<8, Zp32003>(4, 0);
    let expected = f4_with_options(&system, GREVLEX, &F4Options::conventional())
        .expect("completes")
        .0;
    let mut options = workers(4);
    for on in [false, true] {
        options.signature.ranked_on_bilinear = on;
        let (basis, report) = f4_signature_reported(&system, GREVLEX, &options);
        assert_eq!(report.route, SignatureRoute::Signature);
        assert_eq!(report.ranked_on_bilinear, on);
        assert_eq!(basis.as_ref(), Ok(&expected), "{on}");
    }
}

#[test]
fn measured_attempt_retains_refused_round_across_fallback() {
    let system = katsura::<7, Zp32003>();
    let mut options = workers(1);
    options.limits.max_live_bytes = 1;
    let (_, plain) = f4_signature_reported(&system, GREVLEX, &options);
    assert!(plain.signature_attempt.is_none());
    options.diagnostics.measure_stages = true;
    let (_, report) = f4_signature_reported(&system, GREVLEX, &options);
    assert_eq!(report.route, plain.route);
    let SignatureRoute::Shipping(ShippingReason::Fallback(ref reason)) = report.route else {
        panic!("expected a signature size stop");
    };
    let attempt = report.signature_attempt.unwrap();
    assert_eq!(attempt.stop.as_ref(), Some(reason));
    let last = attempt.batches.last().unwrap();
    assert!(!last.completed);
    assert!(last.peak_live_bytes > options.limits.max_live_bytes);
    assert_eq!(attempt.peak_live_bytes, last.peak_live_bytes);
    assert!(attempt.wall >= last.wall);
}

#[test]
fn completed_rounds_preserve_basis_and_reconcile_with_totals() {
    use crate::grobner::sigf4::sig_f4_reported;
    let system = katsura::<7, Zp32003>();
    let mut options = SigF4Options::default();
    let (expected, plain) = sig_f4_reported(&system, GREVLEX, &options);
    assert!(plain.batch_series.is_empty());
    options.measure_stages = true;
    let (basis, stats) = sig_f4_reported(&system, GREVLEX, &options);
    assert_eq!(basis.unwrap(), expected.unwrap());
    let rounds = &stats.batch_series;
    assert!(rounds.len() > 1 && rounds.iter().all(|b| b.completed));
    assert_eq!(
        rounds.iter().filter(|b| b.selected > 0).count(),
        stats.batches
    );
    assert_eq!(
        rounds.iter().map(|b| b.selected).sum::<usize>(),
        stats.targets - stats.promoted_reducers
    );
    assert_eq!(
        rounds.iter().map(|b| b.matrix_entries).sum::<u64>(),
        stats.matrix_entries
    );
    assert_eq!(
        rounds.iter().map(|b| b.rejected_product).sum::<usize>(),
        stats.rejected_product
    );
    assert_eq!(
        rounds.iter().map(|b| b.zero_rows).sum::<usize>(),
        stats.zero_rows
    );
    assert_eq!(
        rounds.iter().map(|b| b.rows).max(),
        Some(plain.max_matrix_rows)
    );
    assert_eq!(
        rounds.iter().map(|b| b.columns).max(),
        Some(plain.max_matrix_columns)
    );
    assert_eq!(
        rounds.iter().map(|b| b.peak_live_bytes).max(),
        Some(plain.claim_peak_live_bytes)
    );
    assert_eq!(
        rounds.iter().map(|b| b.elimination).sum::<Duration>(),
        stats.elimination
    );
}

#[test]
fn observer_stop_is_typed_with_or_without_retaining_rounds() {
    use crate::grobner::{sig_f4_observed, SignatureBatch, SignatureBatchObserver};
    struct Stop(usize);
    impl SignatureBatchObserver for Stop {
        fn should_stop(&mut self, batch: &SignatureBatch) -> bool {
            assert!(batch.completed);
            self.0 += 1;
            self.0 == 2
        }
    }
    for measure_stages in [false, true] {
        let mut stop = Stop(0);
        let options = SigF4Options {
            measure_stages,
            ..Default::default()
        };
        let (result, stats) =
            sig_f4_observed(&katsura::<7, Zp32003>(), GREVLEX, &options, &mut stop);
        assert_eq!(result, Err(SigF4Error::Budget(F4Error::StoppedByObserver)));
        assert_eq!(stop.0, 2);
        assert_eq!(stats.batch_series.len(), if measure_stages { 2 } else { 0 });
    }
}

/// #2642's reference: the feature scan as it walked every monomial's exponents three times,
/// for support, top degree and held variables. The one-pass scan must stay bit-identical.
fn reference_scan<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    workers: usize,
    field_bits: u32,
) -> DispatchFeatures {
    let mut used = [false; N];
    // Variables with a pure power in some top form; a nonzero constant covers them all.
    let mut covered = [false; N];
    let mut degrees = Vec::with_capacity(generators.len());
    let mut unit = (F::ONE + F::ONE).is_zero();
    let mut blocks = super::Blocks::<N>::new();
    let mut features = DispatchFeatures {
        workers,
        field_bits,
        ..DispatchFeatures::default()
    };
    for p in generators.iter().filter(|p| !p.is_zero()) {
        features.generators += 1;
        features.terms += p.terms().len();
        let degree = p.degree();
        if degree == 0 {
            covered = [true; N];
        }
        unit = unit && p.terms().values().all(|c| *c == F::ONE);
        let mut holds = [false; N];
        let mut top = [false; N];
        for m in p.terms().keys() {
            let mut support = m.exponents().iter().enumerate().filter(|(_, &e)| e > 0);
            match (support.next(), support.next()) {
                (Some((k, &e)), None) => {
                    covered[k] |= u64::from(e) == degree;
                    blocks.split &= e != 2;
                }
                (Some((a, &1)), Some((b, &1))) if support.next().is_none() => blocks.apart(a, b),
                _ => {}
            }
            let at_top = m.exponents().iter().map(|&e| u64::from(e)).sum::<u64>() == degree;
            for ((seen, in_top), &e) in holds.iter_mut().zip(top.iter_mut()).zip(m.exponents()) {
                *seen |= e > 0;
                *in_top |= at_top && e > 0;
            }
        }
        features.generator_variables += holds.iter().filter(|&&h| h).count();
        features.top_variables += top.iter().filter(|&&h| h).count();
        for (seen, held) in used.iter_mut().zip(holds) {
            *seen |= held;
        }
        features.linear_generators += usize::from(degree == 1);
        degrees.push(degree);
        features.max_degree = features.max_degree.max(degree);
        if degree > 1
            && (features.min_nonlinear_degree == 0 || degree < features.min_nonlinear_degree)
        {
            features.min_nonlinear_degree = degree;
        }
    }
    features.variables = used.iter().filter(|&&u| u).count();
    features.infinity_witness = (0..N).find(|&k| used[k] && !covered[k]);
    features.unit_characteristic_two = unit && features.generators > 0;
    features.bilinear = blocks.split && features.max_degree == 2;
    features.monomials = degrees
        .iter()
        .map(|&d| super::monomials_up_to_degree(features.variables, d))
        .fold(0, u64::saturating_add);
    features
}

/// #2642: the one-pass scan is bit-identical to the three-walk reference on the dispatch corpus:
/// M40's guard shapes at both fields, the rule rows, and the sparse and planted families.
#[test]
fn test_the_one_pass_scan_matches_the_three_walk_reference() {
    use crate::{fields::BabyBear, grobner::sigf4::tests::chandrasekhar_h};
    fn same<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        let bits = u32::try_from(8 * std::mem::size_of::<F>()).unwrap_or(u32::MAX);
        for count in [1, 8, 32] {
            let decision = signature_route(system, GREVLEX, &workers(count)).expect("graded");
            let reference = reference_scan(system, count, bits);
            assert_eq!(decision.features, reference, "{count} workers");
        }
    }
    same(&eco::<12, BabyBear>());
    same(&eco::<13, BabyBear>());
    same(&eco::<14, BabyBear>());
    same(&eco::<12, Goldilocks>());
    same(&eco::<13, Goldilocks>());
    same(&eco::<14, Goldilocks>());
    same(&katsura::<12, BabyBear>());
    same(&katsura::<13, BabyBear>());
    same(&katsura::<12, Goldilocks>());
    same(&katsura::<13, Goldilocks>());
    same(&noon::<9, BabyBear>());
    same(&noon::<10, BabyBear>());
    same(&noon::<9, Goldilocks>());
    same(&noon::<10, Goldilocks>());
    same(&dense_quadratic::<11, BabyBear>(1));
    same(&dense_quadratic::<12, BabyBear>(1));
    same(&dense_quadratic::<11, Goldilocks>(1));
    same(&dense_quadratic::<12, Goldilocks>(1));
    same(&chandrasekhar_h::<11, BabyBear>());
    same(&chandrasekhar_h::<12, BabyBear>());
    same(&chandrasekhar_h::<13, BabyBear>());
    same(&chandrasekhar_h::<14, BabyBear>());
    same(&chandrasekhar_h::<11, Goldilocks>());
    same(&chandrasekhar_h::<12, Goldilocks>());
    same(&chandrasekhar_h::<13, Goldilocks>());
    same(&chandrasekhar_h::<14, Goldilocks>());
    same(&dense::<12, Zp32003>(24, 2, 7));
    same(&dense::<12, BabyBear>(13, 2, 7));
    same(&dense::<7, Zp32003>(28, 6, 1784));
    same(&sparse_seeded::<14, BabyBear>(7, 17, 150, 3));
    same(&seeded_bilinear::<16, BabyBear>(4, 0));
    same(&kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1));
    // A planted row with a constant term and mixed degrees: the pure-power and top-form paths.
    let planted: Vec<MultivariatePolynomial<6, Zp32003>> = dense::<6, Zp32003>(10, 2, 11)
        .into_iter()
        .map(|g| {
            let value = g.eval(&(1..=6).map(Zp32003::new).collect::<Vec<_>>());
            g - MultivariatePolynomial::new(&[(crate::Monomial::new(&[0; 6]), value)])
        })
        .collect();
    same(&planted);
}

/// #2755: the scan on a team, forced below its size threshold, is bit-identical to the three-walk
/// reference on the dispatch corpus at every team size, the constant-term and pure-power rows included.
#[test]
fn test_the_team_scan_matches_the_three_walk_reference() {
    use crate::{fields::BabyBear, grobner::sigf4::tests::chandrasekhar_h};
    fn same<const N: usize, F: FiniteField>(system: &[MultivariatePolynomial<N, F>]) {
        let bits = u32::try_from(8 * std::mem::size_of::<F>()).unwrap_or(u32::MAX);
        for count in [2, 3, 8, 32] {
            let team = super::scan_features_on(system, count, bits, 0);
            assert_eq!(team, reference_scan(system, count, bits), "{count} workers");
        }
    }
    same(&eco::<13, BabyBear>());
    same(&katsura::<12, Goldilocks>());
    same(&noon::<9, BabyBear>());
    same(&dense_quadratic::<11, BabyBear>(1));
    same(&chandrasekhar_h::<12, BabyBear>());
    same(&dense::<12, Zp32003>(24, 2, 7));
    same(&dense::<7, Zp32003>(28, 6, 1784));
    same(&sparse_seeded::<14, BabyBear>(7, 17, 150, 3));
    same(&seeded_bilinear::<16, BabyBear>(4, 0));
    same(&kipnis_shamir::<14, Zp32003>(6, 6, 5, 3, 1));
    let planted: Vec<MultivariatePolynomial<6, Zp32003>> = dense::<6, Zp32003>(10, 2, 11)
        .into_iter()
        .map(|g| {
            let value = g.eval(&(1..=6).map(Zp32003::new).collect::<Vec<_>>());
            g - MultivariatePolynomial::new(&[(crate::Monomial::new(&[0; 6]), value)])
        })
        .collect();
    same(&planted);
    // A nonzero constant among the generators covers every variable.
    let mut constant = katsura::<7, Zp32003>();
    constant.push(MultivariatePolynomial::new(&[(
        crate::Monomial::new(&[0; 7]),
        Zp32003::new(5),
    )]));
    same(&constant);
}

/// #2755: a team of one, or an input under the threshold, scans on the calling thread and
/// agrees with the reference; the threshold is what keeps small inputs off a team.
#[test]
fn test_the_scan_stays_serial_under_its_threshold() {
    let system = katsura::<9, Zp32003>();
    let terms: usize = system.iter().map(|p| p.terms().len()).sum();
    assert!(terms * 9 < super::SCAN_TEAM_MIN_EXPONENTS);
    for count in [1, 8] {
        assert_eq!(
            super::scan_features_on(&system, count, 32, super::SCAN_TEAM_MIN_EXPONENTS),
            reference_scan(&system, count, 32)
        );
    }
}

mod rules;
