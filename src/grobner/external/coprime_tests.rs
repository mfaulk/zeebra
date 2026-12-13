//! Coprime-stop regressions on the harness's seeded MQ family and controls.

use crate::{
    fields::{Zp31, Zp32003},
    grobner::{
        benchmark_systems::{eco, katsura},
        sigf4::sig_f4_reported,
        SigF4Options, SigF4Statistics,
    },
    KnownOrder, MonomialOrder, MultivariatePolynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The engine with the switch on, against the same engine with it off.
fn both<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
) -> (SigF4Statistics, SigF4Statistics) {
    let run = |coprime_stop| {
        let options = SigF4Options::default().configured(|o| o.tuning.coprime_stop = coprime_stop);
        let (basis, stats) = sig_f4_reported(system, GREVLEX, &options);
        (basis.expect("the engine finishes"), stats)
    };
    let (off, off_stats) = run(false);
    let (on, on_stats) = run(true);
    assert_eq!(on, off, "the reduced basis moved");
    assert!(!off_stats.coprime_stop && off_stats.coprime_stop_checks == 0);
    (off_stats, on_stats)
}

/// Katsura, Eco and square dense MQ have no coprime tail (#946): the switch changes nothing.
#[test]
fn coprime_stop_never_fires_on_the_controls() {
    for (off, on) in [
        both(&katsura::<6, Zp32003>()),
        both(&katsura::<7, Zp32003>()),
        both(&eco::<7, Zp32003>()),
        both(&dense_mq::<7, Zp32003>(7, 1)),
    ] {
        assert!(!on.coprime_stop);
        assert_eq!(on.coefficient_products, off.coefficient_products);
        assert_eq!(on.batches, off.batches);
    }
}

/// `external::corpus::dense_mq_shaped`, the generator of #946's and #1030's rows: `m` dense
/// quadrics in `N` variables, the constant planted at a seeded point.
fn dense_mq<const N: usize, F: KnownOrder>(
    m: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let p = F::characteristic_u128().expect("a prime field") as u64;
    let instance =
        crate::grobner::external::corpus::dense_mq_shaped(N, m, 1000, seed, p, GREVLEX, true);
    let names: [&str; N] = std::array::from_fn(|i| instance.variables[i].as_str());
    instance
        .system
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).expect("a generator parses"))
        .collect()
}

/// On planted overdetermined dense MQ the leads collapse to the `N` variables a degree before
/// the run ends. The stop fires there, the check reduces only the inputs, and the elimination
/// after it is gone. #946's census at `27dcac03` counted the check's products, 10,608 at
/// 12×24 and 14,196 at 13×26, and 57.0% and 72.8% of the products after it.
#[test]
fn coprime_stop_fires_on_planted_dense_mq() {
    let (off, on) = both(&dense_mq::<12, Zp32003>(24, 1));
    assert!(on.coprime_stop);
    assert_eq!(
        (on.coprime_stop_checks, on.coprime_stop_products),
        (1, 10_608)
    );
    assert_eq!(on.batches + 1, off.batches);
    assert!(on.coefficient_products * 100 < off.coefficient_products * 45);
}

#[test]
fn coprime_stop_fires_on_planted_dense_mq_13x26() {
    let (off, on) = both(&dense_mq::<13, Zp32003>(26, 1));
    assert!(on.coprime_stop);
    assert_eq!(
        (on.coprime_stop_checks, on.coprime_stop_products),
        (1, 14_196)
    );
    assert!(on.coefficient_products * 100 < off.coefficient_products * 30);
}

/// The same family over GF(31), #946's 12×24 row at its small field (56.9% after).
#[test]
fn coprime_stop_fires_on_planted_dense_mq_over_gf31() {
    let (off, on) = both(&dense_mq::<12, Zp31>(24, 1));
    assert!(on.coprime_stop);
    assert!(on.coefficient_products * 100 < off.coefficient_products * 45);
}
