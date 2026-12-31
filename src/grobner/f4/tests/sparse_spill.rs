//! #2726: a basis on sparse keys (#2522) whose terms outgrow the keys after the first batches.
//!
//! The batch whose closure meets a product no key holds reruns on the full-width closure over a
//! spilled copy of the basis, and the basis itself moves to full width at the next batch. These
//! tests build systems that reach that path at a chosen point, prove it is taken, and require the
//! basis and every counter of the path that stays at full width throughout.

use super::*;
use crate::{fields::Zp2147483647, grobner::f4::symbolic::SPILLED_CLOSURES};

/// Whether the basis held sparse keys when each batch began.
#[derive(Default)]
struct OnKeys(Vec<bool>);

impl<const N: usize, G: FiniteField> BatchObserver<N, G> for OnKeys {
    fn batch(&mut self, basis: &MonicBasis<N, G>, _pairs: &[CriticalPair<N>]) {
        self.0.push(basis.stores_sparse());
    }

    fn reads_basis(&self) -> bool {
        false
    }
}

fn monomial<const W: usize>(pairs: &[(usize, u32)]) -> Monomial<W> {
    let mut exponents = [0u32; W];
    for &(index, exponent) in pairs {
        exponents[index] += exponent;
    }
    Monomial::<W>::new(&exponents)
}

fn c<G: FiniteField>(value: u64) -> G {
    G::new(value)
}

/// `x_j = x_{j-4} x_{j-3} + j` on variables `from..W`, three-variable leads at degree 2: every
/// product fits a key (the chain of #1939's test).
fn chain<const W: usize, G: FiniteField>(from: usize) -> Vec<MultivariatePolynomial<W, G>> {
    let v = |k: usize| from + k;
    let mut system: Vec<MultivariatePolynomial<W, G>> = (0..4)
        .map(|i| {
            MultivariatePolynomial::new(&[
                (monomial(&[(v(i), 2)]), c(1)),
                (monomial(&[(v((i + 1) % 4), 1), (v((i + 2) % 4), 1)]), c(3)),
                (Monomial::one(), c(i as u64 + 1)),
            ])
        })
        .collect();
    for j in 4..W - from {
        system.push(MultivariatePolynomial::new(&[
            (monomial(&[(v(j), 1), (v(j - 4), 1)]), c(1)),
            (monomial(&[(v(j - 3), 1), (v(j - 1), 1)]), c(2)),
            (monomial(&[(v(j), 1)]), c(1)),
            (Monomial::one(), c(j as u64)),
        ]));
    }
    system
}

/// Degree-6 leads in four variables that overlap three apart, with six-variable tails, on
/// variables `0..26`: every input term fits a key, and a reducer multiple of a tail does not.
/// Their pairs sit at degree 7 and above, after a degree-2 chain's.
fn outgrowing<const W: usize, G: FiniteField>() -> Vec<MultivariatePolynomial<W, G>> {
    (0..4)
        .map(|k| {
            let i = 3 * k;
            let tail: Vec<(usize, u32)> = (0..6).map(|t| (i + 14 + t, 1)).collect();
            MultivariatePolynomial::new(&[
                (
                    monomial(&[(i, 3), (i + 1, 1), (i + 2, 1), (i + 3, 1)]),
                    c(1),
                ),
                (monomial(&tail), c(k as u64 + 2)),
                (monomial(&[(i + 1, 1)]), c(1)),
            ])
        })
        .collect()
}

/// Runs `system` with the basis on keys at one worker and returns the batches' key states and the
/// spilled closures, after checking the basis and every counter against the full-width run, and
/// the basis and the common counters against a team of four.
fn run<const N: usize, G: FiniteField>(
    system: &[MultivariatePolynomial<N, G>],
    order: MonomialOrder,
    name: &str,
) -> (Vec<bool>, usize) {
    let options = |sparse_basis_terms: bool, workers: usize| {
        let mut options = F4Options::conventional();
        options.reduction.sparse_basis_terms = sparse_basis_terms;
        options.parallel.symbolic = crate::grobner::ParallelSymbolic::Auto {
            max_workers: workers,
        };
        // The parallel forward pass's counters depend on the schedule; one worker keeps every
        // counter a function of the input.
        options.parallel.forward = crate::grobner::ParallelForward::Serial;
        options
    };
    let (full, full_stats) = f4_with_options(system, order, &options(false, 1)).expect("in limits");

    let mut on_keys = OnKeys::default();
    let before = SPILLED_CLOSURES.get();
    let (basis, stats) = f4_observed_reported(system, order, &options(true, 1), &mut on_keys);
    let spilled = SPILLED_CLOSURES.get() - before;
    assert_eq!(basis.expect("in limits"), full, "{name}, {order:?}");
    assert_eq!(stats, full_stats, "{name}, {order:?}");

    let (team, team_stats) = f4_with_options(system, order, &options(true, 4)).expect("in limits");
    assert_eq!(team, full, "{name}, {order:?}, a team");
    assert_eq!(
        team_stats.common, full_stats.common,
        "{name}, {order:?}, a team"
    );
    (on_keys.0, spilled)
}

/// A degree-2 chain beside generators whose degree-7 products outgrow the keys: the basis stays
/// on keys through the chain's batches, one batch reads a spilled copy, and the basis is at full
/// width from the next batch to the last. The result is the full-width run's, counters included.
#[test]
fn test_terms_that_outgrow_the_keys_late_spill_once_and_keep_the_basis() {
    for order in [
        MonomialOrder::GradedReverseLexicographic,
        MonomialOrder::GradedLexicographic,
    ] {
        let mut system = chain::<48, Zp2147483647>(30);
        system.extend(outgrowing::<48, Zp2147483647>());
        let (on_keys, spilled) = run(&system, order, "chain then outgrowing");

        let first_full = on_keys
            .iter()
            .position(|&keys| !keys)
            .unwrap_or_else(|| panic!("{order:?}: the basis never left the keys: {on_keys:?}"));
        assert!(
            first_full >= 3,
            "{order:?}: the keys gave out in batch {first_full}, not late: {on_keys:?}"
        );
        assert!(
            on_keys[first_full..].iter().all(|&keys| !keys),
            "{order:?}: a basis at full width went back to keys: {on_keys:?}"
        );
        assert_eq!(spilled, 1, "{order:?}: one batch reads a spilled copy");
    }
}

/// The control: the chain alone stays on keys in every batch and never spills.
#[test]
fn test_a_chain_that_fits_the_keys_never_spills() {
    let system = chain::<48, Zp2147483647>(30);
    let (on_keys, spilled) = run(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        "chain alone",
    );
    assert!(on_keys.len() >= 3, "{on_keys:?}");
    assert!(on_keys.iter().all(|&keys| keys), "{on_keys:?}");
    assert_eq!(spilled, 0);
}
