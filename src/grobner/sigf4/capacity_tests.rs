//! #1442 gap 8: the engines carry the challenge campaign's 26 variables and its degrees.

use super::sig_f4;
use crate::{
    fields::{Zp2147483647, Zp31},
    grobner::{
        benchmark_systems::{bilinear, BilinearSpec},
        f4_reported, F4Options,
    },
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial, One, Zero,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The reduced basis by conventional F4, equal to the forced signature engine's.
fn both<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
) -> Vec<MultivariatePolynomial<N, F>> {
    let basis = f4_reported(system, GREVLEX, &F4Options::default())
        .0
        .unwrap();
    let signature = sig_f4(system, GREVLEX).unwrap();
    assert_eq!(signature, basis);
    basis
}

/// 26 variables, each in every generator: both engines agree and the basis vanishes at the planted
/// point.
#[test]
fn engines_carry_twenty_six_variables() {
    fn check<F: FiniteField>() {
        let system = bilinear::<26, F>(&BilinearSpec {
            x_variables: 1,
            equations: 26,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed: 1,
        });
        let point = system.point.unwrap();
        let basis = both(&system.generators);
        assert!(basis.iter().all(|g| g.eval(&point).is_zero()));
        assert!(basis.len() >= 26);
    }
    check::<Zp2147483647>();
    check::<Zp31>();
}

/// `x1^k x2 - x26` and `x1 x26^k - x2`.
fn binomials(k: u32) -> Vec<MultivariatePolynomial<26, Zp2147483647>> {
    let term = |powers: &[(usize, u32)]| {
        let mut exponents = [0; 26];
        for &(v, e) in powers {
            exponents[v] = e;
        }
        Monomial::new(&exponents)
    };
    let one = Zp2147483647::one();
    let minus = Zp2147483647::zero() - one;
    vec![
        MultivariatePolynomial::new(&[(term(&[(0, k), (1, 1)]), one), (term(&[(25, 1)]), minus)]),
        MultivariatePolynomial::new(&[(term(&[(0, 1), (25, k)]), one), (term(&[(1, 1)]), minus)]),
    ]
}

/// Exponents past 2^8 and 2^16 are not narrowed: the basis has the shape it has at a small `k`.
#[test]
fn engines_carry_exponents_past_sixteen_bits() {
    let small = both(&binomials(40)).len();
    for k in [300, 70_000] {
        assert_eq!(both(&binomials(k)).len(), small, "k = {k}");
    }
}

/// Past `u32` exponents the product is refused by a panic, never a wrap (#1505).
#[test]
#[should_panic(expected = "monomial exponent overflow")]
fn f4_panics_past_the_u32_edge() {
    let _ = f4_reported(&binomials(u32::MAX - 1), GREVLEX, &F4Options::default());
}

/// As [`f4_panics_past_the_u32_edge`], for the signature engine.
#[test]
#[should_panic(expected = "monomial exponent overflow")]
fn sig_f4_panics_past_the_u32_edge() {
    let _ = sig_f4(&binomials(u32::MAX - 1), GREVLEX);
}
