//! Seeded homogeneous quadratic systems with as many equations as variables (#2479).
//!
//! Each generator is a quadratic form with every monomial `x_i x_j` (`i ≤ j`) present:
//!
//! ```text
//! f_k = Σ_{i ≤ j} c_{k,i,j} x_i x_j,        c_{k,i,j} uniform in F \ {0},   k = 1 … N
//! ```
//!
//! This is the family column bounds for F4 are stated on (ePrint 2026/3150, #2425). The dense MQ
//! rows elsewhere are affine: `full_mq` of `examples/m33_qualify.rs` and
//! [`dense_mq_shaped`](crate::grobner::external::corpus::dense_mq_shaped) carry linear and
//! constant terms.
//!
//! What is known about the generated ideal, and what is not:
//!
//! - **Known, by construction.** `N` generators, each homogeneous of degree 2 with exactly
//!   `N (N + 1) / 2` terms.
//! - **Generic, not guaranteed.** `N` generic forms in `N` variables are a regular sequence: the
//!   only common zero is the origin, the Hilbert series is `(1 + z)^N`, the quotient has dimension
//!   `2^N` and the ideal contains every monomial of degree `N + 1`. A seed fails this exactly when
//!   the resultant of its forms vanishes, which over GF(`q`) happens for about one seed in `q`: at
//!   31 a few seeds in a hundred fail. Nothing here checks a seed;
//!   [`is_regular`] does, from a computed basis.

use rand::{rngs::StdRng, SeedableRng};

#[cfg(feature = "external-runners")]
use crate::grobner::{
    differential::polynomial_to_string,
    external::{FieldSpec, Instance},
};
use crate::{
    grobner::hilbert::{HilbertError, HilbertSeries},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

/// The `N` seeded quadratic forms in `N` variables over `F`.
///
/// Draws come from one `StdRng` seeded with `seed`: generator by generator, and within a generator
/// the coefficient of `x_i x_j` for `i = 0 … N − 1`, `j = i … N − 1`, each `F::random` redrawn
/// until nonzero. The order is part of the family's definition: changing it changes every
/// instance. A seed is reproducible over one field type.
pub fn homogeneous_mq<const N: usize, F: FiniteField>(
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..N)
        .map(|_| {
            let mut terms: Vec<(Monomial<N>, F)> = Vec::with_capacity(N * (N + 1) / 2);
            for i in 0..N {
                for j in i..N {
                    let mut exponents = [0u32; N];
                    exponents[i] += 1;
                    exponents[j] += 1;
                    let coefficient = loop {
                        let c = F::random(&mut rng);
                        if c != F::zero() {
                            break c;
                        }
                    };
                    terms.push((Monomial::new(&exponents), coefficient));
                }
            }
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// The corpus row `mq-homogeneous-<N>-s<seed>`: [`homogeneous_mq`] in the external contract's
/// canonical form, variables `x1 … xN`, with the seed and shape in the transformation line its
/// digest covers. `characteristic` must be `F`'s, a prime. Needs the `external-runners` feature,
/// which carries the contract type.
#[cfg(feature = "external-runners")]
pub fn instance<const N: usize, F: FiniteField>(
    seed: u64,
    characteristic: u64,
    order: MonomialOrder,
) -> Instance {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let generators = homogeneous_mq::<N, F>(seed)
        .iter()
        .map(|p| polynomial_to_string(p, &refs, order))
        .collect();
    Instance::new(
        format!("mq-homogeneous-{N}-s{seed}"),
        "mq-homogeneous",
        FieldSpec::prime(characteristic),
        names,
        generators,
        order,
    )
    .transformed(format!(
        "seeded homogeneous generation (#2479): seed {seed}, m = n = {N}, every monomial of \
         degree 2"
    ))
}

/// Whether `basis`, a Gröbner basis under `order` of `N` quadratic forms in `N` variables, is that
/// of a regular sequence: its Hilbert series is `(1 + z)^N`, so the quotient has dimension `2^N`.
///
/// # Errors
/// A [`HilbertError`] when the series cannot be computed inside the Hilbert module's budgets.
pub fn is_regular<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Result<bool, HilbertError> {
    let generic = HilbertSeries::of_regular_sequence(N, &vec![2; N])?;
    Ok(HilbertSeries::of_basis(basis, order)? == generic)
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "external-runners")]
    use super::instance;
    use super::{homogeneous_mq, is_regular};
    use crate::{
        fields::{PrimeFieldElement64, Zp2147483647, Zp31},
        grobner::{f4, hilbert::HilbertSeries},
        Monomial, MonomialOrder, MultivariatePolynomial,
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    type Goldilocks = PrimeFieldElement64<18446744069414584321>;

    #[test]
    fn test_every_generator_holds_every_quadratic_monomial() {
        let system = homogeneous_mq::<6, Zp31>(3);
        assert_eq!(system.len(), 6);
        for p in &system {
            assert_eq!(p.terms().len(), 21);
            assert!(p.terms().keys().all(|m| m.degree() == 2));
        }
    }

    #[test]
    fn test_seed_determines_the_system() {
        let a = homogeneous_mq::<5, Zp2147483647>(11);
        assert_eq!(a, homogeneous_mq::<5, Zp2147483647>(11));
        assert_ne!(a, homogeneous_mq::<5, Zp2147483647>(12));
    }

    #[test]
    fn test_a_generic_seed_has_quotient_dimension_two_to_the_n() {
        let basis = f4(&homogeneous_mq::<5, Goldilocks>(0), ORDER).unwrap();
        assert_eq!(is_regular(&basis, ORDER), Ok(true));
        let leads: Vec<Monomial<5>> = basis.iter().map(|p| p.leading_monomial(ORDER)).collect();
        let series = HilbertSeries::of_basis(&basis, ORDER).unwrap();
        assert_eq!(series.quotient_dimension(&leads).unwrap(), Some(32));
    }

    /// The row's text is the generator's, and its digest covers the seed.
    #[cfg(feature = "external-runners")]
    #[test]
    fn test_the_instance_renders_the_generator_and_names_its_seed() {
        let row = instance::<6, Zp31>(3, 31, ORDER);
        assert_eq!(row.name, "mq-homogeneous-6-s3");
        assert_eq!((row.variables.len(), row.system.len()), (6, 6));
        let parsed: Vec<MultivariatePolynomial<6, Zp31>> = row
            .system
            .iter()
            .map(|t| {
                MultivariatePolynomial::parse(t, ["x1", "x2", "x3", "x4", "x5", "x6"]).unwrap()
            })
            .collect();
        assert_eq!(parsed, homogeneous_mq::<6, Zp31>(3));
        assert_eq!(
            row.transformation.as_deref(),
            Some("seeded homogeneous generation (#2479): seed 3, m = n = 6, every monomial of degree 2")
        );
        assert_ne!(row.digest(), instance::<6, Zp31>(4, 31, ORDER).digest());
    }

    /// Two forms with a common linear factor are not a regular sequence, and the check says so.
    #[test]
    fn test_a_degenerate_system_is_not_regular() {
        let system: Vec<MultivariatePolynomial<2, Zp31>> = ["x^2 + x*y", "x*y + y^2"]
            .iter()
            .map(|t| MultivariatePolynomial::parse(t, ["x", "y"]).unwrap())
            .collect();
        assert_eq!(is_regular(&f4(&system, ORDER).unwrap(), ORDER), Ok(false));
    }
}
