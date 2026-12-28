//! Contracts of the multivariate GCD, squarefree decomposition and composition through the
//! public interface, over every field type of the registry.
//!
//! These were unit tests of `src/poly/multivariate/multivariate_gcd.rs` and
//! `src/poly/multivariate/sparse_multivariate_compose.rs`. They are here so that the field types
//! they run over are compiled into this binary and not into the library's own test binary, whose
//! size the hosted runner and the macOS linker both set a limit on (#2167). Each `field_types!`
//! module is one test per field, as `for_each_field!` gives the library's own tests; that macro
//! asks for `proptest`'s `Arbitrary`, which the fields implement in the library's test build
//! alone and which these bodies do not use. The tests that reach inside either module stay beside
//! it.

mod squarefree_contract {
    use rand::{prelude::StdRng, Rng, SeedableRng};
    use zeebra::{
        fields::{Gf256, Zp2},
        FiniteField, KnownOrder, Monomial, MultivariatePolynomial as SparseMultiPoly,
    };

    /// Everything a squarefree decomposition must satisfy, asserted against `f` itself.
    ///
    /// Checked as a contract rather than against an expected answer, so it can be applied to
    /// inputs nobody factored by hand: the factors multiply back to `f`, each is squarefree,
    /// they are pairwise coprime, their multiplicities are distinct, and none is a unit. A
    /// decomposition that is silently wrong fails at least one of these.
    pub(super) fn assert_contract<const N: usize, G: KnownOrder>(
        f: &SparseMultiPoly<N, G>,
    ) -> Vec<(SparseMultiPoly<N, G>, u32)> {
        let decomposition = f
            .squarefree_decomposition()
            .unwrap_or_else(|e| panic!("{f} has no decomposition: {e}"));

        let product = decomposition
            .iter()
            .fold(SparseMultiPoly::one(), |acc, (factor, multiplicity)| {
                (0..*multiplicity).fold(acc, |acc, _| &acc * factor)
            });
        // `f` up to the unit the factors are normalized by, which is what `normalized` pins.
        assert_eq!(
            product,
            normalized(f),
            "the decomposition {decomposition:?} does not multiply back to {f}"
        );

        let mut multiplicities: Vec<u32> = decomposition.iter().map(|(_, m)| *m).collect();
        multiplicities.sort_unstable();
        let distinct = {
            let mut unique = multiplicities.clone();
            unique.dedup();
            unique.len()
        };
        assert_eq!(
            distinct,
            multiplicities.len(),
            "{f} lists a multiplicity twice: {multiplicities:?}"
        );
        assert!(
            multiplicities.iter().all(|m| *m >= 1),
            "{f} has a factor of multiplicity zero"
        );

        for (i, (factor, _)) in decomposition.iter().enumerate() {
            assert!(!factor.is_one(), "{f} lists a unit as a factor");
            // Squarefree: its own decomposition is itself, once.
            assert_eq!(
                factor.squarefree_decomposition().unwrap(),
                vec![(normalized(factor), 1)],
                "the factor {factor} of {f} is not squarefree"
            );
            for (other, _) in decomposition.iter().skip(i + 1) {
                assert!(
                    factor.gcd(other).is_one(),
                    "the factors {factor} and {other} of {f} share a divisor"
                );
            }
        }
        // The radical is the product of the distinct factors, which is the same list.
        let radical = decomposition
            .iter()
            .fold(SparseMultiPoly::one(), |acc, (factor, _)| &acc * factor);
        assert_eq!(
            f.squarefree_part().unwrap(),
            normalized(&radical),
            "the squarefree part of {f} is not the product of its distinct factors"
        );
        decomposition
    }

    /// Scaled so the lexicographic leading coefficient is one, as the decomposition is.
    fn normalized<const N: usize, G: FiniteField>(
        p: &SparseMultiPoly<N, G>,
    ) -> SparseMultiPoly<N, G> {
        let leading = p.leading_coefficient(zeebra::MonomialOrder::Lexicographic);
        if leading.is_zero() || leading.is_one() {
            p.clone()
        } else {
            p.scale(&leading.inverse())
        }
    }

    /// The eight polynomials over GF(2) in two variables of total degree at most one.
    fn linear_over_gf2() -> Vec<SparseMultiPoly<2, Zp2>> {
        let monomials = [
            Monomial::new(&[0, 0]),
            Monomial::new(&[1, 0]),
            Monomial::new(&[0, 1]),
        ];
        (0..8usize)
            .map(|code| {
                let terms: Vec<(Monomial<2>, Zp2)> = monomials
                    .iter()
                    .enumerate()
                    .map(|(bit, monomial)| (*monomial, Zp2::new(((code >> bit) & 1) as u64)))
                    .collect();
                SparseMultiPoly::new(&terms)
            })
            .collect()
    }

    /// Every planted `u^a * v^b` over GF(2) decomposes to exactly `u` and `v`.
    ///
    /// Exhaustive over the distinct non-constant linear factors — all irreducible, and
    /// pairwise coprime because they are distinct and of degree one — and over multiplicities
    /// one to four. Half of the `(a, b)` pairs have at least one even multiplicity, which is
    /// precisely what the derivative cannot see over GF(2).
    #[test]
    fn test_every_planted_product_over_gf2_is_recovered() {
        let linear: Vec<SparseMultiPoly<2, Zp2>> = linear_over_gf2()
            .into_iter()
            .filter(|p| !p.is_zero() && !p.is_constant())
            .collect();
        assert_eq!(linear.len(), 6, "GF(2) has six non-constant linear forms");

        let mut even_multiplicities = 0;
        for (i, u) in linear.iter().enumerate() {
            for v in linear.iter().skip(i + 1) {
                for a in 1..=4u32 {
                    for b in 1..=4u32 {
                        let f = (0..a).fold(SparseMultiPoly::one(), |acc, _| &acc * u);
                        let f = (0..b).fold(f, |acc, _| &acc * v);
                        let decomposition = assert_contract(&f);

                        // The expected answer, grouped: two factors of the same multiplicity
                        // are reported once, as their product.
                        let mut expected: Vec<(SparseMultiPoly<2, Zp2>, u32)> = if a == b {
                            vec![(normalized(&(u * v)), a)]
                        } else {
                            vec![(normalized(u), a), (normalized(v), b)]
                        };
                        expected.sort_by_key(|(_, m)| *m);
                        let mut found = decomposition;
                        found.sort_by_key(|(_, m)| *m);
                        assert_eq!(found, expected, "u = {u}, v = {v}, a = {a}, b = {b}");

                        if a % 2 == 0 || b % 2 == 0 {
                            even_multiplicities += 1;
                        }
                    }
                }
            }
        }
        assert!(
            even_multiplicities >= 100,
            "only {even_multiplicities} cases had an even multiplicity, which is the case \
             the derivative cannot see"
        );
    }

    /// Every polynomial over GF(2) on the degree-two monomials satisfies the contract.
    ///
    /// 64 inputs nobody chose, including the ones that are squares and the ones that are not,
    /// checked against the contract rather than against an expected factorization — which is
    /// the only way to cover inputs whose factorization is not known in advance.
    #[test]
    fn test_the_contract_holds_over_every_small_polynomial_over_gf2() {
        let monomials: Vec<Monomial<2>> = (0..=2u32)
            .flat_map(|d| (0..=d).map(move |i| Monomial::new(&[i, d - i])))
            .collect();
        assert_eq!(monomials.len(), 6);

        let mut checked = 0;
        for code in 0..(1u32 << monomials.len()) {
            let terms: Vec<(Monomial<2>, Zp2)> = monomials
                .iter()
                .enumerate()
                .map(|(bit, monomial)| (*monomial, Zp2::new(u64::from((code >> bit) & 1))))
                .collect();
            let f: SparseMultiPoly<2, Zp2> = SparseMultiPoly::new(&terms);
            if f.is_zero() {
                continue;
            }
            assert_contract(&f);
            checked += 1;
        }
        assert_eq!(checked, 63, "the sweep did not cover every nonzero input");
    }

    /// A planted product over GF(2^8) with extension coefficients satisfies the contract.
    ///
    /// Over GF(2) the `p`-th root of a coefficient is the identity, so GF(2) alone would not
    /// exercise the inverse Frobenius at all. Here it is `c^128`.
    #[test]
    fn test_the_contract_holds_over_gf256_with_extension_coefficients() {
        type P = SparseMultiPoly<2, Gf256>;
        let parse = |s| P::parse(s, ["x", "y"]).unwrap();
        let u = parse("87*x + 131*y + 200");
        let v = parse("57*x*y + 3");
        for (a, b) in [(2u32, 1u32), (4, 1), (2, 2), (1, 2), (6, 3), (2, 3)] {
            let f = (0..a).fold(P::one(), |acc, _| &acc * &u);
            let f = (0..b).fold(f, |acc, _| &acc * &v);
            let decomposition = assert_contract(&f);
            assert!(
                decomposition.iter().any(|(_, m)| *m == a || *m == b),
                "a = {a}, b = {b} produced {decomposition:?}"
            );
        }
    }

    /// A random product satisfies the contract, over every field `for_each_field!` covers.
    pub(super) fn assert_random_products_satisfy_the_contract<const N: usize, G: KnownOrder>() {
        let mut rng = StdRng::seed_from_u64(0x0408_5f5e);
        let mut nontrivial = 0;
        for _ in 0..8 {
            let draw = |rng: &mut StdRng| -> SparseMultiPoly<N, G> {
                let terms: Vec<(Monomial<N>, G)> = (0..3)
                    .map(|_| {
                        let mut exponents = [0u32; N];
                        for e in exponents.iter_mut() {
                            *e = rng.gen_range(0..2);
                        }
                        (Monomial::new(&exponents), G::random(rng))
                    })
                    .collect();
                SparseMultiPoly::new(&terms)
            };
            let u = draw(&mut rng);
            let v = draw(&mut rng);
            if u.is_zero() || v.is_zero() {
                continue;
            }
            // `u^2 * v` plants a multiplicity the derivative cannot see in characteristic two
            // and can in every other field here, so one body covers both cases.
            let f = &(&u * &u) * &v;
            assert_contract(&f);
            nontrivial += 1;
        }
        assert!(nontrivial > 0, "every drawn case was degenerate");
    }
}

// The squarefree-decomposition contract holds over every field, at two arities.
mod the_squarefree_contract_holds {
    use super::*;

    fn body<F: zeebra::KnownOrder>() {
        squarefree_contract::assert_random_products_satisfy_the_contract::<2, F>();
        squarefree_contract::assert_random_products_satisfy_the_contract::<3, F>();
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}

mod gcd_over_every_field {
    use rand::{prelude::StdRng, Rng, SeedableRng};
    use zeebra::{
        FiniteField, GcdRoute, Monomial, MonomialOrder, MultivariatePolynomial as SparseMultiPoly,
    };

    /// A polynomial with `num_terms` drawn monomials of exponent at most one per variable.
    ///
    /// Written out rather than reached through `Arbitrary`, whose strategy is boxed and so
    /// requires `F: 'static` — a bound the generic body `for_each_field!` writes cannot state.
    fn random_poly<const N: usize, F: FiniteField, R: Rng + rand::CryptoRng>(
        num_terms: usize,
        rng: &mut R,
    ) -> SparseMultiPoly<N, F> {
        let terms: Vec<(Monomial<N>, F)> = (0..num_terms)
            .map(|_| {
                let mut exponents = [0u32; N];
                for e in exponents.iter_mut() {
                    *e = rng.gen_range(0..2);
                }
                (Monomial::new(&exponents), F::random(rng))
            })
            .collect();
        SparseMultiPoly::new(&terms)
    }

    /// The GCD divides both inputs, is symmetric, and is normalized to a monic leading term.
    pub(super) fn assert_gcd_contract_holds<const N: usize, F: FiniteField>() {
        let mut rng = StdRng::seed_from_u64(0x9cd0_1234);
        let mut nontrivial = 0;
        for _ in 0..12 {
            let u = random_poly::<N, F, _>(3, &mut rng);
            let v = random_poly::<N, F, _>(3, &mut rng);
            let w = random_poly::<N, F, _>(3, &mut rng);
            if u.is_zero() || v.is_zero() || w.is_zero() {
                continue;
            }
            let f = &u * &w;
            let g = &v * &w;
            let d = f.gcd(&g);

            // The two routes return the same value, over this field and at this arity.
            assert_eq!(
                d,
                f.gcd_by(&g, GcdRoute::PrimitivePrs),
                "the two GCD routes disagree"
            );
            assert_eq!(d, f.gcd_by(&g, GcdRoute::SubresultantPrs));

            // The GCD divides both inputs.
            assert!(f.exact_div(&d).is_some(), "gcd does not divide f");
            assert!(g.exact_div(&d).is_some(), "gcd does not divide g");
            // The shared factor divides the GCD, so nothing of it was lost.
            assert!(d.exact_div(&w).is_some(), "the shared factor was lost");
            // Symmetric, and normalized.
            assert_eq!(d, g.gcd(&f));
            assert!(d.leading_coefficient(MonomialOrder::Lexicographic).is_one());
            // No operation may leave a zero coefficient in the map.
            assert!(d.terms().values().all(|c| !c.is_zero()));
            nontrivial += 1;
        }
        assert!(nontrivial > 0, "every drawn case was degenerate");
    }
}

// The GCD contract holds over every field, at two arities.
mod the_gcd_contract_holds {
    use super::*;

    fn body<F: zeebra::KnownOrder>() {
        gcd_over_every_field::assert_gcd_contract_holds::<2, F>();
        gcd_over_every_field::assert_gcd_contract_holds::<3, F>();
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}

mod compose_over_every_field {
    use rand::{prelude::StdRng, Rng, SeedableRng};
    use zeebra::{
        FiniteField, Monomial, MultivariatePolynomial as SparseMultiPoly, Polynomial,
        UnivariatePolynomial,
    };

    /// A polynomial with `num_terms` drawn monomials of small exponent and drawn coefficients.
    ///
    /// Written out rather than reached through `Arbitrary`, whose strategy is boxed and so
    /// requires `F: 'static` — a bound the generic body `for_each_field!` writes cannot state.
    fn random_poly<const N: usize, F: FiniteField, R: Rng + rand::CryptoRng>(
        num_terms: usize,
        rng: &mut R,
    ) -> SparseMultiPoly<N, F> {
        let terms: Vec<(Monomial<N>, F)> = (0..num_terms)
            .map(|_| {
                let mut exponents = [0u32; N];
                for e in exponents.iter_mut() {
                    *e = rng.gen_range(0..4);
                }
                (Monomial::new(&exponents), F::random(rng))
            })
            .collect();
        SparseMultiPoly::new(&terms)
    }

    /// Composition agrees with evaluating the substitutions first, at drawn points.
    pub(super) fn assert_compose_agrees_with_evaluation<const N: usize, F: FiniteField>() {
        let mut rng = StdRng::seed_from_u64(0xc0c0_05e1);
        for _ in 0..16 {
            let p = random_poly::<N, F, _>(5, &mut rng);
            let substitutions: [UnivariatePolynomial<F>; N] =
                std::array::from_fn(|_| UnivariatePolynomial::rand(2, &mut rng));
            let composed = p.compose_univariate(&substitutions);

            // No operation may leave a zero coefficient in the map.
            assert!(
                composed.terms().values().all(|c| !c.is_zero()),
                "composition retained a zero coefficient"
            );

            for _ in 0..8 {
                let point: [F; N] = std::array::from_fn(|_| F::random(&mut rng));
                let substituted: Vec<F> = substitutions
                    .iter()
                    .zip(point.iter())
                    .map(|(g, x)| g.eval(x))
                    .collect();
                assert_eq!(
                    composed.eval(&point),
                    p.eval(&substituted),
                    "p = {}, composed = {}",
                    p,
                    composed
                );
            }
        }
    }

    /// The general composition agrees with evaluating the substitutions first.
    pub(super) fn assert_multivariate_compose_agrees_with_evaluation<
        const N: usize,
        F: FiniteField,
    >() {
        let mut rng = StdRng::seed_from_u64(0x9e11_7a4d);
        for _ in 0..16 {
            let p = random_poly::<N, F, _>(5, &mut rng);
            let substitutions: [SparseMultiPoly<N, F>; N] =
                std::array::from_fn(|_| random_poly::<N, F, _>(3, &mut rng));
            let composed = p.compose(&substitutions);
            assert!(
                composed.terms().values().all(|c| !c.is_zero()),
                "composition retained a zero coefficient"
            );

            for _ in 0..8 {
                let point: [F; N] = std::array::from_fn(|_| F::random(&mut rng));
                let substituted: Vec<F> = substitutions.iter().map(|g| g.eval(&point)).collect();
                assert_eq!(composed.eval(&point), p.eval(&substituted));
            }
        }
    }

    /// Composing with the identity is the identity, and with constants is evaluation.
    pub(super) fn assert_compose_endpoints<const N: usize, F: FiniteField>() {
        let mut rng = StdRng::seed_from_u64(0x1de7_1147);
        let identity: [UnivariatePolynomial<F>; N] =
            std::array::from_fn(|_| UnivariatePolynomial::new(&[F::zero(), F::one()]));
        for _ in 0..16 {
            let p = random_poly::<N, F, _>(5, &mut rng);
            assert_eq!(p.compose_univariate(&identity), p);

            let constants: [F; N] = std::array::from_fn(|_| F::random(&mut rng));
            let lifted: [UnivariatePolynomial<F>; N] =
                std::array::from_fn(|i| UnivariatePolynomial::new(&[constants[i]]));
            let collapsed = p.compose_univariate(&lifted);
            assert!(collapsed.is_constant());
            assert_eq!(collapsed.eval(&constants), p.eval(&constants));
        }
    }
}

// Univariate composition agrees with evaluating the substitutions first, over every field.
mod univariate_composition_agrees_with_evaluation {
    use super::*;

    fn body<F: zeebra::KnownOrder>() {
        compose_over_every_field::assert_compose_agrees_with_evaluation::<1, F>();
        compose_over_every_field::assert_compose_agrees_with_evaluation::<2, F>();
        compose_over_every_field::assert_compose_agrees_with_evaluation::<3, F>();
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}

// General composition agrees with evaluating the substitutions first, over every field.
mod multivariate_composition_agrees_with_evaluation {
    use super::*;

    fn body<F: zeebra::KnownOrder>() {
        compose_over_every_field::assert_multivariate_compose_agrees_with_evaluation::<2, F>();
        compose_over_every_field::assert_multivariate_compose_agrees_with_evaluation::<3, F>();
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}

// The identity and constant substitutions behave, over every field.
mod composition_endpoints_hold {
    use super::*;

    fn body<F: zeebra::KnownOrder>() {
        compose_over_every_field::assert_compose_endpoints::<1, F>();
        compose_over_every_field::assert_compose_endpoints::<2, F>();
        compose_over_every_field::assert_compose_endpoints::<3, F>();
    }

    zeebra::field_types!(zeebra::field_type_tests, body);
}
