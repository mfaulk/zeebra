//! Grobner Basis algorithms

pub mod benchmark_systems;
pub mod bilinear_census;
mod buchberger;
mod column_basis;
pub mod decompose;
pub mod differential;
mod divmask;
pub mod external;
pub mod f4;
pub mod fglm;
pub mod field_equations;
pub mod first_point;
pub mod gf2_points;
pub mod hilbert;
pub mod ideal_operations;
pub mod memory_forecast;
mod monomial_probe;
pub mod pairs;
pub mod planning;
pub mod primary;
pub mod probabilistic;
pub mod radical;
pub mod record;
pub mod reference;
mod resource_policy;
pub mod resultant;
mod s_polynomial;
pub mod shape_certificate;
#[cfg(feature = "research-sigf4")]
pub mod sigf4;
#[cfg(not(feature = "research-sigf4"))]
mod sigf4;
mod solve;
mod solve_zero_dimensional;
pub mod specialization_certificate;
pub mod stage_heartbeat;
mod step_checkpoint;
pub mod syzygy;
#[cfg(feature = "research-team-idle")]
pub mod team_idle;
#[cfg(not(feature = "research-team-idle"))]
pub(crate) mod team_idle;
pub mod transform;
pub mod weight_detector;
#[cfg(feature = "research-wide-ring")]
pub mod wide_census;
// Singular's weighted bases, committed as literals. Test data only: nothing on a shipping path
// reads it, and `weighted_reference_bases::tests` is the differential check #624 asked for.
#[cfg(test)]
mod graded_engine_tests;
#[cfg(test)]
mod weighted_reference_bases;

pub use buchberger::{
    buchberger, buchberger_with_criteria, buchberger_with_statistics,
    interreduce_by_matrix_for_benchmark, interreduce_counting_repeats_for_benchmark,
    interreduce_for_benchmark, interreduce_with_route_for_benchmark,
    leading_monomials_are_pairwise_coprime, Statistics,
};
pub use column_basis::ColumnBasis;
pub use decompose::{f4_decomposed, ComponentReport, DecomposeReport, DecomposeRoute};
pub use f4::{
    certify_f4_output, certify_f4_output_with_workers, certify_f4_output_within,
    certify_submitted_basis, certify_submitted_basis_with_witnesses, f4, f4_checkpointed,
    f4_columns_reported, f4_monte_carlo, f4_observed, f4_observed_reported, f4_reported,
    f4_resumable, f4_with_options, trace_batches, verify_ideal_membership, Allowance,
    BatchObserver, BatchOrder, BlockPolicy, BudgetApproach, BudgetLine, BudgetReport, CacheMode,
    CertificationReport, CertificationStage, CertificationStopped, CheckpointError,
    CheckpointSchedule, ConstructionTimings, CountDisabled, CountRefusal, CountRoute,
    DegreeProfile, DegreeStatistics, DivmaskCalibration, F4Checkpoint, F4Diagnostics, F4Error,
    F4Lanes, F4Limits, F4Options, F4Pairs, F4Parallel, F4Reduction, F4Statistics, F4Verification,
    F4Work, Gf2Elimination, GradedEngine, HilbertCounts, HilbertSelection, InterreductionRoute,
    LearnedWork, MatrixInterreduction, MatrixRefusal, MembershipLimits, MembershipStatus,
    MonteCarloStatistics, MonteCarloZeros, PairMultiples, ParallelForward, ParallelSymbolic,
    Provenance, ReducerSelection, ReductionStrategy, ReplayCheck, ReplayFallback, ReplayOutcome,
    ReplayStatistics, ReplayTrace, ResumableError, ScreeningState, SelectionLimits, StopKind,
    SymbolicCounts, WitnessCertificationReport, WitnessError, WitnessLimit, ZeroTestPolicy,
    DIVMASK_BITS, MAX_ZERO_TESTS,
};
pub use fglm::{
    classify_ideal, fglm_to_lex, fglm_to_lex_checked, fglm_to_lex_checkpointed,
    fglm_to_lex_resumable, fglm_to_lex_with_control, fglm_to_lex_with_isolated_factors,
    fglm_to_lex_with_options, is_grobner_basis, krull_dimension, largest_quotient_dimension_within,
    BorderIndex, BorderStatistics, ColumnTarget, ConversionRoute, ConversionStrategy,
    DenseOperatorRule, DependenceTeam, FglmControl, FglmError, FglmMemory, FglmOptions,
    FglmResumableError, FglmStage, FglmStageTimings, FglmStatistics, IdealClass,
    IsolatedFactorStatistics, MultiplicationOperator, OperatorConstruction, OperatorStorage,
    QuotientAlgebra, QuotientBasis, QuotientStatistics, SpectralError, SpectralOptions,
    SpectralStatistics, WiedemannCheckpoint, WiedemannFallback, DEPENDENCE_TEAM_DIMENSION,
    DEPENDENCE_TEAM_NARROW_DIMENSION, PARKED_CELLS_PER_WORKER, RECOMMENDED_MAX_QUOTIENT_DIMENSION,
    RECOMMENDED_MAX_SPAN_ENTRIES,
};
pub use field_equations::{
    field_equations, rational_points_by_enumeration, with_field_equations, FieldEquationError,
};
pub use gf2_points::{
    gf2_all_points, gf2_solve_one, BooleanQuadraticSystem, CrossbredParameters,
    CrossbredStatistics, Gf2Method, Gf2PointError, Gf2PointOptions, Gf2PointReport,
};
pub use hilbert::{
    affine_hilbert_series, is_homogeneous, leading_generators_by_degree, monomials_of_degree,
    top_forms, AffineHilbertError, BigradedHilbertSeries, DegreeAgreement, HilbertComparison,
    HilbertError, HilbertPolynomial, HilbertSeries, ReducedHilbertSeries, SemiregularSeries,
    WeightedHilbertSeries,
};
pub use ideal_operations::{
    eliminate, ideal_contains, ideal_power, ideal_product, ideal_quotient, ideal_sum, ideals_equal,
    intersect, is_proper, is_subideal, radical_contains, saturate, saturate_by_variable,
    IdealOperationError,
};
pub use pairs::{
    CriterionCounts, CriticalPair, PairCriteria, PairQueue, PairQueueFootprint, PairSchedule,
    PairUpdateCounts,
};
pub use planning::{
    analyze, solve_one_planned, Attempt, Choice, Opening, OutcomeClass, PlanBudget, PlanObjective,
    PlannedSolveOptions, SolvePlan, SolvePolicy, SystemShape,
};
pub use primary::{
    minimal_primes_zero_dimensional, primary_decomposition_zero_dimensional, PrimaryComponent,
    PrimaryDecomposition, PrimaryError, PrimaryOptions, PrimaryRoute,
};
pub use probabilistic::{
    randomized_output_check, OutputCheckOutcome, OutputCheckReport, ProbabilisticBasis,
    ProbabilisticGuarantee, ProbabilisticRoute, SeedSource,
};
pub use radical::{
    is_radical_zero_dimensional, radical_zero_dimensional, RadicalError, RadicalOptions,
};
pub use resource_policy::{parse_memory_size, ExhaustedResource, ResourcePolicy};
pub use s_polynomial::s_polynomial;
pub use shape_certificate::{shape_position_hypotheses, HypothesisGap, PurePower, ShapeHypotheses};
pub use sigf4::{
    capture as signature_capture,
    dispatch::{
        f4_signature, f4_signature_reported, signature_route, Cascade, DispatchFeatures,
        ShippingReason, SignatureDispatch, SignatureRoute, SIGNATURE_BILINEAR_SHARE,
        SIGNATURE_CROSSOVER_TERMS, SIGNATURE_CROSSOVER_VARIABLES, SIGNATURE_CROSSOVER_WIDE_WORKERS,
        SIGNATURE_CROSSOVER_WORKERS, SIGNATURE_MAX_DEGREE_SPREAD, SIGNATURE_MIN_VARIABLES,
        SIGNATURE_SMALL_TEAM, SIGNATURE_SMALL_TEAM_TERMS, SIGNATURE_SMALL_TEAM_VARIABLES,
        SIGNATURE_SPARSE_DENSITY, SIGNATURE_SPARSE_MIN_DEGREE,
    },
    sig_f4_checkpointed, sig_f4_monte_carlo, sig_f4_observed, sig_f4_resumable,
    sketch::{SketchState, SketchStatistics, SketchZeros},
    SigF4Checkpoint, SigF4Error, SigF4Options, SigF4ResumableError, SigF4Resumed, SigF4Statistics,
    SignatureAttempt, SignatureBatch, SignatureBatchObserver, SignatureStages, SignatureTuning,
};
pub use solve::solve;
pub use solve_zero_dimensional::{
    solve_from_lex_basis, solve_one, solve_one_controlled, solve_one_reported,
    solve_one_with_options, solve_one_with_outcome, solve_zero_dimensional,
    solve_zero_dimensional_with_options, PointProbe, ProbeRecord, RootExtraction, SolveError,
    SolveOptions, SolveOutcome, SolveStages, SolveStatistics, SolveStrategy,
};
pub use specialization_certificate::{
    check as check_specialization_certificate, produce as produce_specialization_certificate,
    Certificate as SpecializationCertificate, CertificateError as SpecializationCertificateError,
    Report as SpecializationReport,
};
pub use step_checkpoint::{
    StepCheckpointIdentity, StepCheckpointSchedule, STEP_CHECKPOINT_FORMAT_VERSION,
};
pub use syzygy::{lift, submodule_contains, syzygies, SyzygyError};

#[cfg(test)]
mod tests {
    mod core;

    use rand::{prelude::StdRng, SeedableRng};

    use crate::{
        fields::{
            Bls12_377Fq, Bls12_381Fq, Bls12_381Fr, Bn254Fr, Gf256, PallasFr, Secp256k1Fq, Zp2,
            Zp2147483647,
        },
        grobner::{
            benchmark_systems::{cyclic, planted},
            buchberger, f4, fglm_to_lex, is_grobner_basis, solve_one,
        },
        FiniteField, KnownOrder, MonomialOrder, One, Zero,
    };

    /// The Gröbner stack runs over a coefficient type bounded only by `FiniteField`, with no field
    /// cardinality available at all.
    ///
    /// This is what lets a field wider than a `u128` be a coefficient: the algorithms never ask
    /// for an order, so nothing requires one of them. A `KnownOrder` bound reaching `f4`,
    /// `buchberger` or `fglm_to_lex` fails this at compile time, which is the point of the test —
    /// the assertions below are a sanity check on top of it.
    fn without_cardinality<const N: usize, F: FiniteField>() {
        let grevlex = MonomialOrder::GradedReverseLexicographic;
        let system = cyclic::<N, F>();

        let reference = buchberger(&system, grevlex);
        assert!(is_grobner_basis(&reference, grevlex));

        let basis = f4(&system, grevlex).expect("within the default budgets");
        assert!(is_grobner_basis(&basis, grevlex));

        let lex = fglm_to_lex(&basis, grevlex).expect("cyclic is zero-dimensional");
        assert!(is_grobner_basis(&lex, MonomialOrder::Lexicographic));
    }

    /// F4, Buchberger and FGLM compile and agree without a `KnownOrder` bound.
    #[test]
    fn test_the_grobner_stack_needs_no_field_cardinality() {
        without_cardinality::<3, Zp2147483647>();
    }

    /// The whole pipeline over a wide field: F4, FGLM, and a verified solution.
    ///
    /// Not a smoke test. The planted point is checked against the original system by direct
    /// evaluation, every basis is checked against Buchberger's criterion, the lex basis reached
    /// through FGLM is compared against the one F4 computes directly in lex, and the point the
    /// solver returns is re-evaluated against the original system rather than against the basis
    /// it was derived from.
    ///
    /// Generic over the field so the target fields run the same body and cannot drift.
    fn the_whole_pipeline_over<F: KnownOrder>(seed: u64, decimals: [&str; 3]) {
        let grevlex = MonomialOrder::GradedReverseLexicographic;
        let lex = MonomialOrder::Lexicographic;

        // Coordinates that are not small, so a truncated or mis-reduced coefficient would show.
        let point: Vec<F> = decimals
            .iter()
            .map(|d| F::from_str(d).expect("valid decimal"))
            .collect();
        let system = planted::<3, F>(&point);

        let mut assignment = [F::zero(); 3];
        assignment.copy_from_slice(&point);
        for polynomial in &system {
            assert!(
                polynomial.eval(&assignment).is_zero(),
                "the planted point must satisfy {polynomial}"
            );
        }

        let source = f4(&system, grevlex).expect("within the default budgets");
        assert!(is_grobner_basis(&source, grevlex));
        assert_eq!(source, buchberger(&system, grevlex));

        let converted = fglm_to_lex(&source, grevlex).expect("the system is zero-dimensional");
        assert!(is_grobner_basis(&converted, lex));

        // The two routes to lex must agree exactly, both being reduced bases of one ideal.
        let direct = f4(&system, lex).expect("within the default budgets");
        assert_eq!(converted, direct);

        // Root finding is where the field order becomes an exponent, so this is also the check
        // that the limb exponents are right: a truncated order would find no roots at all.
        let mut rng = StdRng::seed_from_u64(seed);
        let solution = solve_one(&system, &mut rng)
            .expect("the system is zero-dimensional")
            .expect("a planted point is a base-field solution");
        for polynomial in &system {
            assert!(
                polynomial.eval(&solution).is_zero(),
                "the returned point must satisfy {polynomial}"
            );
        }
    }

    /// The whole pipeline in characteristic two, which nothing exercised before #218.
    ///
    /// The arithmetic over `BinaryFieldElement` and over `PrimeFieldElement32<2>` is tested and
    /// optimized, but `grep -rl "BinaryFieldElement" src/grobner/ src/linalg/` was empty: F4,
    /// FGLM and `solve_one` over an even-characteristic field had never been run. The stack is
    /// generic over `FiniteField` and ought to work; this is the test that says whether it does.
    ///
    /// Two things make characteristic two different, and both are about `planted` rather than
    /// about the solver. Squaring is a *bijection*, so `legendre_symbol` reports every element a
    /// square and `sqrt` is `x^(q/2)` rather than Tonelli-Shanks. And `x^2 + y^2 = (x + y)^2`
    /// here, so `planted`'s first generator per pair is a **perfect square** and the ideal it
    /// generates is **not radical** — see the deliberate check below. The pipeline is therefore
    /// being asked to recover a point from a nonradical ideal, which is a harder case than the
    /// odd-characteristic twin above faces, not an equivalent one.
    fn the_whole_pipeline_in_characteristic_two<F: KnownOrder>(seed: u64, point: &[F; 3]) {
        let grevlex = MonomialOrder::GradedReverseLexicographic;
        let lex = MonomialOrder::Lexicographic;

        assert_eq!(
            F::characteristic_u128(),
            Some(2),
            "this body is about characteristic two specifically"
        );

        let system = planted::<3, F>(point);

        for polynomial in &system {
            assert!(
                polynomial.eval(point).is_zero(),
                "the planted point must satisfy {polynomial}"
            );
        }

        let source = f4(&system, grevlex).expect("within the default budgets");
        assert!(is_grobner_basis(&source, grevlex));
        assert_eq!(source, buchberger(&system, grevlex));

        let converted = fglm_to_lex(&source, grevlex).expect("the system is zero-dimensional");
        assert!(is_grobner_basis(&converted, lex));

        // Both routes to lex must agree exactly, being reduced bases of one ideal.
        let direct = f4(&system, lex).expect("within the default budgets");
        assert_eq!(converted, direct);

        let mut rng = StdRng::seed_from_u64(seed);
        let solution = solve_one(&system, &mut rng)
            .expect("the system is zero-dimensional")
            .expect("a planted point is a base-field solution");
        for polynomial in &system {
            assert!(
                polynomial.eval(&solution).is_zero(),
                "the returned point must satisfy {polynomial}"
            );
        }
    }

    /// Over GF(2) itself, where `PrimeFieldElement32<2>` keeps the wide-remainder path.
    ///
    /// `2^32` is not invertible modulo an even number, so this is the one declared modulus that
    /// does not reach Montgomery form. The planted point can only have coordinates in {0, 1},
    /// which is why the "coordinates that are not small" precaution of the wide-field twin has no
    /// analogue here: there is nothing to truncate.
    #[test]
    fn test_the_whole_pipeline_over_gf2() {
        let point = [Zp2::one(), Zp2::zero(), Zp2::one()];
        the_whole_pipeline_in_characteristic_two::<Zp2>(4, &point);
    }

    /// Over GF(2^8) under the AES modulus, where multiplication is `PCLMULQDQ` and Barrett.
    #[test]
    fn test_the_whole_pipeline_over_gf256() {
        let point = [Gf256::new(0x57), Gf256::new(0x83), Gf256::new(0xc1)];
        the_whole_pipeline_in_characteristic_two::<Gf256>(5, &point);
    }

    /// `planted` generates a nonradical ideal in characteristic two, and that is why.
    ///
    /// Recorded as its own test because the pipeline test above depends on it and because it is a
    /// property of the *generator*, not of the field support: `x^2 + y^2 - (a^2 + b^2)` is
    /// `((x + y) - (a + b))^2` once the cross terms vanish. A reader who assumed `planted` behaves
    /// the same in every characteristic would mis-read every characteristic-two measurement taken
    /// with it, so the degeneracy is asserted rather than described.
    #[test]
    fn test_planted_degenerates_to_a_square_in_characteristic_two() {
        use crate::{Monomial, MultivariatePolynomial};

        let (a, b) = (Gf256::new(0x57), Gf256::new(0x83));
        let point = [a, b, Gf256::new(0xc1)];
        let system = planted::<3, Gf256>(&point);

        // (x0 + x1) + (a + b), squared. Addition is its own inverse here, so no signs appear.
        let sum: MultivariatePolynomial<3, Gf256> = MultivariatePolynomial::new(&[
            (Monomial::new(&[1, 0, 0]), Gf256::one()),
            (Monomial::new(&[0, 1, 0]), Gf256::one()),
            (Monomial::one(), a + b),
        ]);
        assert_eq!(
            system[0],
            sum.clone() * sum,
            "in characteristic two planted's first generator is a perfect square"
        );

        // The same polynomial over an odd-characteristic field is *not* a square, which is what
        // makes this a fact about the characteristic rather than about `planted`'s shape.
        let odd = planted::<3, Zp2147483647>(&[
            Zp2147483647::new(87),
            Zp2147483647::new(131),
            Zp2147483647::new(193),
        ]);
        let odd_sum: MultivariatePolynomial<3, Zp2147483647> = MultivariatePolynomial::new(&[
            (Monomial::new(&[1, 0, 0]), Zp2147483647::one()),
            (Monomial::new(&[0, 1, 0]), Zp2147483647::one()),
            (
                Monomial::one(),
                Zp2147483647::new(87) + Zp2147483647::new(131),
            ),
        ]);
        assert_ne!(odd[0], odd_sum.clone() * odd_sum);
    }

    /// The milestone's demonstration over BN254's 254-bit scalar field.
    #[test]
    fn test_the_whole_pipeline_over_bn254_fr() {
        the_whole_pipeline_over::<Bn254Fr>(
            1,
            ["7", "11", "98765432109876543210987654321098765432"],
        );
    }

    /// The same, over BLS12-381's 255-bit scalar field, whose modulus differs in every limb.
    #[test]
    fn test_the_whole_pipeline_over_bls12_381_fr() {
        the_whole_pipeline_over::<Bls12_381Fr>(
            2,
            [
                "3",
                "5",
                "52435875175126190479447740508185965837690552500527637822603658699938581184512",
            ],
        );
    }

    /// The same over Pallas' scalar field, the first declared modulus with a zero interior limb
    /// (#1369): nothing above the field layer may assume the two original moduli.
    #[test]
    fn test_the_whole_pipeline_over_pallas_fr() {
        the_whole_pipeline_over::<PallasFr>(
            3,
            [
                "2",
                "13",
                "28948022309329048855892746252171976963363056481941647379679742748393362948096",
            ],
        );
    }

    /// The same over secp256k1's base field, whose modulus fills all 256 bits.
    #[test]
    fn test_the_whole_pipeline_over_secp256k1_fq() {
        the_whole_pipeline_over::<Secp256k1Fq>(
            4,
            [
                "17",
                "115792089237316195423570985008687907853269984665640564039457584007908834671662",
                "98765432109876543210987654321098765432109876543210",
            ],
        );
    }

    /// The same over the 6-limb base fields (#1369), with `p - 1` as one coordinate of each.
    #[test]
    fn test_the_whole_pipeline_over_the_6_limb_fields() {
        the_whole_pipeline_over::<Bls12_381Fq>(
            5,
            ["7", "98765432109876543210987654321098765432", "4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559786"],
        );
        the_whole_pipeline_over::<Bls12_377Fq>(
            6,
            ["3", "98765432109876543210987654321098765432", "258664426012969094010652733694893533536393512754914660539884262666720468348340822774968888139573360124440321458176"],
        );
    }

    /// A system with no base-field point is reported as no solution, not as an error.
    ///
    /// The non-square is found by testing rather than assumed, since whether a given small
    /// integer is a square differs between the two target fields.
    #[test]
    fn test_a_system_without_a_base_field_point_returns_none_over_bn254_fr() {
        use crate::{Monomial, MultivariatePolynomial};

        let mut rng = StdRng::seed_from_u64(3);

        let mut non_square = None;
        for candidate in 2u64..60 {
            let n = Bn254Fr::new(candidate);
            let system: Vec<MultivariatePolynomial<1, Bn254Fr>> =
                vec![MultivariatePolynomial::new(&[
                    (Monomial::new(&[2]), Bn254Fr::one()),
                    (Monomial::one(), -n),
                ])];
            if let Ok(None) = solve_one(&system, &mut rng) {
                non_square = Some(candidate);
                break;
            }
        }

        let candidate = non_square.expect("some small integer is a non-square modulo p");

        // The companion check: a square *is* solvable, so the `None` above is about this value
        // rather than about the solver failing on every quadratic over a wide field.
        let c = Bn254Fr::new(candidate);
        let square: Vec<MultivariatePolynomial<1, Bn254Fr>> = vec![MultivariatePolynomial::new(&[
            (Monomial::new(&[2]), Bn254Fr::one()),
            (Monomial::one(), -(c * c)),
        ])];
        let [root] = solve_one(&square, &mut rng)
            .expect("solvable")
            .expect("x^2 = c^2 has a base-field root");
        // Either sign is a correct answer, so check by squaring rather than by which came back.
        assert_eq!(root * root, c * c);
    }
}
