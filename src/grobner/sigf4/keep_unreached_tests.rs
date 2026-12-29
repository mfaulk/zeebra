//! #1918: a batch the parallel cascade gives up at a promotion keeps the rows no promotion
//! reaches, and the redo reduces only the others. Every batch's rows, every outcome counter and
//! the basis must be the redo-everything path's, at any team and in every row form.

use super::{
    sig_f4_reported,
    tests::{chandrasekhar_h, dense_quadratics},
    SigF4Options, SigF4Statistics, SignatureTuning,
};
use crate::{
    fields::{BabyBear, KoalaBear, Mersenne31, PrimeFieldElement64, Zp32003},
    grobner::benchmark_systems::{bilinear, eco, katsura, noon, BilinearSpec},
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The kept cascade with the ranked cascade off, so a batch with a promoted element is given
/// up; `check` has the redo also reduce each kept row and compare it with the cascade's.
fn with(options: &SigF4Options, workers: usize, keep: bool, check: bool) -> SigF4Options {
    SigF4Options {
        tuning: SignatureTuning {
            keep_unreached: keep,
            ranked_cascade: false,
            check_signatures: check,
            allow_graded_lex: true,
            // #1140's stop is timed, so it may end two runs apart.
            lead_ideal_stop: false,
            ..options.tuning
        },
        workers,
        // At one worker the cascade runs on the calling thread, so the switch is read there too.
        parallel_cascade: true,
        ..options.clone()
    }
}

fn outcomes(s: &SigF4Statistics) -> [usize; 14] {
    [
        s.batches,
        s.targets,
        s.reducer_rows,
        s.reductions_to_zero,
        s.zero_rows,
        s.singular_rows,
        s.rows_adding_no_rank,
        s.syzygy_signatures,
        s.promoted_reducers,
        s.elements_added,
        s.signature_basis_elements,
        s.signature_basis_terms,
        s.reduced_basis_elements,
        s.interreduction_columns,
    ]
}

/// What a run kept: rows kept from abandoned batches, and rows those batches redid.
#[derive(Default, Clone, Copy, Debug)]
struct Kept {
    rows: usize,
    redone: usize,
}

impl std::ops::AddAssign for Kept {
    fn add_assign(&mut self, other: Self) {
        self.rows += other.rows;
        self.redone += other.redone;
    }
}

/// The switch on against off at `workers`: the same basis, pairs, batches (each row, in order,
/// with its kind) and outcome counters, and the same batches given up.
fn keeps_the_redo<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    workers: usize,
) -> Kept {
    let run = |keep, check| {
        let (basis, statistics) =
            sig_f4_reported(system, order, &with(options, workers, keep, check));
        (basis.expect("the engine finishes"), statistics)
    };
    let (redo_basis, redo) = run(false, false);
    let label = format!("{order:?} w={workers}");
    for check in [false, true] {
        let (basis, kept) = run(true, check);
        let label = format!("{label} check={check}");
        assert_eq!(basis, redo_basis, "{label}: basis");
        assert_eq!(kept.pair_trace, redo.pair_trace, "{label}: pairs");
        assert_eq!(kept.batch_trace, redo.batch_trace, "{label}: batches");
        assert_eq!(outcomes(&kept), outcomes(&redo), "{label}: outcomes");
        assert_eq!(
            kept.claim_promotion_fallbacks, redo.claim_promotion_fallbacks,
            "{label}: batches given up"
        );
        assert_eq!(redo.claim_unreached_kept, 0, "{label}: the switch was off");
        if redo.claim_promotion_fallbacks == 0 {
            assert_eq!(
                kept.claim_unreached_kept, 0,
                "{label}: no batch was given up"
            );
        }
        if check {
            continue;
        }
        if kept.claim_unreached_kept > 0 {
            assert!(
                kept.claim_discarded_products < redo.claim_discarded_products,
                "{label}: a kept row's products are not discarded"
            );
            assert!(
                kept.claim_unreached_redone
                    < kept.claim_unreached_kept + kept.claim_unreached_redone,
                "{label}: some target is kept"
            );
        }
    }
    let (_, kept) = run(true, false);
    Kept {
        rows: kept.claim_unreached_kept,
        redone: kept.claim_unreached_redone,
    }
}

fn bilinear_rows<const N: usize, F: FiniteField>(
    x_variables: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    bilinear::<N, F>(&BilinearSpec {
        x_variables,
        equations: N,
        affine: true,
        support_per_mille: 1000,
        perturbation: 0,
        planted: true,
        seed,
    })
    .generators
}

fn forced(band_cascade: bool, small: bool) -> SigF4Options {
    SigF4Options {
        tuning: SignatureTuning {
            prime31_lane_min_reuse: 0,
            prime64_lane_min_reuse: 0,
            small_prime_lane_min_reuse: 0,
            band_min_sparse_percent: 0,
            band_cascade,
            ..SignatureTuning::default()
        },
        lane_min_entries: 0,
        small_prime_lane: small,
        ..SigF4Options::default()
    }
}

fn family<F: FiniteField>(options: &SigF4Options, workers: &[usize]) -> Kept {
    let mut kept = Kept::default();
    for &w in workers {
        kept += keeps_the_redo(&bilinear_rows::<6, F>(3, 1), GREVLEX, options, w);
        kept += keeps_the_redo(&bilinear_rows::<6, F>(3, 2156), GREVLEX, options, w);
        kept += keeps_the_redo(&bilinear_rows::<8, F>(4, 1), GREVLEX, options, w);
        kept += keeps_the_redo(&eco::<8, F>(), GREVLEX, options, w);
        kept += keeps_the_redo(&katsura::<7, F>(), GREVLEX, options, w);
        kept += keeps_the_redo(&chandrasekhar_h::<6, F>(), GREVLEX, options, w);
        kept += keeps_the_redo(&dense_quadratics::<6, F>(1), GREVLEX, options, w);
        kept += keeps_the_redo(&noon::<5, F>(), GREVLEX, options, w);
    }
    kept
}

/// Bilinear rows and the standard signature systems at BabyBear, at 1, 2, 4 and 8 workers,
/// under the default thresholds: some row is kept and some row is still redone.
#[test]
fn test_kept_unreached_rows_match_the_full_redo_at_babybear() {
    let kept = family::<BabyBear>(&SigF4Options::default(), &[1, 2, 4, 8]);
    assert!(kept.rows > 0, "some row was kept: {kept:?}");
    assert!(kept.redone > 0, "some row was redone: {kept:?}");
}

/// Forced into the 31-bit lane, alone and with the cascade's band, at two more 31-bit primes.
#[test]
fn test_kept_unreached_rows_match_the_full_redo_in_the_31_bit_lane() {
    for band_cascade in [false, true] {
        let options = forced(band_cascade, false);
        assert!(family::<Mersenne31>(&options, &[1, 8]).rows > 0);
        assert!(family::<KoalaBear>(&options, &[2, 4]).rows > 0);
    }
}

/// In the small-prime lane, and in field rows at the 64-bit Goldilocks prime.
#[test]
fn test_kept_unreached_rows_match_the_full_redo_in_small_and_wide_fields() {
    assert!(family::<Zp32003>(&forced(false, true), &[1, 8]).rows > 0);
    assert!(family::<Goldilocks>(&SigF4Options::default(), &[2, 8]).rows > 0);
}

/// Under graded lex, where the serial pass promotes most (#961).
#[test]
fn test_kept_unreached_rows_match_the_full_redo_under_graded_lex() {
    let lex = MonomialOrder::GradedLexicographic;
    let mut kept = Kept::default();
    for workers in [1, 2, 8] {
        kept += keeps_the_redo(
            &katsura::<6, Zp32003>(),
            lex,
            &SigF4Options::default(),
            workers,
        );
        kept += keeps_the_redo(&eco::<7, Mersenne31>(), lex, &forced(true, false), workers);
    }
    assert!(kept.rows > 0, "{kept:?}");
}

/// The switch is off by default and at the baseline until a pinned read moves it.
#[test]
fn test_keep_unreached_default() {
    assert!(!SignatureTuning::default().keep_unreached);
    assert!(
        !crate::grobner::F4Options::baseline()
            .signature
            .keep_unreached
    );
}
