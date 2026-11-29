use std::time::Duration;

use super::{f4_resumable, CheckpointError, F4Checkpoint, ResumableError};
use crate::{
    fields::{Gf13Pow4, Zp13, Zp2147483647},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura},
        f4::{F4Error, F4Options, F4Statistics, HilbertSelection, MonteCarloZeros},
        pairs::PairCriteria,
    },
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

type F = Zp2147483647;
type Basis<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

const ORDERS: [MonomialOrder; 2] = [
    MonomialOrder::GradedReverseLexicographic,
    MonomialOrder::Lexicographic,
];

const CRITERIA: [PairCriteria; 2] = [PairCriteria::PRODUCT_ONLY, PairCriteria::ALL];

fn with_criteria(criteria: PairCriteria) -> F4Options {
    F4Options {
        criteria,
        ..F4Options::default()
    }
}

/// The uninterrupted run, through the same entry point.
fn complete<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    order: MonomialOrder,
    options: &F4Options,
    resume: Option<&F4Checkpoint<N, K>>,
) -> (Basis<N, K>, F4Statistics) {
    let (result, statistics) = f4_resumable(system, order, options, resume);
    match result {
        Ok(basis) => (basis, statistics),
        Err(error) => panic!("expected a basis, got {error:?}"),
    }
}

/// A stopped run's checkpoint, sent through the byte format and checked to come back equal.
fn stopped<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    order: MonomialOrder,
    options: &F4Options,
    resume: Option<&F4Checkpoint<N, K>>,
) -> (F4Error, F4Checkpoint<N, K>) {
    match f4_resumable(system, order, options, resume).0 {
        Err(ResumableError::Stopped { error, checkpoint }) => {
            let bytes = checkpoint.to_bytes();
            let read = F4Checkpoint::from_bytes(&bytes).expect("a written checkpoint reads back");
            assert_eq!(read, *checkpoint, "the byte format round-trips");
            (error, read)
        }
        other => panic!("expected a resumable stop, got {other:?}"),
    }
}

/// The counters a resumed run must reproduce when it stopped at a batch boundary.
fn trajectory(statistics: &F4Statistics) -> impl PartialEq + std::fmt::Debug {
    (
        statistics.batches,
        statistics.step_degrees.clone(),
        statistics.pairs_considered,
        statistics.pairs_reduced,
        statistics.elements_added,
        statistics.criteria,
        statistics.row_operations,
        statistics.zero_rows,
        statistics.reducer_rows,
    )
}

/// Every batch boundary, one stop each: same basis and same trajectory as the uninterrupted run.
fn check_every_boundary<const N: usize>(system: &[MultivariatePolynomial<N, F>]) {
    for order in ORDERS {
        for criteria in CRITERIA {
            let options = with_criteria(criteria);
            let (expected, full) = complete(system, order, &options, None);
            assert_eq!(expected, crate::grobner::f4(system, order).unwrap());
            assert!(full.batches > 1, "the system has boundaries to stop at");
            for limit in 0..full.batches {
                let short = F4Options {
                    max_batches: Some(limit),
                    ..options.clone()
                };
                let (error, checkpoint) = stopped(system, order, &short, None);
                assert_eq!(error, F4Error::TooManyBatches { limit });
                assert_eq!(checkpoint.counters().batches, limit);
                let (basis, resumed) = complete(system, order, &options, Some(&checkpoint));
                assert_eq!(basis, expected, "{order:?} {criteria:?} stopped at {limit}");
                assert_eq!(trajectory(&resumed), trajectory(&full));
            }
        }
    }
}

#[test]
fn test_a_stop_at_every_batch_boundary_resumes_to_the_uninterrupted_run() {
    check_every_boundary(&katsura::<4, F>());
    check_every_boundary(&cyclic::<4, F>());
    check_every_boundary(&eco::<5, F>());
}

#[test]
fn test_a_chain_of_one_batch_calls_reaches_the_uninterrupted_run() {
    let system = katsura::<5, F>();
    for order in ORDERS {
        let (expected, full) = complete(&system, order, &F4Options::default(), None);
        let mut checkpoint: Option<F4Checkpoint<5, F>> = None;
        let mut calls = 0;
        let basis = loop {
            let options = F4Options {
                max_batches: Some(calls + 1),
                ..F4Options::default()
            };
            calls += 1;
            match f4_resumable(&system, order, &options, checkpoint.as_ref()).0 {
                Ok(basis) => break basis,
                Err(ResumableError::Stopped {
                    checkpoint: next, ..
                }) => {
                    assert_eq!(next.counters().batches, calls, "one batch per call");
                    checkpoint = Some(*next);
                }
                Err(other) => panic!("{other:?}"),
            }
        };
        assert_eq!(basis, expected);
        assert_eq!(
            calls, full.batches,
            "the call whose limit is the total finishes"
        );
    }
}

/// A zero budget stops every call after its first batch, or in interreduction once no pairs are
/// left. Each resumed call still makes progress, so the chain ends; the last call has no budget.
#[test]
fn test_a_time_stop_resumes_and_every_resumed_call_makes_progress() {
    let system = cyclic::<5, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (expected, full) = complete(&system, order, &F4Options::default(), None);
    let zero = F4Options {
        max_wall_time: Some(Duration::ZERO),
        ..F4Options::default()
    };
    let mut checkpoint: Option<F4Checkpoint<5, F>> = None;
    let mut batch_stops = 0;
    loop {
        let (error, next) = stopped(&system, order, &zero, checkpoint.as_ref());
        match error {
            F4Error::TimeBudgetExceeded { .. } => {
                batch_stops += 1;
                assert_eq!(next.counters().batches, batch_stops);
                checkpoint = Some(next);
            }
            F4Error::InterreductionTimeBudgetExceeded { .. } => {
                assert_eq!(
                    next.pending_pairs(),
                    0,
                    "interreduction follows the last pair"
                );
                checkpoint = Some(next);
                break;
            }
            other => panic!("{other:?}"),
        }
    }
    assert_eq!(batch_stops + 1, full.batches);
    let (basis, resumed) = complete(&system, order, &F4Options::default(), checkpoint.as_ref());
    assert_eq!(basis, expected);
    assert_eq!(trajectory(&resumed), trajectory(&full));
}

/// A basis-size stop interrupts a batch's appends; the resumed run redoes that batch.
#[test]
fn test_a_basis_size_stop_mid_batch_resumes_to_the_same_basis() {
    let system = katsura::<4, F>();
    for order in ORDERS {
        for criteria in CRITERIA {
            let options = with_criteria(criteria);
            let (expected, full) = complete(&system, order, &options, None);
            for extra in [1, 2, 5] {
                let limit = system.len() + extra;
                if full.peak_basis_elements <= limit {
                    continue;
                }
                let short = F4Options {
                    max_basis_elements: Some(limit),
                    ..options.clone()
                };
                let (error, checkpoint) = stopped(&system, order, &short, None);
                assert!(matches!(error, F4Error::TooManyBasisElements { .. }));
                assert_eq!(checkpoint.basis_len(), limit + 1);
                let (basis, _) = complete(&system, order, &options, Some(&checkpoint));
                assert_eq!(basis, expected, "{order:?} {criteria:?} limit {limit}");
            }
        }
    }
}

#[test]
fn test_coefficients_round_trip_over_an_extension_field() {
    let system = katsura::<3, Gf13Pow4>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (expected, _) = complete(&system, order, &F4Options::default(), None);
    let short = F4Options {
        max_batches: Some(1),
        ..F4Options::default()
    };
    let (_, checkpoint) = stopped(&system, order, &short, None);
    let (basis, _) = complete(&system, order, &F4Options::default(), Some(&checkpoint));
    assert_eq!(basis, expected);
}

fn one_batch_checkpoint() -> (Vec<MultivariatePolynomial<4, F>>, F4Checkpoint<4, F>) {
    let system = katsura::<4, F>();
    let short = F4Options {
        max_batches: Some(1),
        ..F4Options::default()
    };
    let (_, checkpoint) = stopped(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        &short,
        None,
    );
    (system, checkpoint)
}

fn refusal<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    order: MonomialOrder,
    options: &F4Options,
    checkpoint: &F4Checkpoint<N, K>,
) -> CheckpointError {
    match f4_resumable(system, order, options, Some(checkpoint)).0 {
        Err(ResumableError::Resume(error)) => error,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

#[test]
fn test_resume_refuses_another_computation() {
    let (system, checkpoint) = one_batch_checkpoint();
    let grevlex = MonomialOrder::GradedReverseLexicographic;
    let options = F4Options::default();

    let mut other = system.clone();
    other[0] = other[0].clone() + MultivariatePolynomial::one();
    assert!(matches!(
        refusal(&other, grevlex, &options, &checkpoint),
        CheckpointError::Mismatch {
            what: "input digest",
            ..
        }
    ));
    assert!(matches!(
        refusal(&system, MonomialOrder::Lexicographic, &options, &checkpoint),
        CheckpointError::Mismatch {
            what: "monomial order",
            ..
        }
    ));
    assert!(matches!(
        refusal(
            &system,
            grevlex,
            &with_criteria(PairCriteria::PRODUCT_ONLY),
            &checkpoint
        ),
        CheckpointError::Mismatch {
            what: "pair configuration",
            ..
        }
    ));

    // Limits are not part of the identity: raising one is what resuming is for.
    let raised = F4Options {
        max_batches: Some(1_000),
        max_wall_time: Some(Duration::from_secs(60)),
        max_basis_elements: Some(1_000),
        ..options
    };
    assert!(f4_resumable(&system, grevlex, &raised, Some(&checkpoint))
        .0
        .is_ok());
}

#[test]
fn test_resume_refuses_another_build() {
    let (system, mut checkpoint) = one_batch_checkpoint();
    checkpoint.identity.crate_version = "0.0.0-other".into();
    assert!(matches!(
        refusal(
            &system,
            MonomialOrder::GradedReverseLexicographic,
            &F4Options::default(),
            &checkpoint
        ),
        CheckpointError::Mismatch {
            what: "crate version",
            ..
        }
    ));
}

#[test]
fn test_a_torn_or_corrupted_file_is_refused() {
    let (_, checkpoint) = one_batch_checkpoint();
    let bytes = checkpoint.to_bytes();
    for cut in [0, 7, 12, bytes.len() / 2, bytes.len() - 1] {
        assert!(
            matches!(
                F4Checkpoint::<4, F>::from_bytes(&bytes[..cut]),
                Err(CheckpointError::Malformed { .. })
            ),
            "truncated at {cut}"
        );
    }
    for at in [20, bytes.len() / 2, bytes.len() - 40] {
        let mut flipped = bytes.clone();
        flipped[at] ^= 0x10;
        assert!(
            matches!(
                F4Checkpoint::<4, F>::from_bytes(&flipped),
                Err(CheckpointError::Malformed { .. })
            ),
            "flipped at {at}"
        );
    }
    let mut versioned = bytes.clone();
    versioned[8] = versioned[8].wrapping_add(1);
    assert_eq!(
        F4Checkpoint::<4, F>::from_bytes(&versioned),
        Err(CheckpointError::Version {
            found: super::CHECKPOINT_FORMAT_VERSION + 1,
            expected: super::CHECKPOINT_FORMAT_VERSION,
        })
    );
}

#[test]
fn test_a_file_for_another_field_or_ring_is_refused_before_parsing() {
    let (_, checkpoint) = one_batch_checkpoint();
    let bytes = checkpoint.to_bytes();
    assert!(matches!(
        F4Checkpoint::<4, Zp13>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch { what: "field", .. })
    ));
    assert!(matches!(
        F4Checkpoint::<5, F>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch {
            what: "variables",
            ..
        })
    ));
}

#[test]
fn test_stateful_selection_is_refused() {
    let system = katsura::<4, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    for options in [
        F4Options {
            hilbert: HilbertSelection::Deferred { slack: 0 },
            ..F4Options::default()
        },
        F4Options {
            monte_carlo: Some(MonteCarloZeros::new(7)),
            ..F4Options::default()
        },
    ] {
        assert!(matches!(
            f4_resumable(&system, order, &options, None).0,
            Err(ResumableError::Resume(CheckpointError::Unsupported { .. }))
        ));
    }
}

#[test]
fn test_an_atomic_write_replaces_the_file_and_leaves_no_temporary() {
    let directory = std::env::temp_dir().join(format!(
        "zeebra-checkpoint-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("run.zbck");
    std::fs::write(&path, b"an older checkpoint").unwrap();

    let (system, checkpoint) = one_batch_checkpoint();
    checkpoint.write_atomic(&path).unwrap();
    let read = F4Checkpoint::<4, F>::read(&path).unwrap();
    assert_eq!(read, checkpoint);
    let names: Vec<_> = std::fs::read_dir(&directory)
        .unwrap()
        .map(|entry| entry.unwrap().file_name())
        .collect();
    assert_eq!(names, vec![std::ffi::OsString::from("run.zbck")]);

    let (basis, _) = complete(
        &system,
        MonomialOrder::GradedReverseLexicographic,
        &F4Options::default(),
        Some(&read),
    );
    assert_eq!(
        basis,
        crate::grobner::f4(&system, MonomialOrder::GradedReverseLexicographic).unwrap()
    );
    assert!(matches!(
        F4Checkpoint::<4, F>::read(&directory.join("missing")),
        Err(CheckpointError::Io(_))
    ));
    std::fs::remove_dir_all(&directory).unwrap();
}
