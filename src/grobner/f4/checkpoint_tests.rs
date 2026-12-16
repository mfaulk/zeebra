use std::time::Duration;

use super::{f4_resumable, CheckpointError, F4Checkpoint, ResumableError};
use crate::{
    fields::{Gf13Pow4, Zp13, Zp2147483647},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura},
        f4::{
            F4Error, F4Limits, F4Options, F4Pairs, F4Statistics, F4Verification, HilbertSelection,
            MonteCarloZeros,
        },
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
        pairs: F4Pairs {
            criteria,
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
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
                    limits: F4Limits {
                        max_batches: Some(limit),
                        ..options.limits
                    },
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
        let (expected, full) = complete(&system, order, &F4Options::conventional(), None);
        let mut checkpoint: Option<F4Checkpoint<5, F>> = None;
        let mut calls = 0;
        let basis = loop {
            let options = F4Options {
                limits: F4Limits {
                    max_batches: Some(calls + 1),
                    ..F4Limits::default()
                },
                ..F4Options::conventional()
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
    let (expected, full) = complete(&system, order, &F4Options::conventional(), None);
    let zero = F4Options {
        limits: F4Limits {
            max_wall_time: Some(Duration::ZERO),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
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
    let (basis, resumed) = complete(
        &system,
        order,
        &F4Options::conventional(),
        checkpoint.as_ref(),
    );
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
                    limits: F4Limits {
                        max_basis_elements: Some(limit),
                        ..options.limits
                    },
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
    let (expected, _) = complete(&system, order, &F4Options::conventional(), None);
    let short = F4Options {
        limits: F4Limits {
            max_batches: Some(1),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    let (_, checkpoint) = stopped(&system, order, &short, None);
    let (basis, _) = complete(
        &system,
        order,
        &F4Options::conventional(),
        Some(&checkpoint),
    );
    assert_eq!(basis, expected);
}

fn one_batch_checkpoint() -> (Vec<MultivariatePolynomial<4, F>>, F4Checkpoint<4, F>) {
    let system = katsura::<4, F>();
    let short = F4Options {
        limits: F4Limits {
            max_batches: Some(1),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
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
    let options = F4Options::conventional();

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
        limits: F4Limits {
            max_batches: Some(1_000),
            max_wall_time: Some(Duration::from_secs(60)),
            max_basis_elements: Some(1_000),
            ..options.limits
        },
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
            &F4Options::conventional(),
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
            pairs: F4Pairs {
                hilbert: HilbertSelection::Deferred { slack: 0 },
                ..F4Pairs::default()
            },
            ..F4Options::conventional()
        },
        F4Options {
            verification: F4Verification {
                monte_carlo: Some(MonteCarloZeros::new(7)),
                ..F4Verification::default()
            },
            ..F4Options::conventional()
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
        &F4Options::conventional(),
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

// ---- Stage 3: periodic checkpoints and crash resume ---------------------------------------------

use std::path::{Path, PathBuf};

use super::{checkpointed_observed, f4_checkpointed, CheckpointSchedule};
use crate::grobner::{
    f4::{observer::BatchObserver, symbolic::MonicBasis},
    pairs::CriticalPair,
};

/// A fresh directory for one test, removed by the caller.
fn scratch(name: &str) -> PathBuf {
    let directory = std::env::temp_dir().join(format!(
        "zeebra-checkpoint-{name}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    ));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    directory
}

#[test]
fn test_atomic_write_leaves_existing_temporary_paths_alone() {
    let directory = scratch("existing-temp");
    let path = directory.join("basis");
    let occupied = directory.join(format!("basis.tmp-{}", std::process::id()));
    std::fs::write(&occupied, b"another writer").unwrap();

    super::write_bytes_atomic(&path, b"new checkpoint").unwrap();
    assert_eq!(std::fs::read(&path).unwrap(), b"new checkpoint");
    assert_eq!(std::fs::read(&occupied).unwrap(), b"another writer");

    // Force the rename to fail after a successful temporary write.
    std::fs::remove_file(&path).unwrap();
    std::fs::create_dir(&path).unwrap();
    assert!(super::write_bytes_atomic(&path, b"cannot replace directory").is_err());
    assert_eq!(std::fs::read(&occupied).unwrap(), b"another writer");
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 2);
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn test_concurrent_checkpoint_writes_publish_one_complete_payload() {
    let directory = scratch("concurrent");
    let path = directory.join("basis");
    let start = std::sync::Barrier::new(8);
    let payloads: Vec<_> = (1..=8u8).map(|i| vec![i; usize::from(i) * 4096]).collect();
    std::thread::scope(|scope| {
        for bytes in &payloads {
            scope.spawn(|| {
                start.wait();
                super::write_bytes_atomic(&path, bytes).unwrap();
            });
        }
    });
    assert!(payloads.contains(&std::fs::read(&path).unwrap()));
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 1);
    std::fs::remove_dir_all(directory).unwrap();
}

fn by_batches(path: &Path, every: usize) -> CheckpointSchedule {
    CheckpointSchedule {
        every: None,
        every_batches: Some(every),
        ..CheckpointSchedule::new(path)
    }
}

/// Before each batch is reduced, the checkpoint on disk, if there is one.
struct OnDisk<const N: usize> {
    path: PathBuf,
    seen: Vec<Option<F4Checkpoint<N, F>>>,
}

impl<const N: usize> BatchObserver<N, F> for OnDisk<N> {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {
        self.seen.push(F4Checkpoint::read(&self.path).ok());
    }
}

#[test]
fn test_the_default_schedule_is_time_based() {
    let schedule = CheckpointSchedule::new("run.zbck");
    assert_eq!(schedule.every, Some(CheckpointSchedule::DEFAULT_INTERVAL));
    assert_eq!(schedule.every_batches, None);
    assert_eq!(schedule.path, PathBuf::from("run.zbck"));
}

#[test]
fn test_periodic_checkpoints_land_on_schedule_and_each_resumes_exactly() {
    let system = katsura::<5, F>();
    for order in ORDERS {
        let options = F4Options::conventional();
        let (expected, full) = complete(&system, order, &options, None);
        assert!(full.batches > 4, "enough batches to see a schedule");
        for every in [1, 2, 3] {
            let directory = scratch(&format!("periodic-{every}"));
            let path = directory.join("run.zbck");
            let mut observer = OnDisk {
                path: path.clone(),
                seen: Vec::new(),
            };
            let (result, statistics) = checkpointed_observed(
                &system,
                order,
                &options,
                &by_batches(&path, every),
                &mut observer,
            );
            assert_eq!(result.unwrap(), expected);
            assert_eq!(trajectory(&statistics), trajectory(&full));
            assert!(!path.exists(), "a finished run removes its checkpoint");

            // Before batch b is reduced, the file holds the last multiple of `every` at or below b.
            assert_eq!(observer.seen.len(), full.batches);
            for (batch, on_disk) in observer.seen.iter().enumerate() {
                let written = batch / every * every;
                match on_disk {
                    None => assert_eq!(written, 0, "{order:?} every {every}: batch {batch}"),
                    Some(checkpoint) => {
                        assert_eq!(checkpoint.counters().batches, written);
                        let (basis, resumed) = complete(&system, order, &options, Some(checkpoint));
                        assert_eq!(basis, expected);
                        assert_eq!(trajectory(&resumed), trajectory(&full));
                    }
                }
            }
            std::fs::remove_dir_all(&directory).unwrap();
        }
    }
}

#[test]
fn test_a_zero_interval_writes_once_per_batch() {
    let system = cyclic::<4, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (expected, full) = complete(&system, order, &F4Options::conventional(), None);
    let directory = scratch("zero-interval");
    let path = directory.join("run.zbck");
    let schedule = CheckpointSchedule {
        every: Some(Duration::ZERO),
        ..CheckpointSchedule::new(&path)
    };
    let mut observer = OnDisk {
        path: path.clone(),
        seen: Vec::new(),
    };
    let (result, _) = checkpointed_observed(
        &system,
        order,
        &F4Options::conventional(),
        &schedule,
        &mut observer,
    );
    assert_eq!(result.unwrap(), expected);
    let written: Vec<Option<usize>> = observer
        .seen
        .iter()
        .map(|seen| {
            seen.as_ref()
                .map(|checkpoint| checkpoint.counters().batches)
        })
        .collect();
    let mut wanted = vec![None];
    wanted.extend((1..full.batches).map(Some));
    assert_eq!(written, wanted);
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_a_limit_stop_leaves_its_checkpoint_and_the_next_call_resumes_it() {
    let system = eco::<5, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (expected, full) = complete(&system, order, &F4Options::conventional(), None);
    let directory = scratch("limit-stop");
    let path = directory.join("run.zbck");
    let schedule = CheckpointSchedule {
        every: None,
        ..CheckpointSchedule::new(&path)
    };
    let short = F4Options {
        limits: F4Limits {
            max_batches: Some(2),
            ..F4Limits::default()
        },
        ..F4Options::conventional()
    };
    match f4_checkpointed(&system, order, &short, &schedule).0 {
        Err(ResumableError::Stopped { error, checkpoint }) => {
            assert_eq!(error, F4Error::TooManyBatches { limit: 2 });
            assert_eq!(F4Checkpoint::read(&path).unwrap(), *checkpoint);
        }
        other => panic!("expected a stop, got {other:?}"),
    }
    let (result, resumed) = f4_checkpointed(&system, order, &F4Options::conventional(), &schedule);
    assert_eq!(result.unwrap(), expected);
    assert_eq!(trajectory(&resumed), trajectory(&full));
    assert!(!path.exists());
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_a_file_for_another_computation_is_refused_and_kept() {
    let directory = scratch("another");
    let path = directory.join("run.zbck");
    let (_, checkpoint) = one_batch_checkpoint();
    checkpoint.write_atomic(&path).unwrap();
    let other = cyclic::<4, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let schedule = CheckpointSchedule::new(&path);
    let (result, _) = f4_checkpointed(&other, order, &F4Options::conventional(), &schedule);
    assert!(matches!(
        result,
        Err(ResumableError::Resume(CheckpointError::Mismatch {
            what: "input digest",
            ..
        }))
    ));
    assert_eq!(F4Checkpoint::<4, F>::read(&path).unwrap(), checkpoint);

    std::fs::write(&path, b"torn").unwrap();
    let (result, _) = f4_checkpointed(&other, order, &F4Options::conventional(), &schedule);
    assert!(matches!(
        result,
        Err(ResumableError::Resume(CheckpointError::Malformed { .. }))
    ));
    assert!(path.exists(), "a refused file is left for the caller");
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_a_failed_write_stops_the_run_with_the_unwritten_checkpoint() {
    let directory = scratch("unwritable");
    let path = directory.join("no-such-directory").join("run.zbck");
    let system = katsura::<4, F>();
    let order = MonomialOrder::GradedReverseLexicographic;
    let (expected, _) = complete(&system, order, &F4Options::conventional(), None);
    match f4_checkpointed(
        &system,
        order,
        &F4Options::conventional(),
        &by_batches(&path, 1),
    )
    .0
    {
        Err(ResumableError::Write { error, checkpoint }) => {
            assert!(!error.is_empty());
            assert_eq!(checkpoint.counters().batches, 1);
            let (basis, _) = complete(
                &system,
                order,
                &F4Options::conventional(),
                Some(&checkpoint),
            );
            assert_eq!(basis, expected);
        }
        other => panic!("expected a write failure, got {other:?}"),
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_stateful_selection_is_refused_by_the_checkpointed_entry_point() {
    let directory = scratch("stateful");
    let path = directory.join("run.zbck");
    let options = F4Options {
        pairs: F4Pairs {
            hilbert: HilbertSelection::Deferred { slack: 0 },
            ..F4Pairs::default()
        },
        ..F4Options::conventional()
    };
    let (result, _) = f4_checkpointed(
        &katsura::<4, F>(),
        MonomialOrder::GradedReverseLexicographic,
        &options,
        &CheckpointSchedule::new(&path),
    );
    assert!(matches!(
        result,
        Err(ResumableError::Resume(CheckpointError::Unsupported { .. }))
    ));
    assert!(!path.exists());
    std::fs::remove_dir_all(&directory).unwrap();
}

// The crash test runs `crash_child` in a second process and kills it with SIGKILL.

const CRASH_CHILD: &str = "ZEEBRA_F4_CRASH_CHILD";
const CRASH_ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn crash_system() -> Vec<MultivariatePolynomial<5, F>> {
    katsura::<5, F>()
}

/// Slows each batch so the parent can kill the child between two checkpoints.
struct Slow;

impl<const N: usize> BatchObserver<N, F> for Slow {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {
        std::thread::sleep(Duration::from_millis(150));
    }
}

/// The child half of the crash test. Does nothing unless the parent set [`CRASH_CHILD`].
#[test]
fn crash_child() {
    let Some(path) = std::env::var_os(CRASH_CHILD) else {
        return;
    };
    let (result, _) = checkpointed_observed(
        &crash_system(),
        CRASH_ORDER,
        &F4Options::conventional(),
        &by_batches(Path::new(&path), 1),
        &mut Slow,
    );
    result.unwrap();
}

#[test]
fn test_a_killed_process_resumes_from_its_last_checkpoint() {
    let system = crash_system();
    let (expected, full) = complete(&system, CRASH_ORDER, &F4Options::conventional(), None);
    let kill_points = [1, full.batches / 2, full.batches - 1];
    assert!(kill_points[0] < kill_points[1] && kill_points[1] < kill_points[2]);
    let executable = std::env::current_exe().unwrap();
    let directory = scratch("killed");
    for (attempt, &after) in kill_points.iter().enumerate() {
        let path = directory.join(format!("run-{attempt}.zbck"));
        let mut child = std::process::Command::new(&executable)
            .args([
                "grobner::f4::checkpoint::tests::crash_child",
                "--exact",
                "--nocapture",
                "--test-threads=1",
            ])
            .env(CRASH_CHILD, &path)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let deadline = std::time::Instant::now() + Duration::from_secs(120);
        let held = loop {
            if let Ok(checkpoint) = F4Checkpoint::<5, F>::read(&path) {
                if checkpoint.counters().batches >= after {
                    break checkpoint.counters().batches;
                }
            }
            assert!(
                child.try_wait().unwrap().is_none(),
                "the child ended before batch {after}"
            );
            assert!(
                std::time::Instant::now() < deadline,
                "no checkpoint at batch {after}"
            );
            std::thread::sleep(Duration::from_millis(2));
        };
        // Somewhere inside the next batch, at a different point each attempt.
        std::thread::sleep(Duration::from_millis(7 * attempt as u64 + 3));
        child.kill().unwrap();
        let status = child.wait().unwrap();
        assert!(!status.success());
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(status.signal(), Some(9), "killed by SIGKILL");
        }

        // At most one interval lost: the file holds the batch seen, or the one after it.
        let on_disk = F4Checkpoint::<5, F>::read(&path).unwrap();
        assert!((held..=held + 1).contains(&on_disk.counters().batches));
        let (result, resumed) = f4_checkpointed(
            &system,
            CRASH_ORDER,
            &F4Options::conventional(),
            &by_batches(&path, 1),
        );
        assert_eq!(result.unwrap(), expected, "killed after batch {after}");
        assert_eq!(trajectory(&resumed), trajectory(&full));
        assert!(!path.exists());
    }
    std::fs::remove_dir_all(&directory).unwrap();
}
