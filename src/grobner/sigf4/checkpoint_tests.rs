use std::{
    path::{Path, PathBuf},
    time::Duration,
};

use super::{
    checkpointed, configuration, inputs, read_counters, sig_f4_checkpointed, sig_f4_resumable,
    SigF4Checkpoint, SigF4ResumableError,
};
use crate::{
    fields::{Zp13, Zp2147483647},
    grobner::{
        benchmark_systems::{cyclic, eco, katsura},
        f4,
        f4::{
            checkpoint::{CheckpointError, CheckpointSchedule},
            F4Error,
        },
        sigf4::{
            sketch::SketchZeros, SigF4Error, SigF4Options, SigF4Statistics, SignatureBatch,
            SignatureBatchObserver,
        },
        step_checkpoint::{assert_bad_files_are_refused, kill_child_once, scratch},
    },
    poly::MonomialOrder,
    FiniteField, MultivariatePolynomial,
};

type F = Zp2147483647;
type Basis<const N: usize, K> = Vec<MultivariatePolynomial<N, K>>;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const ORDERS: [MonomialOrder; 2] = [GREVLEX, MonomialOrder::GradedLexicographic];

fn options() -> SigF4Options {
    SigF4Options::default().configured(|o| o.allow_graded_lex = true)
}

/// The defaults, full terms in place of table ids, and two workers with the team's pair loops.
fn variants() -> [SigF4Options; 3] {
    [
        options(),
        options().configured(|o| o.id_terms = false),
        options().configured(|o| o.workers = 2),
    ]
}

/// The uninterrupted run, or a resumed one run to the end.
fn complete<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    order: MonomialOrder,
    options: &SigF4Options,
    resume: Option<&SigF4Checkpoint<N, K>>,
) -> (Basis<N, K>, SigF4Statistics) {
    match sig_f4_resumable(system, order, options, None, resume) {
        (Ok(basis), statistics) => (basis, statistics),
        (Err(error), _) => panic!("expected a basis, got {error:?}"),
    }
}

/// A stopped run's checkpoint, sent through the byte format and checked to come back equal.
fn stopped<const N: usize, K: FiniteField>(
    system: &[MultivariatePolynomial<N, K>],
    order: MonomialOrder,
    options: &SigF4Options,
    max_batches: Option<usize>,
    resume: Option<&SigF4Checkpoint<N, K>>,
) -> (SigF4Error, SigF4Checkpoint<N, K>, SigF4Statistics) {
    match sig_f4_resumable(system, order, options, max_batches, resume) {
        (Err(SigF4ResumableError::Stopped { error, checkpoint }), statistics) => {
            let read = SigF4Checkpoint::from_bytes(&checkpoint.to_bytes())
                .expect("a written checkpoint reads back");
            assert_eq!(read, *checkpoint, "the byte format round-trips");
            (error, read, statistics)
        }
        (other, _) => panic!("expected a resumable stop, got {other:?}"),
    }
}

/// Every target's outcome and exact row, and every batch's degree, over the runs in order. The
/// trace's grouping by batch follows the batch counter, so the rows are compared in one sequence.
fn rows(runs: &[&SigF4Statistics]) -> (Vec<String>, Vec<u64>) {
    let rows = runs.iter().flat_map(|s| s.batch_trace.concat()).collect();
    let degrees = runs.iter().flat_map(|s| s.batch_degrees.clone()).collect();
    (rows, degrees)
}

fn batch_limit(limit: usize) -> SigF4Error {
    SigF4Error::Budget(F4Error::TooManyBatches { limit })
}

/// Stop at every batch boundary and resume: the same basis, every carried counter, and the same
/// rows batch for batch.
fn check_every_boundary<const N: usize, K: FiniteField>(system: &[MultivariatePolynomial<N, K>]) {
    for order in ORDERS {
        for options in variants() {
            let (expected, full) = complete(system, order, &options, None);
            assert_eq!(expected, f4(system, order).unwrap());
            assert!(full.batches > 1, "the system has boundaries to stop at");
            for limit in 0..full.batches {
                let label = format!("{order:?} workers {} stopped at {limit}", options.workers);
                let (error, checkpoint, first) =
                    stopped(system, order, &options, Some(limit), None);
                assert_eq!(error, batch_limit(limit), "{label}");
                assert_eq!(checkpoint.batches(), limit, "{label}");
                let (basis, resumed) = complete(system, order, &options, Some(&checkpoint));
                assert_eq!(basis, expected, "{label}");
                assert_eq!(read_counters(&resumed), read_counters(&full), "{label}");
                assert_eq!(rows(&[&first, &resumed]), rows(&[&full]), "{label}");
            }
        }
    }
}

// A stop at every batch boundary of three systems over GF(2^31 - 1) resumes exactly.
#[test]
fn test_every_boundary_resumes_exactly_over_a_31_bit_field() {
    check_every_boundary(&katsura::<4, F>());
    check_every_boundary(&cyclic::<4, F>());
    check_every_boundary(&eco::<5, F>());
}

// A stop at every batch boundary of three systems over GF(13) resumes exactly.
#[test]
fn test_every_boundary_resumes_exactly_over_a_small_field() {
    check_every_boundary(&katsura::<4, Zp13>());
    check_every_boundary(&cyclic::<4, Zp13>());
    check_every_boundary(&eco::<5, Zp13>());
}

// One batch per call, each call resuming the last, reaches the uninterrupted basis and counters.
#[test]
fn test_a_chain_of_one_batch_calls_reaches_the_uninterrupted_run() {
    let system = katsura::<5, F>();
    for order in ORDERS {
        let (expected, full) = complete(&system, order, &options(), None);
        let mut checkpoint: Option<SigF4Checkpoint<5, F>> = None;
        let mut calls = 0;
        let (basis, last) = loop {
            calls += 1;
            match sig_f4_resumable(&system, order, &options(), Some(calls), checkpoint.as_ref()) {
                (Ok(basis), statistics) => break (basis, statistics),
                (
                    Err(SigF4ResumableError::Stopped {
                        checkpoint: next, ..
                    }),
                    _,
                ) => {
                    assert_eq!(next.batches(), calls, "one batch per call");
                    checkpoint = Some(*next);
                }
                (Err(other), _) => panic!("{other:?}"),
            }
        };
        assert_eq!(basis, expected);
        assert_eq!(read_counters(&last), read_counters(&full));
        // The limit is checked before each round, and rounds that reduce nothing can follow the
        // last batch, so the call whose limit is the total may stop once more.
        assert!(
            (full.batches..=full.batches + 1).contains(&calls),
            "{calls} calls"
        );
    }
}

// A zero wall budget lets each call reduce one batch, then stops in interreduction; each stop
// resumes, and the call without a budget finishes with the uninterrupted counters.
#[test]
fn test_a_time_stop_resumes_and_every_resumed_call_makes_progress() {
    let system = cyclic::<5, F>();
    let (expected, full) = complete(&system, GREVLEX, &options(), None);
    let zero = options().configured(|o| o.max_wall_time = Some(Duration::ZERO));
    let mut checkpoint: Option<SigF4Checkpoint<5, F>> = None;
    let mut batch_stops = 0;
    loop {
        let (error, next, _) = stopped(&system, GREVLEX, &zero, None, checkpoint.as_ref());
        checkpoint = Some(next);
        match error {
            SigF4Error::Budget(F4Error::TimeBudgetExceeded { .. }) => {
                batch_stops += 1;
                assert_eq!(checkpoint.as_ref().unwrap().batches(), batch_stops);
            }
            SigF4Error::Budget(F4Error::InterreductionTimeBudgetExceeded { .. }) => break,
            other => panic!("{other:?}"),
        }
    }
    let checkpoint = checkpoint.unwrap();
    assert_eq!(
        checkpoint.pending_signatures(),
        0,
        "interreduction follows the queue"
    );
    assert_eq!(checkpoint.batches(), full.batches);
    let (basis, resumed) = complete(&system, GREVLEX, &options(), Some(&checkpoint));
    assert_eq!(basis, expected);
    assert_eq!(read_counters(&resumed), read_counters(&full));
}

// A basis-size stop inside a batch resumes from that batch's start, so the counters still match.
#[test]
fn test_a_basis_size_stop_mid_batch_resumes_from_the_round_start() {
    let system = katsura::<4, F>();
    for order in ORDERS {
        let (expected, full) = complete(&system, order, &options(), None);
        let mut tried = 0;
        for limit in system.len()..full.signature_basis_elements {
            let short = options().configured(|o| o.max_basis_elements = Some(limit));
            let (error, checkpoint, _) = stopped(&system, order, &short, None, None);
            assert!(matches!(
                error,
                SigF4Error::Budget(F4Error::TooManyBasisElements { .. })
            ));
            assert!(checkpoint.basis_len() <= limit);
            let (basis, resumed) = complete(&system, order, &options(), Some(&checkpoint));
            assert_eq!(basis, expected, "{order:?} limit {limit}");
            assert_eq!(read_counters(&resumed), read_counters(&full));
            tried += 1;
        }
        assert!(tried > 2);
    }
}

fn one_batch_checkpoint() -> (Basis<4, F>, SigF4Checkpoint<4, F>) {
    let system = katsura::<4, F>();
    let (_, checkpoint, _) = stopped(&system, GREVLEX, &options(), Some(1), None);
    (system, checkpoint)
}

fn refusal(
    system: &[MultivariatePolynomial<4, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    checkpoint: &SigF4Checkpoint<4, F>,
) -> CheckpointError {
    match sig_f4_resumable(system, order, options, None, Some(checkpoint)).0 {
        Err(SigF4ResumableError::Resume(error)) => error,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

// Another input, order or engine option is refused with the field that differs named.
#[test]
fn test_resume_refuses_another_computation() {
    let (system, checkpoint) = one_batch_checkpoint();
    let mut other = system.clone();
    other[0] = other[0].clone() + MultivariatePolynomial::one();
    let what = |error: CheckpointError| match error {
        CheckpointError::Mismatch { what, .. } => what,
        other => panic!("expected a mismatch, got {other:?}"),
    };
    assert_eq!(
        what(refusal(&other, GREVLEX, &options(), &checkpoint)),
        "input digest"
    );
    let grlex = MonomialOrder::GradedLexicographic;
    assert_eq!(
        what(refusal(&system, grlex, &options(), &checkpoint)),
        "monomial order"
    );
    let full_terms = options().configured(|o| o.id_terms = false);
    assert_eq!(
        what(refusal(&system, GREVLEX, &full_terms, &checkpoint)),
        "configuration"
    );

    // Limits, workers and certification are not part of the identity.
    let raised = options().configured(|o| {
        o.max_wall_time = Some(Duration::from_secs(60));
        o.max_basis_elements = Some(10_000);
        o.workers = 2;
        o.certify = true;
    });
    assert!(
        sig_f4_resumable(&system, GREVLEX, &raised, None, Some(&checkpoint))
            .0
            .is_ok()
    );
}

// Another crate version, or another stamped commit, is refused.
#[test]
fn test_resume_refuses_another_build() {
    let (system, mut checkpoint) = one_batch_checkpoint();
    let mut identity = checkpoint.identity.clone();
    checkpoint.identity.crate_version = "0.0.0-other".into();
    assert!(matches!(
        refusal(&system, GREVLEX, &options(), &checkpoint),
        CheckpointError::Mismatch {
            what: "crate version",
            ..
        }
    ));
    checkpoint.identity = identity.clone();
    checkpoint.identity.commit = "1111111".into();
    identity.commit = "2222222".into();
    let count = inputs(&system, GREVLEX);
    assert!(matches!(
        checkpoint.validate(&identity, GREVLEX, count),
        Err(CheckpointError::Mismatch { what: "commit", .. })
    ));
}

// A cut, flipped, overlong or other-version file is refused as malformed or as a version.
#[test]
fn test_a_torn_or_corrupted_file_is_refused() {
    let (_, checkpoint) = one_batch_checkpoint();
    assert_bad_files_are_refused(&checkpoint.to_bytes(), SigF4Checkpoint::<4, F>::from_bytes);
}

// A file written over another field, or another number of variables, is refused before parsing.
#[test]
fn test_a_file_for_another_field_or_ring_is_refused() {
    let (_, checkpoint, _) = stopped(&katsura::<4, Zp13>(), GREVLEX, &options(), Some(1), None);
    let bytes = checkpoint.to_bytes();
    assert!(matches!(
        SigF4Checkpoint::<4, F>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch { what: "field", .. })
    ));
    assert!(matches!(
        SigF4Checkpoint::<5, Zp13>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch {
            what: "variables",
            ..
        })
    ));
}

// The Monte Carlo zero test is refused, by both entry points, before anything runs.
#[test]
fn test_the_sketch_zero_test_is_refused() {
    let sketched = options().configured(|o| o.sketch_zeros = Some(SketchZeros::new(7)));
    let system = katsura::<4, F>();
    assert!(matches!(
        sig_f4_resumable(&system, GREVLEX, &sketched, None, None).0,
        Err(SigF4ResumableError::Resume(
            CheckpointError::Unsupported { .. }
        ))
    ));
    let directory = scratch("sigf4-sketch");
    let schedule = CheckpointSchedule::new(directory.join("run.zbck"));
    assert!(matches!(
        sig_f4_checkpointed(&system, GREVLEX, &sketched, &schedule).0,
        Err(SigF4ResumableError::Resume(
            CheckpointError::Unsupported { .. }
        ))
    ));
    std::fs::remove_dir_all(&directory).unwrap();
}

// The identity's configuration leaves out exactly the limits, workers, certification and clocks.
#[test]
fn test_the_configuration_ignores_limits_only() {
    let base = configuration(&options());
    let limited = options().configured(|o| {
        o.max_matrix_rows = 1;
        o.memory_ceiling = Some(1 << 30);
        o.max_live_bytes = None;
        o.measure_stages = true;
    });
    assert_eq!(configuration(&limited), base);
    let lanes = options().configured(|o| o.small_prime_lane = !o.small_prime_lane);
    assert_ne!(configuration(&lanes), base);
    // #1817: the 9-limb lane and its threshold are part of the identity, as every lane is.
    let wide = options().configured(|o| o.wide_lane = true);
    assert_ne!(configuration(&wide), base);
    let ruled = options().configured(|o| o.wide_lane_min_reuse += 1);
    assert_ne!(configuration(&ruled), base);
}

// #1817: with the 9-limb lane forced, a stop at every batch boundary of Katsura-4 over BN254's
// scalar field resumes to the same basis, counters and rows, and a checkpoint written with the
// lane on is refused by a run with it off.
#[test]
fn test_every_boundary_resumes_exactly_in_the_wide_lane() {
    use crate::fields::Bn254Fr;
    let system = katsura::<5, Bn254Fr>();
    let wide = SigF4Options::default().configured(|o| {
        o.wide_lane = true;
        o.wide_lane_min_reuse = 0;
    });
    for options in [wide.clone(), wide.clone().configured(|o| o.workers = 2)] {
        let (expected, full) = complete(&system, GREVLEX, &options, None);
        assert_eq!(expected, f4(&system, GREVLEX).unwrap());
        assert!(full.batches > 1 && full.lane_batches == full.batches);
        for limit in 0..full.batches {
            let label = format!("workers {} stopped at {limit}", options.workers);
            let (error, checkpoint, first) = stopped(&system, GREVLEX, &options, Some(limit), None);
            assert_eq!(error, batch_limit(limit), "{label}");
            let (basis, resumed) = complete(&system, GREVLEX, &options, Some(&checkpoint));
            assert_eq!(basis, expected, "{label}");
            assert_eq!(read_counters(&resumed), read_counters(&full), "{label}");
            assert_eq!(rows(&[&first, &resumed]), rows(&[&full]), "{label}");
        }
    }
    let (_, checkpoint, _) = stopped(&system, GREVLEX, &wide, Some(1), None);
    let field = SigF4Options::default();
    let (refused, _) = sig_f4_resumable(&system, GREVLEX, &field, None, Some(&checkpoint));
    assert!(
        matches!(
            refused,
            Err(SigF4ResumableError::Resume(CheckpointError::Mismatch {
                what: "configuration",
                ..
            }))
        ),
        "{refused:?}"
    );
}

fn by_batches(path: &Path, every: usize) -> CheckpointSchedule {
    CheckpointSchedule {
        every: None,
        every_batches: Some(every),
        ..CheckpointSchedule::new(path)
    }
}

/// After each batch reduced, the checkpoint on disk, if there is one.
struct OnDisk<const N: usize> {
    path: PathBuf,
    seen: Vec<Option<SigF4Checkpoint<N, F>>>,
}

impl<const N: usize> SignatureBatchObserver for OnDisk<N> {
    fn should_stop(&mut self, batch: &SignatureBatch) -> bool {
        // A round whose every signature a criterion rejected reduces no batch.
        if batch.selected > 0 {
            self.seen.push(SigF4Checkpoint::read(&self.path).ok());
        }
        false
    }
}

// Periodic writes land on multiples of the batch count, and each one resumes exactly.
#[test]
fn test_periodic_checkpoints_land_on_schedule_and_each_resumes_exactly() {
    let system = katsura::<5, F>();
    let (expected, full) = complete(&system, GREVLEX, &options(), None);
    assert!(full.batches > 4, "enough batches to see a schedule");
    for every in [1, 2, 3] {
        let directory = scratch(&format!("sigf4-periodic-{every}"));
        let path = directory.join("run.zbck");
        let mut observer = OnDisk {
            path: path.clone(),
            seen: Vec::new(),
        };
        let schedule = by_batches(&path, every);
        let (result, statistics) = checkpointed(
            &system,
            GREVLEX,
            &options(),
            &schedule,
            None,
            Some(&mut observer),
        );
        assert_eq!(result.unwrap(), expected);
        assert_eq!(read_counters(&statistics), read_counters(&full));
        assert!(!path.exists(), "a finished run removes its checkpoint");
        assert_eq!(observer.seen.len(), full.batches);
        // After batch b, the file holds the last multiple of `every` below b.
        for (batch, on_disk) in observer.seen.iter().enumerate() {
            let written = batch / every * every;
            match on_disk {
                None => assert_eq!(written, 0, "every {every}: batch {batch}"),
                Some(checkpoint) => {
                    assert_eq!(
                        checkpoint.batches(),
                        written,
                        "every {every}: batch {batch}"
                    );
                    let (basis, resumed) = complete(&system, GREVLEX, &options(), Some(checkpoint));
                    assert_eq!(basis, expected);
                    assert_eq!(read_counters(&resumed), read_counters(&full));
                }
            }
        }
        std::fs::remove_dir_all(&directory).unwrap();
    }
}

// A limit stop writes its checkpoint, and the next call with the same file resumes it.
#[test]
fn test_a_limit_stop_leaves_its_checkpoint_and_the_next_call_resumes_it() {
    let system = eco::<5, F>();
    let (expected, full) = complete(&system, GREVLEX, &options(), None);
    let directory = scratch("sigf4-limit-stop");
    let path = directory.join("run.zbck");
    let schedule = CheckpointSchedule {
        every: None,
        ..CheckpointSchedule::new(&path)
    };
    match checkpointed(&system, GREVLEX, &options(), &schedule, Some(2), None).0 {
        Err(SigF4ResumableError::Stopped { error, checkpoint }) => {
            assert_eq!(error, batch_limit(2));
            assert_eq!(SigF4Checkpoint::read(&path).unwrap(), *checkpoint);
        }
        other => panic!("expected a stop, got {other:?}"),
    }
    let (result, resumed) = sig_f4_checkpointed(&system, GREVLEX, &options(), &schedule);
    assert_eq!(result.unwrap(), expected);
    assert_eq!(read_counters(&resumed), read_counters(&full));
    assert!(!path.exists());
    std::fs::remove_dir_all(&directory).unwrap();
}

// A file of another computation, or a torn one, is refused and left where it is.
#[test]
fn test_a_file_for_another_computation_is_refused_and_kept() {
    let directory = scratch("sigf4-another");
    let path = directory.join("run.zbck");
    let (_, checkpoint) = one_batch_checkpoint();
    checkpoint.write_atomic(&path).unwrap();
    let other = cyclic::<4, F>();
    let schedule = CheckpointSchedule::new(&path);
    assert!(matches!(
        sig_f4_checkpointed(&other, GREVLEX, &options(), &schedule).0,
        Err(SigF4ResumableError::Resume(CheckpointError::Mismatch {
            what: "input digest",
            ..
        }))
    ));
    assert_eq!(SigF4Checkpoint::<4, F>::read(&path).unwrap(), checkpoint);
    std::fs::write(&path, b"torn").unwrap();
    assert!(matches!(
        sig_f4_checkpointed(&other, GREVLEX, &options(), &schedule).0,
        Err(SigF4ResumableError::Resume(
            CheckpointError::Malformed { .. }
        ))
    ));
    assert!(path.exists(), "a refused file is left for the caller");
    std::fs::remove_dir_all(&directory).unwrap();
}

// A write that fails stops the run with the checkpoint it could not write, which resumes.
#[test]
fn test_a_failed_write_stops_the_run_with_the_unwritten_checkpoint() {
    let directory = scratch("sigf4-unwritable");
    let path = directory.join("no-such-directory").join("run.zbck");
    let system = katsura::<4, F>();
    let (expected, _) = complete(&system, GREVLEX, &options(), None);
    match sig_f4_checkpointed(&system, GREVLEX, &options(), &by_batches(&path, 1)).0 {
        Err(SigF4ResumableError::Write { error, checkpoint }) => {
            assert!(!error.is_empty());
            assert_eq!(checkpoint.batches(), 1);
            let (basis, _) = complete(&system, GREVLEX, &options(), Some(&checkpoint));
            assert_eq!(basis, expected);
        }
        other => panic!("expected a write failure, got {other:?}"),
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

// The crash test runs `crash_child` in a second process and kills it with SIGKILL.

const CRASH_CHILD: &str = "ZEEBRA_SIGF4_CRASH_CHILD";

fn crash_system() -> Vec<MultivariatePolynomial<5, F>> {
    katsura::<5, F>()
}

/// Slows each batch so the parent can kill the child between two checkpoints.
struct Slow;

impl SignatureBatchObserver for Slow {
    fn should_stop(&mut self, _batch: &SignatureBatch) -> bool {
        std::thread::sleep(Duration::from_millis(150));
        false
    }
}

// The child half of the crash test; does nothing unless the parent set `CRASH_CHILD`.
#[test]
fn crash_child() {
    let Some(path) = std::env::var_os(CRASH_CHILD) else {
        return;
    };
    let schedule = by_batches(Path::new(&path), 1);
    let (result, _) = checkpointed(
        &crash_system(),
        GREVLEX,
        &options(),
        &schedule,
        None,
        Some(&mut Slow),
    );
    result.unwrap();
}

// A process killed by SIGKILL after its first, middle and last batch resumes from its file to
// the uninterrupted basis and counters.
#[test]
fn test_a_killed_process_resumes_from_its_last_checkpoint() {
    let system = crash_system();
    let (expected, full) = complete(&system, GREVLEX, &options(), None);
    let kill_points = [1, full.batches / 2, full.batches - 1];
    assert!(kill_points[0] < kill_points[1] && kill_points[1] < kill_points[2]);
    let directory = scratch("sigf4-killed");
    for (attempt, &after) in kill_points.iter().enumerate() {
        let path = directory.join(format!("run-{attempt}.zbck"));
        let held = std::cell::Cell::new(0);
        kill_child_once(
            "grobner::sigf4::engine::checkpoint::tests::crash_child",
            CRASH_CHILD,
            &path,
            || {
                let batches = SigF4Checkpoint::<5, F>::read(&path).map_or(0, |c| c.batches());
                held.set(batches);
                // Somewhere inside the next batch, at a different point each attempt.
                batches >= after && {
                    std::thread::sleep(Duration::from_millis(7 * attempt as u64 + 3));
                    true
                }
            },
        );
        // At most one interval lost: the file holds the batch seen, or the one after it.
        let on_disk = SigF4Checkpoint::<5, F>::read(&path).unwrap();
        let held = held.get();
        assert!((held..=held + 1).contains(&on_disk.batches()));
        let (result, resumed) =
            sig_f4_checkpointed(&system, GREVLEX, &options(), &by_batches(&path, 1));
        assert_eq!(result.unwrap(), expected, "killed after batch {after}");
        assert_eq!(read_counters(&resumed), read_counters(&full));
        assert!(!path.exists());
    }
    std::fs::remove_dir_all(&directory).unwrap();
}
