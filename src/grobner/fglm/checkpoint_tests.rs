use std::{
    cell::RefCell,
    io,
    sync::atomic::{AtomicUsize, Ordering},
    time::Duration,
};

use super::{
    fglm_to_lex_checkpointed, fglm_to_lex_resumable, run, FglmResumableError, WiedemannCheckpoint,
};
use crate::{
    fields::{Gf13Pow4, Zp2, Zp2147483647 as P},
    grobner::{
        benchmark_systems::katsura,
        f4,
        f4::checkpoint::CheckpointError,
        fglm::{
            control::StopReason, fglm_to_lex_with_options, ConversionRoute, ConversionStrategy,
            FglmControl, FglmError, FglmOptions, FglmStage, FglmStatistics, OperatorStorage,
        },
        step_checkpoint::{
            assert_bad_files_are_refused, kill_child_once, scratch, Pace, StepCheckpointSchedule,
        },
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

type Basis<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

fn source2<F: FiniteField>(system: &[&str]) -> Basis<2, F> {
    let generators: Vec<_> = system
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
        .collect();
    f4(&generators, GREVLEX).unwrap()
}

fn forced() -> FglmOptions {
    FglmOptions {
        conversion_strategy: ConversionStrategy::Wiedemann,
        ..FglmOptions::recommended()
    }
}

fn by_steps(path: impl Into<std::path::PathBuf>, every: usize) -> StepCheckpointSchedule {
    StepCheckpointSchedule {
        every: None,
        every_steps: Some(every),
        ..StepCheckpointSchedule::new(path)
    }
}

/// Every checkpoint a run writing before each product takes, and what the run returned.
fn every_checkpoint<const N: usize, F: FiniteField>(
    source: &Basis<N, F>,
) -> (
    Vec<WiedemannCheckpoint<N, F>>,
    (Basis<N, F>, FglmStatistics),
) {
    let mut seen = Vec::new();
    let mut record = |checkpoint: &WiedemannCheckpoint<N, F>| {
        seen.push(checkpoint.clone());
        Ok(())
    };
    let pace = Pace::new(&by_steps("unused", 1), 0);
    let (result, statistics) = run(
        source,
        GREVLEX,
        &forced(),
        &FglmControl::unlimited(),
        None,
        Some((pace, &mut record)),
    );
    (seen, (result.unwrap(), statistics))
}

/// Resuming from every product boundary, through the byte format, is the uninterrupted conversion:
/// the same basis and the same statistics.
fn assert_every_boundary_resumes<const N: usize, F: FiniteField>(
    source: &Basis<N, F>,
) -> FglmStatistics {
    assert_boundaries_resume(source, |_| true)
}

/// [`assert_every_boundary_resumes`] at the boundaries `chosen`.
fn assert_boundaries_resume<const N: usize, F: FiniteField>(
    source: &Basis<N, F>,
    chosen: impl Fn(&WiedemannCheckpoint<N, F>) -> bool,
) -> FglmStatistics {
    let (expected, full) = fglm_to_lex_with_options(source, GREVLEX, &forced()).unwrap();
    let (seen, observed) = every_checkpoint(source);
    assert_eq!(observed, (expected.clone(), full));
    assert!(seen.iter().any(&chosen));
    for checkpoint in seen.iter().filter(|checkpoint| chosen(checkpoint)) {
        let read = WiedemannCheckpoint::from_bytes(&checkpoint.to_bytes()).unwrap();
        assert_eq!(read, *checkpoint);
        let control = FglmControl::unlimited();
        let (result, resumed) =
            fglm_to_lex_resumable(source, GREVLEX, &forced(), &control, Some(&read));
        assert_eq!(result.unwrap(), expected, "from {}", checkpoint.products());
        assert_eq!(resumed, full, "from {}", checkpoint.products());
    }
    full
}

#[test]
fn test_every_boundary_of_a_shape_conversion_resumes() {
    let full = assert_every_boundary_resumes(&source2::<P>(&["x - y^2", "y^9 - y - 1"]));
    assert_eq!(full.conversion_route, ConversionRoute::Wiedemann);
    // Three moment sequences besides the last variable's.
    let katsura4 = f4(&katsura::<4, P>(), GREVLEX).unwrap();
    let full = assert_every_boundary_resumes(&katsura4);
    assert_eq!(full.conversion_route, ConversionRoute::Wiedemann);
    assert_every_boundary_resumes(&source2::<Gf13Pow4>(&["x - y^2", "y^5 - y - 1"]));
}

// #1274's early stop: on both sides of a prefix test, whether or not it ends the sequence.
#[test]
fn test_every_boundary_around_the_early_stop_resumes() {
    let closed = assert_every_boundary_resumes(&source2::<P>(&["x^100 - 1", "y^2 - 1"]));
    assert_eq!(closed.conversion_route, ConversionRoute::Classical);
    assert_eq!(closed.wiedemann_prefix_recurrences, 1);
    let near_test = |c: &WiedemannCheckpoint<2, P>| {
        (60..68).contains(&c.sequence_terms()) || c.sequence_terms() >= 398
    };
    let open = assert_boundaries_resume(&source2::<P>(&["x - y^2", "y^200 - y - 1"]), near_test);
    assert_eq!(open.conversion_route, ConversionRoute::Wiedemann);
    assert_eq!(open.wiedemann_prefix_recurrences, 1);
}

// A prefix recurrence whose closure failed is not tested again at the next early-stop checkpoint,
// so a checkpoint has to carry it. Over GF(2), y's minimal polynomial has factors a projection
// misses half the time.
#[test]
fn test_a_failed_closure_test_is_remembered() {
    let remembered = (17..21).find_map(|n| {
        let source = source2::<Zp2>(&[format!("x^{n} - 1").as_str(), "y^21 - 1"]);
        let (seen, _) = every_checkpoint(&source);
        let tested = seen.iter().any(|c| !c.krylov.tested.is_empty());
        tested.then_some(source)
    });
    let source = remembered.expect("some projection misses a factor");
    assert_boundaries_resume(&source, |c| {
        !c.krylov.tested.is_empty() && [100, 127, 128, 129].contains(&c.sequence_terms())
    });
}

// Over GF(2) a projection is often unlucky, so a resumed run must redraw the later ones.
#[test]
fn test_every_boundary_of_a_retried_conversion_resumes() {
    let mut attempts = Vec::new();
    for system in [
        ["x - y", "y^4 - y"],
        ["x - y", "y^6 - 1"],
        ["x - y^2", "y^7 - 1"],
    ] {
        let full = assert_every_boundary_resumes(&source2::<Zp2>(&system));
        attempts.push(full.wiedemann_attempts);
    }
    assert!(attempts.iter().any(|&n| n > 1), "{attempts:?}");
}

// A control stop at each safe point either precedes the sequence, and leaves nothing new to resume,
// or returns a checkpoint that finishes the conversion.
#[test]
fn test_a_stop_at_every_safe_point_resumes() {
    for system in [
        ["x - y^2", "y^200 - y - 1"],
        ["x^100 - 1", "y^2 - 1"],
        ["x^2 - 1", "y^2 - 1"],
    ] {
        let source = source2::<P>(&system);
        let (expected, full) = fglm_to_lex_with_options(&source, GREVLEX, &forced()).unwrap();
        let mut stages = Vec::new();
        for k in 0.. {
            let ticks = AtomicUsize::new(0);
            let hook =
                |_| (ticks.fetch_add(1, Ordering::Relaxed) >= k).then_some(StopReason::Deadline);
            let control = FglmControl::unlimited().with_hook(&hook);
            match fglm_to_lex_resumable(&source, GREVLEX, &forced(), &control, None) {
                (Ok(basis), _) => {
                    assert_eq!(basis, expected);
                    break;
                }
                (Err(FglmResumableError::Failed(error)), statistics) => {
                    assert!(error.is_stop());
                    assert_eq!(statistics.wiedemann_products, 0);
                    assert!(stages.is_empty(), "a later stop lost the sequence");
                }
                (Err(FglmResumableError::Stopped { error, checkpoint }), _) => {
                    let FglmError::DeadlineExceeded { stage } = error else {
                        panic!("{error:?}");
                    };
                    stages.push(stage);
                    let control = FglmControl::unlimited();
                    let (result, resumed) = fglm_to_lex_resumable(
                        &source,
                        GREVLEX,
                        &forced(),
                        &control,
                        Some(&checkpoint),
                    );
                    assert_eq!(result.unwrap(), expected, "{system:?} at {k}");
                    assert_eq!(resumed, full, "{system:?} at {k}");
                }
                (Err(other), _) => panic!("{other:?}"),
            }
        }
        assert!(stages.contains(&FglmStage::Wiedemann), "{system:?}");
        assert_eq!(
            stages.contains(&FglmStage::ClassicalWalk),
            full.conversion_route == ConversionRoute::Classical,
        );
    }
}

// The fallback a budget refuses keeps the sequence, and the next call may raise the budget.
#[test]
fn test_a_limit_stop_in_the_fallback_resumes_under_a_larger_limit() {
    let source = source2::<P>(&["x^2 - 1", "y^2 - 1"]);
    let tight = FglmOptions {
        max_quotient_dimension: 3,
        ..forced()
    };
    let control = FglmControl::unlimited();
    match fglm_to_lex_resumable(&source, GREVLEX, &tight, &control, None).0 {
        Err(FglmResumableError::Stopped { error, checkpoint }) => {
            assert_eq!(error, FglmError::QuotientDimensionExceeded { limit: 3 });
            assert_eq!(checkpoint.quotient_dimension(), 4);
            assert_eq!(checkpoint.sequence_terms(), 8);
            let (expected, full) = fglm_to_lex_with_options(&source, GREVLEX, &forced()).unwrap();
            let (result, resumed) =
                fglm_to_lex_resumable(&source, GREVLEX, &forced(), &control, Some(&checkpoint));
            assert_eq!((result.unwrap(), resumed), (expected, full));
        }
        other => panic!("{other:?}"),
    }
}

#[test]
fn test_a_checkpoint_of_another_conversion_is_refused() {
    let source = source2::<P>(&["x - y^2", "y^5 - y - 1"]);
    let (seen, _) = every_checkpoint(&source);
    let checkpoint = &seen[3];
    let refusal = |source: &Basis<2, P>, order, options: &FglmOptions, checkpoint: &_| {
        let control = FglmControl::unlimited();
        match fglm_to_lex_resumable(source, order, options, &control, Some(checkpoint)).0 {
            Err(FglmResumableError::Resume(CheckpointError::Mismatch { what, .. })) => what,
            other => panic!("{other:?}"),
        }
    };
    let other = source2::<P>(&["x - y^2", "y^5 - y - 2"]);
    assert_eq!(
        refusal(&other, GREVLEX, &forced(), checkpoint),
        "input digest"
    );
    let grlex = MonomialOrder::GradedLexicographic;
    assert_eq!(
        refusal(&source, grlex, &forced(), checkpoint),
        "configuration"
    );
    let dense = FglmOptions {
        operator_storage: OperatorStorage::Dense,
        ..forced()
    };
    assert_eq!(
        refusal(&source, GREVLEX, &dense, checkpoint),
        "configuration"
    );
    let mut resized = checkpoint.clone();
    resized.krylov.projection.push(P::new(1));
    assert_eq!(
        refusal(&source, GREVLEX, &forced(), &resized),
        "quotient dimension"
    );

    let bytes = checkpoint.to_bytes();
    assert!(matches!(
        WiedemannCheckpoint::<2, Zp2>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch { what: "field", .. })
    ));
    assert!(matches!(
        WiedemannCheckpoint::<3, P>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch {
            what: "variables",
            ..
        })
    ));

    let classical = FglmOptions {
        conversion_strategy: ConversionStrategy::Classical,
        ..forced()
    };
    let control = FglmControl::unlimited();
    assert!(matches!(
        fglm_to_lex_resumable(&source, GREVLEX, &classical, &control, None).0,
        Err(FglmResumableError::Resume(
            CheckpointError::Unsupported { .. }
        ))
    ));
}

#[test]
fn test_bad_files_are_refused() {
    let (seen, _) = every_checkpoint(&source2::<P>(&["x - y^2", "y^3 - y - 1"]));
    let good = &seen[2];
    assert_bad_files_are_refused(&good.to_bytes(), WiedemannCheckpoint::<2, P>::from_bytes);

    // Well-formed bytes of a state no run can be in.
    type Edit = fn(&mut WiedemannCheckpoint<2, P>);
    let edits: [Edit; 6] = [
        |c| c.attempt = 3,
        |c| c.step += 1,
        |c| c.krylov.projection.clear(),
        |c| c.krylov.sequence.clear(),
        |c| c.krylov.moments[0].clear(),
        |c| c.krylov.tested = vec![P::new(1); 4],
    ];
    for (at, edit) in edits.into_iter().enumerate() {
        let mut bad = good.clone();
        edit(&mut bad);
        let read = WiedemannCheckpoint::<2, P>::from_bytes(&bad.to_bytes());
        assert!(
            matches!(read, Err(CheckpointError::Malformed { .. })),
            "edit {at}"
        );
    }
}

#[test]
fn test_the_file_is_written_resumed_refused_and_removed() {
    let directory = scratch("fglm-file");
    let path = directory.join("run.zbck");
    let source = source2::<P>(&["x - y^2", "y^100 - y - 1"]);
    let (expected, full) = fglm_to_lex_with_options(&source, GREVLEX, &forced()).unwrap();
    let schedule = by_steps(&path, 10);

    // The attempt polls on entry and then at steps 0, 64 and 128.
    let wiedemann = AtomicUsize::new(0);
    let hook = |stage| {
        (stage == FglmStage::Wiedemann && wiedemann.fetch_add(1, Ordering::Relaxed) == 3)
            .then_some(StopReason::Cancelled)
    };
    let control = FglmControl::unlimited().with_hook(&hook);
    match fglm_to_lex_checkpointed(&source, GREVLEX, &forced(), &control, &schedule).0 {
        Err(FglmResumableError::Stopped { checkpoint, .. }) => {
            assert_eq!(checkpoint.sequence_terms(), 128);
            assert_eq!(WiedemannCheckpoint::read(&path).unwrap(), *checkpoint);
        }
        other => panic!("{other:?}"),
    }

    let control = FglmControl::unlimited();
    let other = source2::<P>(&["x - y^2", "y^100 - y - 2"]);
    let held = std::fs::read(&path).unwrap();
    assert!(matches!(
        fglm_to_lex_checkpointed(&other, GREVLEX, &forced(), &control, &schedule).0,
        Err(FglmResumableError::Resume(CheckpointError::Mismatch { .. }))
    ));
    assert_eq!(
        std::fs::read(&path).unwrap(),
        held,
        "a refused file is kept"
    );

    let (result, resumed) =
        fglm_to_lex_checkpointed(&source, GREVLEX, &forced(), &control, &schedule);
    assert_eq!((result.unwrap(), resumed), (expected, full));
    assert!(!path.exists());

    std::fs::write(&path, b"torn").unwrap();
    assert!(matches!(
        fglm_to_lex_checkpointed(&source, GREVLEX, &forced(), &control, &schedule).0,
        Err(FglmResumableError::Resume(
            CheckpointError::Malformed { .. }
        ))
    ));
    assert!(path.exists());
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_a_failed_write_stops_with_the_unwritten_checkpoint() {
    let directory = scratch("fglm-unwritable");
    let source = source2::<P>(&["x - y^2", "y^9 - y - 1"]);
    let (expected, full) = fglm_to_lex_with_options(&source, GREVLEX, &forced()).unwrap();
    let schedule = by_steps(directory.join("missing").join("run.zbck"), 5);
    let control = FglmControl::unlimited();
    match fglm_to_lex_checkpointed(&source, GREVLEX, &forced(), &control, &schedule) {
        (Err(FglmResumableError::Write { error, checkpoint }), statistics) => {
            assert!(!error.is_empty());
            assert_eq!(checkpoint.products(), 5);
            assert_eq!(statistics.stopped_at, None);
            let (result, resumed) =
                fglm_to_lex_resumable(&source, GREVLEX, &forced(), &control, Some(&checkpoint));
            assert_eq!((result.unwrap(), resumed), (expected, full));
        }
        other => panic!("{other:?}"),
    }
    std::fs::remove_dir_all(&directory).unwrap();
}

// A resumed run continues: it writes nothing at or before the step it resumed from.
#[test]
fn test_a_resumed_run_does_not_repeat_the_sequence() {
    let source = source2::<P>(&["x - y^2", "y^9 - y - 1"]);
    let (seen, _) = every_checkpoint(&source);
    let steps = RefCell::new(Vec::new());
    let mut record = |checkpoint: &WiedemannCheckpoint<2, P>| -> io::Result<()> {
        steps.borrow_mut().push(checkpoint.sequence_terms());
        Ok(())
    };
    let resume = &seen[9];
    let pace = Pace::new(&by_steps("unused", 1), resume.products());
    let control = FglmControl::unlimited();
    let periodic = Some((pace, &mut record as &mut _));
    run(
        &source,
        GREVLEX,
        &forced(),
        &control,
        Some(resume),
        periodic,
    )
    .0
    .unwrap();
    let steps = steps.into_inner();
    assert_eq!(resume.sequence_terms(), 10);
    assert_eq!(steps, (11..18).collect::<Vec<_>>());
}

const CRASH_CHILD: &str = "ZEEBRA_FGLM_CRASH_CHILD";

fn crash_source() -> Basis<2, P> {
    source2(&["x - y^2", "y^20 - y - 1"])
}

/// The child half of the crash test: writes before every product, then waits to be killed.
#[test]
fn crash_child() {
    let Some(path) = std::env::var_os(CRASH_CHILD) else {
        return;
    };
    let mut write = |checkpoint: &WiedemannCheckpoint<2, P>| {
        checkpoint.write_atomic(path.as_ref())?;
        std::thread::sleep(Duration::from_millis(50));
        Ok(())
    };
    let pace = Pace::new(&by_steps(&path, 1), 0);
    let control = FglmControl::unlimited();
    run(
        &crash_source(),
        GREVLEX,
        &forced(),
        &control,
        None,
        Some((pace, &mut write)),
    )
    .0
    .unwrap();
}

#[test]
fn test_a_killed_conversion_resumes_from_its_last_checkpoint() {
    let source = crash_source();
    let (expected, full) = fglm_to_lex_with_options(&source, GREVLEX, &forced()).unwrap();
    let directory = scratch("fglm-killed");
    for after in [1, 20] {
        let path = directory.join(format!("run-{after}.zbck"));
        let child = "grobner::fglm::checkpoint::tests::crash_child";
        kill_child_once(child, CRASH_CHILD, &path, || {
            WiedemannCheckpoint::<2, P>::read(&path).is_ok_and(|c| c.sequence_terms() >= after)
        });
        let held = WiedemannCheckpoint::<2, P>::read(&path).unwrap();
        assert!((after..40).contains(&held.sequence_terms()));
        let control = FglmControl::unlimited();
        let schedule = by_steps(&path, 1);
        let (result, resumed) =
            fglm_to_lex_checkpointed(&source, GREVLEX, &forced(), &control, &schedule);
        assert_eq!((result.unwrap(), resumed), (expected.clone(), full));
        assert!(!path.exists());
    }
    std::fs::remove_dir_all(&directory).unwrap();
}
