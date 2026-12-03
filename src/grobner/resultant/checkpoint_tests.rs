use std::time::Duration;

use rand::{rngs::StdRng, SeedableRng};

use super::{bivariate_resultant_checkpointed, run, ResultantCheckpoint, ResultantResumableError};
use crate::{
    fields::{Gf13Pow4, Zp13, Zp2147483647 as P},
    grobner::{
        f4::checkpoint::CheckpointError,
        resultant::{
            bivariate_resultant, bivariate_resultant_predicted, random_bivariate, DegreeSource,
            DeterminantKernel, ResultantError, ResultantOptions,
        },
        step_checkpoint::{
            assert_bad_files_are_refused, kill_child_once, scratch, StepCheckpointSchedule,
        },
    },
    FiniteField, MultivariatePolynomial,
};

type Pair<F> = (MultivariatePolynomial<2, F>, MultivariatePolynomial<2, F>);

fn pair<F: FiniteField>(degree: u32) -> Pair<F> {
    let mut rng = StdRng::seed_from_u64(1228);
    (
        random_bivariate(degree, degree, &mut rng),
        random_bivariate(degree, degree, &mut rng),
    )
}

/// A pair whose resultant has degree 4 under a proven bound of 8: the degrees in `x` and in `y` are
/// 2, but the total degree is 2 as well.
fn low_degree_pair() -> Pair<P> {
    let parse = |s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap();
    (
        parse("y^2 + x*y + 3*x^2 + 5*x + 7"),
        parse("2*y^2 + 3*x*y + x^2 + y + 11"),
    )
}

fn by_steps(path: impl Into<std::path::PathBuf>, every: usize) -> StepCheckpointSchedule {
    StepCheckpointSchedule {
        every: None,
        every_steps: Some(every),
        ..StepCheckpointSchedule::new(path)
    }
}

/// Resuming from every sample boundary, through the byte format, gives the uninterrupted result,
/// and computes only the samples the checkpoint does not hold.
fn assert_every_boundary_resumes<F: FiniteField + Send + Sync>(
    (f, g): &Pair<F>,
    predicted: Option<usize>,
    options: ResultantOptions,
) -> DegreeSource {
    let expected = bivariate_resultant(f, g, 1).unwrap();
    let schedule = by_steps("unused", 1);
    let traced = |resume| {
        let mut seen = Vec::new();
        let (resultant, stages) = run(
            (f, g, 1),
            predicted,
            options,
            resume,
            &schedule,
            &mut |checkpoint: &ResultantCheckpoint<F>| {
                seen.push(checkpoint.clone());
                Ok(())
            },
        )
        .unwrap();
        assert_eq!(resultant, expected);
        (seen, stages)
    };
    let (seen, full) = traced(None);
    let samples: Vec<usize> = seen.iter().map(ResultantCheckpoint::samples).collect();
    assert_eq!(samples, (1..=full.samples).collect::<Vec<_>>());
    for (at, checkpoint) in seen.iter().enumerate() {
        let read = ResultantCheckpoint::from_bytes(&checkpoint.to_bytes()).unwrap();
        assert_eq!(read, *checkpoint);
        let (after, stages) = traced(Some(read));
        assert_eq!(after, seen[at + 1..]);
        assert_eq!(stages.samples, full.samples);
        assert_eq!(stages.degree_source, full.degree_source);
    }
    full.degree_source
}

#[test]
fn test_every_boundary_of_the_proven_route_resumes() {
    for kernel in [DeterminantKernel::Dense, DeterminantKernel::Euclidean] {
        for concurrency in [1, 3] {
            let options = ResultantOptions::with_concurrency(concurrency).with_kernel(kernel);
            let source = assert_every_boundary_resumes(&pair::<P>(3), None, options);
            assert_eq!(source, DegreeSource::Proven);
        }
    }
    assert_every_boundary_resumes(&pair::<Gf13Pow4>(2), None, ResultantOptions::default());
}

#[test]
fn test_every_boundary_of_the_predicted_route_resumes() {
    let options = ResultantOptions::default();
    let pair = low_degree_pair();
    let held = assert_every_boundary_resumes(&pair, Some(4), options);
    assert_eq!(held, DegreeSource::PredictionHeld { degree: 4 });
    // Falsified: the fallback goes on from the prediction's samples, before and after its check.
    let falsified = assert_every_boundary_resumes(&pair, Some(2), options);
    assert_eq!(falsified, DegreeSource::PredictionFalsified { degree: 2 });
    for degree in [2, 4, 100] {
        let (f, g) = &pair;
        let (_, stages) = bivariate_resultant_predicted(f, g, 1, degree, options).unwrap();
        let schedule = by_steps("unused", 3);
        let (_, ours) = run(
            (f, g, 1),
            Some(degree),
            options,
            None,
            &schedule,
            &mut |_| Ok(()),
        )
        .unwrap();
        assert_eq!(ours.route, stages.route);
        assert_eq!(ours.samples, stages.samples);
        assert_eq!(ours.degree_source, stages.degree_source);
        assert_eq!(ours.off_domain_checks, stages.off_domain_checks);
    }
}

// The time trigger sizes its chunks from the clock, which must not reach the answer.
#[test]
fn test_the_schedule_does_not_change_the_resultant() {
    let (f, g) = pair::<P>(6);
    let expected = bivariate_resultant(&f, &g, 1).unwrap();
    for every in [
        None,
        Some(Duration::ZERO),
        Some(Duration::from_micros(50)),
        Some(Duration::from_secs(300)),
    ] {
        for every_steps in [None, Some(0), Some(7)] {
            let schedule = StepCheckpointSchedule {
                every,
                every_steps,
                ..StepCheckpointSchedule::new("unused")
            };
            for concurrency in [1, 4] {
                let options = ResultantOptions::with_concurrency(concurrency);
                let mut writes = 0;
                let (resultant, _) = run((&f, &g, 1), None, options, None, &schedule, &mut |_| {
                    writes += 1;
                    Ok(())
                })
                .unwrap();
                assert_eq!(resultant, expected);
                let never = every != Some(Duration::ZERO) && every_steps.is_none();
                assert!(writes > 0 || never, "{schedule:?}");
            }
        }
    }
}

#[test]
fn test_bad_files_are_refused() {
    let (f, g) = pair::<P>(2);
    let mut last = None;
    run(
        (&f, &g, 1),
        None,
        ResultantOptions::default(),
        None,
        &by_steps("unused", 4),
        &mut |checkpoint| {
            last = Some(checkpoint.clone());
            Ok(())
        },
    )
    .unwrap();
    let bytes = last.unwrap().to_bytes();
    assert_bad_files_are_refused(&bytes, ResultantCheckpoint::<P>::from_bytes);
    assert!(matches!(
        ResultantCheckpoint::<Zp13>::from_bytes(&bytes),
        Err(CheckpointError::Mismatch { what: "field", .. })
    ));
}

#[test]
fn test_the_file_is_resumed_refused_kept_and_removed() {
    let directory = scratch("resultant-file");
    let path = directory.join("run.zbck");
    let (f, g) = pair::<P>(3);
    let expected = bivariate_resultant(&f, &g, 1).unwrap();
    let options = ResultantOptions::default();
    let schedule = by_steps(&path, 5);

    // Interrupted after the first write.
    let mut first = true;
    let stopped = run(
        (&f, &g, 1),
        None,
        options,
        None,
        &schedule,
        &mut |checkpoint| {
            if std::mem::take(&mut first) {
                return checkpoint.write_atomic(&path);
            }
            Err(std::io::Error::other("interrupted"))
        },
    );
    match stopped {
        Err(ResultantResumableError::Write { checkpoint, .. }) => {
            assert_eq!(checkpoint.samples(), 10)
        }
        other => panic!("{other:?}"),
    }
    let held = std::fs::read(&path).unwrap();
    assert_eq!(ResultantCheckpoint::<P>::read(&path).unwrap().samples(), 5);

    let call = |f, g, eliminate, options| {
        bivariate_resultant_checkpointed(f, g, eliminate, None, options, &schedule)
    };
    let euclidean = options.with_kernel(DeterminantKernel::Euclidean);
    for (result, expected) in [
        (call(&g, &f, 1, options), "input digest"),
        (call(&f, &g, 0, options), "configuration"),
        (call(&f, &g, 1, euclidean), "configuration"),
    ] {
        match result {
            Err(ResultantResumableError::Resume(CheckpointError::Mismatch { what, .. })) => {
                assert_eq!(what, expected)
            }
            other => panic!("{other:?}"),
        }
        assert_eq!(
            std::fs::read(&path).unwrap(),
            held,
            "a refused file is kept"
        );
    }

    // Concurrency and prediction may change; the file is gone once the resultant is returned.
    let wide = ResultantOptions::with_concurrency(4);
    let (resultant, _) =
        bivariate_resultant_checkpointed(&f, &g, 1, Some(2), wide, &schedule).unwrap();
    assert_eq!(resultant, expected);
    assert!(!path.exists());

    std::fs::write(&path, b"torn").unwrap();
    assert!(matches!(
        call(&f, &g, 1, options),
        Err(ResultantResumableError::Resume(
            CheckpointError::Malformed { .. }
        ))
    ));
    assert!(path.exists());
    std::fs::remove_dir_all(&directory).unwrap();
}

#[test]
fn test_more_samples_than_the_bound_are_refused() {
    let (f, g) = pair::<P>(2);
    let schedule = by_steps("unused", 1);
    let options = ResultantOptions::default();
    let mut last = None;
    let mut keep = |checkpoint: &ResultantCheckpoint<P>| {
        last = Some(checkpoint.clone());
        Ok(())
    };
    run((&f, &g, 1), None, options, None, &schedule, &mut keep).unwrap();
    let mut long = last.unwrap();
    long.values.push(P::new(1));
    assert!(matches!(
        run(
            (&f, &g, 1),
            None,
            options,
            Some(long),
            &schedule,
            &mut |_| Ok(())
        ),
        Err(ResultantResumableError::Resume(
            CheckpointError::Malformed { .. }
        ))
    ));
}

#[test]
fn test_failures_are_reported() {
    let directory = scratch("resultant-failures");
    let (f, g) = pair::<P>(2);
    let options = ResultantOptions::default();
    let unwritable = by_steps(directory.join("missing").join("run.zbck"), 3);
    match bivariate_resultant_checkpointed(&f, &g, 1, None, options, &unwritable) {
        Err(ResultantResumableError::Write { error, checkpoint }) => {
            assert!(!error.is_empty());
            assert_eq!(checkpoint.samples(), 3);
        }
        other => panic!("{other:?}"),
    }
    let constant = MultivariatePolynomial::parse("x + 1", ["x", "y"]).unwrap();
    let schedule = by_steps(directory.join("run.zbck"), 3);
    assert!(matches!(
        bivariate_resultant_checkpointed(&f, &constant, 1, None, options, &schedule),
        Err(ResultantResumableError::Failed(
            ResultantError::NoDegreeInEliminatedVariable { argument: 1 }
        ))
    ));
    let (f, g) = pair::<Zp13>(3);
    assert!(matches!(
        bivariate_resultant_checkpointed(&f, &g, 1, None, options, &schedule),
        Err(ResultantResumableError::Failed(
            ResultantError::FieldTooSmall { needed: 19 }
        ))
    ));
    std::fs::remove_dir_all(&directory).unwrap();
}

const CRASH_CHILD: &str = "ZEEBRA_RESULTANT_CRASH_CHILD";

/// The child half of the crash test: writes after every determinant, then waits to be killed.
#[test]
fn crash_child() {
    let Some(path) = std::env::var_os(CRASH_CHILD) else {
        return;
    };
    let (f, g) = pair::<P>(4);
    run(
        (&f, &g, 1),
        None,
        ResultantOptions::default(),
        None,
        &by_steps(&path, 1),
        &mut |checkpoint| {
            checkpoint.write_atomic(path.as_ref())?;
            std::thread::sleep(Duration::from_millis(50));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn test_a_killed_resultant_resumes_from_its_last_checkpoint() {
    let (f, g) = pair::<P>(4);
    let expected = bivariate_resultant(&f, &g, 1).unwrap();
    let directory = scratch("resultant-killed");
    for after in [1, 16] {
        let path = directory.join(format!("run-{after}.zbck"));
        let child = "grobner::resultant::checkpoint::tests::crash_child";
        kill_child_once(child, CRASH_CHILD, &path, || {
            ResultantCheckpoint::<P>::read(&path).is_ok_and(|c| c.samples() >= after)
        });
        let held = ResultantCheckpoint::<P>::read(&path).unwrap().samples();
        assert!((after..33).contains(&held));
        let options = ResultantOptions::default();
        let schedule = by_steps(&path, 1);
        let (resultant, _) =
            bivariate_resultant_checkpointed(&f, &g, 1, None, options, &schedule).unwrap();
        assert_eq!(resultant, expected);
        assert!(!path.exists());
    }
    std::fs::remove_dir_all(&directory).unwrap();
}
