use super::{
    bytes_cell, duration_cell, CompetitiveBoard, CompetitiveRecord, Outcome,
    COMPETITIVE_HISTORY_CONTRACT,
};
use crate::{
    grobner::{
        external::{
            corpus::{CorpusEntry, Equivalence, Rung},
            Answer, FieldSpec, Instance, Invariants, LimitStop, Limits, Measurement, RunFailure,
            RunReport, RunStatus, Task, ToolVersion, Unsupported, Verification,
        },
        record::Environment,
    },
    util::Json,
    MonomialOrder,
};
use std::time::Duration;

fn environment() -> Environment {
    Environment {
        commit: "deadbeef".to_string(),
        base_commit: "deadbeef".to_string(),
        patch_id: String::new(),
        machine: "workstation".to_string(),
        cpu: "64 logical, taskset 0-7".to_string(),
        concurrency: 1,
        build: "release, target-cpu=x86-64-v3".to_string(),
        policy: "600 s wall, 1 worker".to_string(),
    }
}

// Eliminant ratios require matching degrees and agreement on every shared invariant.
#[test]
fn test_eliminant_ratios_require_agreed_degrees() {
    let mut ours = staged_row(
        "zeebra",
        1000,
        &[
            ("basis", Duration::from_millis(500)),
            ("conversion", Duration::from_millis(400)),
        ],
    );
    let mut theirs = staged_row(
        "msolve",
        1000,
        &[
            ("f4/overall(elapsed)", Duration::from_millis(400)),
            ("sparse-fglm/overall(elapsed)", Duration::from_millis(300)),
        ],
    );
    ours.task = Task::UnivariateEliminant;
    theirs.task = Task::UnivariateEliminant;
    for (our_degree, their_degree, their_dimension, accepted) in [
        (Some(4), Some(4), Some(4), true),
        (None, Some(4), Some(4), false),
        (Some(4), None, Some(4), false),
        (Some(4), Some(5), Some(4), false),
        (Some(4), Some(4), Some(5), false),
    ] {
        ours.invariants.eliminant_degree = our_degree;
        theirs.invariants.eliminant_degree = their_degree;
        theirs.invariants.quotient_dimension = their_dimension;
        let mut board = CompetitiveBoard::new();
        board.add(ours.clone());
        board.add(theirs.clone());
        assert_eq!(board.speedups("zeebra")[0].is_publishable(), accepted);
        assert_eq!(board.engine_ratios("zeebra")[0].is_publishable(), accepted);
    }
}

// Real msolve stage labels contribute both F4 and sparse-FGLM to the eliminant total.
#[test]
fn test_eliminant_ratio_reads_recorded_msolve_stage_names() {
    let stages = [
        (
            "f4/overall(elapsed)".to_string(),
            Duration::from_millis(190),
        ),
        (
            "sparse-fglm/overall(elapsed)".to_string(),
            Duration::from_millis(10),
        ),
    ];
    assert_eq!(
        super::engine_internal_time("msolve", Task::UnivariateEliminant, &stages),
        Some(Duration::from_millis(200))
    );
}

// Eliminant engine timings include basis construction and order conversion on both sides.
#[test]
fn test_eliminant_engine_ratio_includes_conversion() {
    let stages = [
        ("basis".to_string(), Duration::from_millis(500)),
        ("conversion".to_string(), Duration::from_millis(400)),
    ];
    assert_eq!(
        super::engine_internal_time("zeebra", Task::UnivariateEliminant, &stages),
        Some(Duration::from_millis(900))
    );
    let stages = [
        ("f4/overall(elapsed)".to_string(), Duration::from_millis(40)),
        (
            "sparse-fglm/overall(elapsed)".to_string(),
            Duration::from_millis(30),
        ),
    ];
    assert_eq!(
        super::engine_internal_time("msolve", Task::UnivariateEliminant, &stages),
        Some(Duration::from_millis(70))
    );
}

fn instance() -> Instance {
    Instance::new(
        "katsura-8",
        "katsura",
        FieldSpec::prime(65521),
        (1..=8).map(|i| format!("x{}", i)).collect(),
        vec!["x1^2+x2-1".to_string(), "x2^2-x1".to_string()],
        MonomialOrder::GradedReverseLexicographic,
    )
}

fn answered(dimension: usize) -> RunStatus {
    RunStatus::Complete(Answer::from_invariants(
        Invariants::none()
            .with_quotient_dimension(dimension)
            .with_leading_monomials(vec!["x1^2".to_string(), "x2^2".to_string()]),
    ))
}

fn row(library: &str, status: RunStatus, wall_ms: u64) -> CompetitiveRecord {
    let instance = instance();
    let report = RunReport::new(
        library,
        &instance,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(600)),
        status,
        Measurement::wall(Duration::from_millis(wall_ms)),
    )
    .with_version(ToolVersion::new(library, "1.0"))
    .with_command_line(format!("{} katsura-8.in", library));
    CompetitiveRecord::of(&report, &instance, &environment())
}

/// A row on a named problem, so several rows can sit on one board without sharing a digest.
fn named_row(problem: &str, library: &str, status: RunStatus, wall_ms: f64) -> CompetitiveRecord {
    let mut instance = instance();
    instance.name = problem.to_string();
    // The digest covers the generators, so perturb one to make each problem distinct. The
    // whole name goes in: a perturbation derived from the length and first byte collided for
    // same-shaped names like `f1`/`f2`, which silently made four problems one and had the
    // board cross-compare every pairing of their rows.
    instance.system[0] = format!("x1^2+x2-{}", problem);
    let report = RunReport::new(
        library,
        &instance,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(600)),
        status,
        Measurement::wall(Duration::from_secs_f64(wall_ms / 1e3)),
    )
    .with_version(ToolVersion::new(library, "1.0"));
    CompetitiveRecord::of(&report, &instance, &environment())
}

/// A row with stage timings, for the engine-internal statistic.
fn staged_row(library: &str, wall_ms: u64, stages: &[(&str, Duration)]) -> CompetitiveRecord {
    let instance = instance();
    let mut measurement = Measurement::wall(Duration::from_millis(wall_ms));
    for (name, elapsed) in stages {
        measurement = measurement.with_stage(*name, *elapsed);
    }
    let report = RunReport::new(
        library,
        &instance,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(600)),
        answered(4),
        measurement,
    )
    .with_version(ToolVersion::new(library, "1.0"));
    CompetitiveRecord::of(&report, &instance, &environment())
}

// Regeneration retains wall and memory stop text without reclassifying either as a tool cap.
#[test]
fn test_resource_stop_details_round_trip() {
    for stop in [
        LimitStop::Memory {
            limit: 0,
            observed: Some(4096),
        },
        LimitStop::WallClock {
            limit: Duration::ZERO,
            elapsed: Duration::from_millis(1),
        },
    ] {
        let record = row("groebner-rs", RunStatus::StoppedByLimit(stop), 0);
        let saved = record.to_json();
        let loaded = CompetitiveRecord::from_json(&saved).unwrap().to_json();
        assert_eq!(saved.get("outcome_detail"), loaded.get("outcome_detail"));
    }
}

// Regenerating the history preserves the recorded RSS measurement provenance.
#[test]
fn test_rss_provenance_round_trips() {
    let mut row = staged_row("groebner-rs", 90, &[("solve", Duration::from_millis(20))]);
    row.peak_rss_bytes = Some(4 * 1024 * 1024);
    row.rss_basis = crate::grobner::external::RssBasis::DirectChildHighWater;
    let saved = row.to_json();
    let loaded = CompetitiveRecord::from_json(&saved).unwrap().to_json();
    assert_eq!(saved.get("peak_rss_basis"), loaded.get("peak_rss_basis"));
}

// Per-attempt display labels the worker count so distinct concurrency cohorts stay visible.
#[test]
fn test_the_board_displays_worker_counts() {
    let mut subject = staged_row("groebner-rs", 90, &[("solve", Duration::from_millis(20))]);
    subject.limits.workers = 4;
    let mut board = CompetitiveBoard::new();
    board.add(subject);
    let display = board.to_markdown();
    assert!(display.contains("| field | workers | library |"));
    assert!(display.contains("| 4 | groebner-rs"));
}

// The new engine uses solve stages only and cannot ratio across workers, ISA cohorts or caps.
#[test]
fn test_groebner_rs_ratios_require_matching_metadata() {
    let reference = staged_row("zeebra", 100, &[("basis", Duration::from_millis(40))]);
    let subject = staged_row(
        "groebner-rs",
        90,
        &[
            ("parse", Duration::from_millis(10)),
            ("solve", Duration::from_millis(20)),
        ],
    );
    let mut board = CompetitiveBoard::new();
    board.add(reference.clone());
    board.add(subject.clone());
    assert_eq!(board.engine_ratios("zeebra").len(), 1);
    for mutation in 0..3 {
        let mut changed = subject.clone();
        match mutation {
            0 => changed.limits.workers = 4,
            1 => changed.environment.build = "different ISA".into(),
            _ => changed.limits.max_rss_bytes = Some(1),
        }
        let mut board = CompetitiveBoard::new();
        board.add(reference.clone());
        board.add(changed);
        assert!(board.engine_ratios("zeebra").is_empty());
        assert!(board.speedups("zeebra").is_empty());
    }
}

/// The engine-internal ratio uses each library's own stage, not the wall.
///
/// The statistic's reason for existing: on this row the wall-clock ratio is startup-dominated
/// and disqualified, while the engines are 2.58x apart.
#[test]
fn test_the_engine_ratio_is_taken_over_stages_and_not_walls() {
    let mut board = CompetitiveBoard::new();
    board.add(staged_row(
        "zeebra",
        26,
        &[("basis", Duration::from_micros(25_800))],
    ));
    board.add(staged_row(
        "singular",
        36,
        &[("solve", Duration::from_millis(10))],
    ));
    let ratios = board.engine_ratios("zeebra");
    assert_eq!(ratios.len(), 1);
    let ratio = &ratios[0];
    assert_eq!(ratio.subject, "singular");
    assert_eq!(ratio.baseline_internal, Duration::from_micros(25_800));
    assert_eq!(ratio.subject_internal, Duration::from_millis(10));
    assert!(
        (ratio.ratio - 2.58).abs() < 0.01,
        "25.8 ms of engine against 10 ms, not 26 ms of wall against 36: {}",
        ratio.ratio
    );
    // 10 ms at Singular's 1 ms granularity, which clears the gate at exactly 10x.
    assert_eq!(ratio.resolution_multiple, Some(10.0));
    assert!(ratio.is_resolved());
    assert_eq!(ratio.relative_uncertainty(), Some(0.05));
}

/// A stage at its library's own granularity is refused, which is `katsura-4` against Singular.
///
/// The condition that replaces the startup floor. A `0.0 ms` or `1 ms` Singular stage is the
/// printf speaking, and a ratio against it is as meaningless as a wall-clock ratio against
/// `exec`.
#[test]
fn test_a_stage_near_its_resolution_is_refused() {
    let mut board = CompetitiveBoard::new();
    board.add(staged_row(
        "zeebra",
        1,
        &[("basis", Duration::from_micros(300))],
    ));
    board.add(staged_row(
        "singular",
        36,
        &[("solve", Duration::from_millis(2))],
    ));
    let ratios = board.engine_ratios("zeebra");
    assert_eq!(ratios.len(), 1);
    assert_eq!(ratios[0].resolution_multiple, Some(2.0));
    assert!(!ratios[0].is_resolved(), "2 ms at 1 ms granularity is ±25%");
    assert!(!ratios[0].is_publishable());
    let markdown = board.to_markdown();
    assert!(
        markdown.contains("NOT A RESOLVED COMPARISON"),
        "the refusal is printed in the cell rather than dropping the row"
    );
    assert!(
        markdown.contains("1 refused on stage resolution"),
        "and counted before the table"
    );
}

/// A zero-length engine time yields no row at all, because it has no reciprocal.
#[test]
fn test_a_zero_engine_time_contributes_no_ratio() {
    let mut board = CompetitiveBoard::new();
    board.add(staged_row(
        "zeebra",
        1,
        &[("basis", Duration::from_micros(400))],
    ));
    board.add(staged_row("singular", 36, &[("solve", Duration::ZERO)]));
    assert!(board.engine_ratios("zeebra").is_empty());
}

/// A library reporting no usable stage contributes no row rather than a zero.
#[test]
fn test_a_library_with_no_usable_stage_contributes_no_ratio() {
    let mut board = CompetitiveBoard::new();
    board.add(staged_row(
        "zeebra",
        26,
        &[("basis", Duration::from_millis(26))],
    ));
    // Groebner.jl's process figures are precisely what this statistic excludes, so a row with
    // only those is a row with no engine time.
    board.add(staged_row(
        "groebner.jl",
        7_400,
        &[
            ("process-wall", Duration::from_millis(7_400)),
            ("process-cpu", Duration::from_millis(8_230)),
        ],
    ));
    assert!(board.engine_ratios("zeebra").is_empty());
}

/// Zeebra's conversion sub-stages are inside `conversion` and must not be counted twice.
#[test]
fn test_the_conversion_substages_are_not_double_counted() {
    let stages = vec![
        ("basis".to_string(), Duration::from_millis(10)),
        ("conversion".to_string(), Duration::from_millis(4)),
        (
            "conversion: dependence".to_string(),
            Duration::from_millis(3),
        ),
        ("conversion: border".to_string(), Duration::from_millis(1)),
        (
            "quotient-dimension (for the invariant)".to_string(),
            Duration::from_millis(5),
        ),
    ];
    assert_eq!(
        super::engine_internal_time("zeebra", Task::LexBasisByConversion, &stages),
        Some(Duration::from_millis(14)),
        "basis + conversion, with the sub-stages and the invariant's cost excluded"
    );
    assert_eq!(
        super::engine_internal_time("zeebra", Task::ReducedGrobnerBasis, &stages),
        Some(Duration::from_millis(10)),
        "the basis task does not pay for a conversion it did not do"
    );
}

/// Singular's conversion task is both of its stages; an unknown library has no selector.
#[test]
fn test_each_librarys_engine_stages_are_the_ones_it_reports() {
    let singular = vec![
        ("source-basis".to_string(), Duration::from_millis(10)),
        ("solve".to_string(), Duration::from_millis(8)),
    ];
    assert_eq!(
        super::engine_internal_time("singular", Task::LexBasisByConversion, &singular),
        Some(Duration::from_millis(18))
    );
    assert_eq!(
        super::engine_internal_time("singular", Task::ReducedGrobnerBasis, &singular),
        Some(Duration::from_millis(8)),
        "a direct basis is the solve stage alone"
    );
    assert_eq!(
        super::engine_internal_time("nobody", Task::ReducedGrobnerBasis, &singular),
        None,
        "an unrecognized library has no declared stage vocabulary"
    );
    assert_eq!(super::stage_resolution("nobody"), None);
}

/// The engine-internal section is separate from the wall-clock one and says it is not end to end.
///
/// The whole point of a second statistic: a reader must not be able to mistake it for the cost
/// of asking, and the floor guard above must still be visible on the same board.
#[test]
fn test_the_two_statistics_are_rendered_apart_and_labelled() {
    let mut board = CompetitiveBoard::new();
    board.add(staged_row(
        "zeebra",
        26,
        &[("basis", Duration::from_micros(25_800))],
    ));
    board.add(staged_row(
        "singular",
        36,
        &[("solve", Duration::from_millis(10))],
    ));
    let markdown = board.to_markdown();
    assert!(markdown.contains("## Speedups over Zeebra"));
    assert!(markdown.contains("## Engine-internal speedups over Zeebra"));
    assert!(
        markdown.contains("not an end-to-end cost"),
        "the exclusion has to be stated where the figure is"
    );
    assert!(
        markdown.contains("2.58x ±5%"),
        "the figure carries the coarser operand's quantization uncertainty"
    );
    // The same pair, two statistics, opposite readings: 26 ms of wall against 36 ms is 0.72x
    // and looks like a loss, while 25.8 ms of engine against 10 ms is 2.58x the other way.
    // Both are on the board, neither is substituted for the other, and that is #428's point.
    assert!(
        markdown.contains("0.72x"),
        "the wall-clock ratio is unchanged by the new statistic"
    );
}

/// An answered row carries a wall time; a row with no answer carries none.
///
/// The field's whole purpose: an unsupported input must not present as an instantaneous
/// success, and a limit stop must not present the limit as a measurement.
#[test]
fn test_only_an_answered_row_carries_a_wall_time() {
    assert_eq!(
        row("zeebra", answered(4), 120).wall,
        Some(Duration::from_millis(120))
    );

    let unsupported = row(
        "msolve",
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        0,
    );
    assert_eq!(unsupported.wall, None);
    assert!(!unsupported.is_timing_evidence());

    let stopped = row(
        "singular",
        RunStatus::StoppedByLimit(LimitStop::WallClock {
            limit: Duration::from_secs(600),
            elapsed: Duration::from_secs(600),
        }),
        600_000,
    );
    assert_eq!(
        stopped.wall, None,
        "the limit lives in `limits`; repeating it as a time invites being read as one"
    );
    assert_eq!(stopped.limits.wall, Duration::from_secs(600));
}

/// A row with no answer says what stands in place of a time.
#[test]
fn test_a_row_with_no_answer_names_the_limit_or_the_missing_capability() {
    let unsupported = Outcome::Unsupported(Unsupported::Characteristic {
        characteristic: 1 << 61,
        supported_below: 1 << 31,
    });
    let detail = unsupported.instead_of_a_time().expect("there is no time");
    assert!(detail.contains("2147483648"), "{}", detail);

    let stopped = Outcome::StoppedByLimit(LimitStop::WallClock {
        limit: Duration::from_secs(600),
        elapsed: Duration::from_secs(600),
    });
    assert!(stopped.instead_of_a_time().is_some());

    assert_eq!(Outcome::Complete.instead_of_a_time(), None);
    assert_eq!(Outcome::Verified.instead_of_a_time(), None);
}

/// A row refused for the environment reads as not run, and is never timing evidence.
///
/// The cell is what a reader of the board actually sees, so this is where #316's requirement —
/// "a board must show the row as not attempted rather than as a result" — is pinned.
#[test]
fn test_an_environment_refusal_reads_as_not_run_and_is_not_timing_evidence() {
    let outcome = Outcome::Failed(RunFailure::Environment {
        variable: "SB_SIGF4".to_string(),
        detail: "selects the experimental signature-based F4".to_string(),
    });
    assert!(
        !outcome.is_timing_evidence(),
        "nothing ran, so there is no time to publish"
    );
    let cell = outcome.instead_of_a_time().expect("there is no time");
    assert!(cell.contains("not run"), "{}", cell);
    assert!(cell.contains("SB_SIGF4"), "{}", cell);
}

/// A verification that compared nothing does not make the row verified.
#[test]
fn test_a_verification_that_compared_nothing_is_not_verified() {
    let nothing = Invariants::none();
    let hollow = Verification::of("msolve", &nothing, &nothing).expect("no disagreement");
    let instance = instance();
    let report = RunReport::new(
        "zeebra",
        &instance,
        Task::ReducedGrobnerBasis,
        &Limits::wall(Duration::from_secs(600)),
        RunStatus::Verified(Answer::default(), hollow),
        Measurement::wall(Duration::from_millis(10)),
    );
    let row = CompetitiveRecord::of(&report, &instance, &environment());
    assert_eq!(row.outcome, Outcome::Complete, "not Verified");
    assert!(
        row.verification.is_some(),
        "but the check is still recorded"
    );
}

/// A row under a weighted order round-trips, carrying its weight vector — #625.
///
/// This is the thing #625 was filed for: until the tag encoded the vector, a weighted order
/// read back as `None` and `from_json` rejected the row, so **no record could be posed under
/// one at all**. The assertion that matters is the last one — the order that comes back is the
/// same order, vector and tie-break included, and not merely "some weighted order".
#[test]
fn test_a_row_under_a_weighted_order_round_trips_with_its_vector() {
    let order = MonomialOrder::weighted(&[1, 7, 49], crate::WeightedTieBreak::LastVariableFirst)
        .expect("the Griffin weight vector is positive");
    let mut original = row("zeebra", answered(8), 1_250);
    original.order = order;

    let text = original.to_json().to_json();
    assert!(
        text.contains("weighted:lastvar:1,7,49"),
        "the record must name the vector it was computed under: {text}"
    );

    let back =
        CompetitiveRecord::from_json(&Json::parse(&text).expect("valid")).expect("round trips");
    assert_eq!(back.order, order);

    // And a different vector is a different order, so two such rows cannot be conflated.
    let other = MonomialOrder::weighted(&[1, 7, 50], crate::WeightedTieBreak::LastVariableFirst)
        .expect("positive");
    assert_ne!(back.order, other);
}

/// A row round-trips through JSON, and absent figures stay absent.
#[test]
fn test_a_row_round_trips_and_absent_figures_stay_absent() {
    let original = row("zeebra", answered(8), 1_250);
    let text = original.to_json().to_json();
    let back =
        CompetitiveRecord::from_json(&Json::parse(&text).expect("valid")).expect("round trips");

    assert_eq!(back.problem, "katsura-8");
    assert_eq!(back.problem_digest, original.problem_digest);
    assert_eq!(back.task, Task::ReducedGrobnerBasis);
    assert_eq!(back.order, MonomialOrder::GradedReverseLexicographic);
    assert_eq!(back.field.characteristic, 65521);
    assert_eq!(back.library, "zeebra");
    assert_eq!(back.library_version.as_deref(), Some("zeebra 1.0"));
    assert_eq!(back.wall, Some(Duration::from_millis(1_250)));
    assert_eq!(back.limits.workers, 1);
    assert_eq!(back.environment.commit, "deadbeef");
    assert_eq!(back.invariants.quotient_dimension, Some(8));
    assert_eq!(back.invariants.basis_cardinality, Some(2));

    // Nothing was measured, so nothing is claimed.
    assert!(!text.contains("peak_rss_bytes"));
    assert!(!text.contains("cpu_nanos"));
    assert_eq!(back.peak_rss_bytes, None);
    assert_eq!(back.cpu, None);
}

/// An unsupported row round-trips without acquiring a time.
#[test]
fn test_an_unsupported_row_round_trips_without_a_time() {
    let original = row(
        "msolve",
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        0,
    );
    let text = original.to_json().to_json();
    assert!(
        !text.contains("wall_nanos\": 0"),
        "an unsupported row must not carry a zero time"
    );
    let back =
        CompetitiveRecord::from_json(&Json::parse(&text).expect("valid")).expect("round trips");
    assert_eq!(back.wall, None);
    assert_eq!(back.outcome.tag(), "unsupported");
    assert!(!back.is_timing_evidence());
}

/// A failed row round-trips and keeps its failure visible.
#[test]
fn test_a_failed_row_round_trips() {
    let original = row(
        "groebner.jl",
        RunStatus::Failed(RunFailure::Unavailable {
            binary: "julia".to_string(),
            reason: "No such file or directory".to_string(),
        }),
        0,
    );
    let text = original.to_json().to_json();
    let back =
        CompetitiveRecord::from_json(&Json::parse(&text).expect("valid")).expect("round trips");
    assert_eq!(back.outcome.tag(), "failed");
    assert!(back.outcome.instead_of_a_time().is_some());
}

/// A speedup is computed between two answered rows on the same problem, task and environment.
#[test]
fn test_a_speedup_is_computed_between_equivalent_answered_rows() {
    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", answered(8), 400));
    board.add(row("singular", answered(8), 1_600));

    let speedups = board.speedups("zeebra");
    assert_eq!(speedups.len(), 1);
    assert_eq!(speedups[0].subject, "singular");
    assert!(
        (speedups[0].ratio - 0.25).abs() < 1e-9,
        "{} -- Singular is four times slower, so its ratio over Zeebra is a quarter",
        speedups[0].ratio
    );
    assert_eq!(
        speedups[0].shared_invariants, 3,
        "dimension, leading monomials and cardinality were all compared"
    );
}

/// No speedup is computed against an unsupported, limit-stopped or failed row.
///
/// The protocol's headline rule, at the one place a ratio is produced for this board.
#[test]
fn test_no_speedup_against_a_row_that_produced_no_answer() {
    for status in [
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        RunStatus::StoppedByLimit(LimitStop::WallClock {
            limit: Duration::from_secs(600),
            elapsed: Duration::from_secs(600),
        }),
        RunStatus::Failed(RunFailure::Incomplete {
            detail: "no marker".to_string(),
        }),
    ] {
        let mut board = CompetitiveBoard::new();
        board.add(row("zeebra", answered(8), 400));
        board.add(row("msolve", status.clone(), 600_000));
        assert!(
            board.speedups("zeebra").is_empty(),
            "a ratio was produced against {}",
            status.tag()
        );
    }
}

/// No speedup across different environments or different limits.
#[test]
fn test_no_speedup_across_environments_or_limits() {
    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", answered(8), 400));
    let mut elsewhere = row("singular", answered(8), 1_600);
    elsewhere.environment.machine = "laptop".to_string();
    board.add(elsewhere);
    assert!(board.speedups("zeebra").is_empty(), "different machines");

    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", answered(8), 400));
    let mut other_limits = row("singular", answered(8), 1_600);
    other_limits.limits = Limits::wall(Duration::from_secs(60));
    board.add(other_limits);
    assert!(board.speedups("zeebra").is_empty(), "different limits");
}

/// A ratio between two unchecked answers is reported as not publishable rather than dropped.
#[test]
fn test_an_unchecked_ratio_is_marked_rather_than_dropped() {
    let unchecked = || RunStatus::Complete(Answer::default());
    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", unchecked(), 400));
    board.add(row("singular", unchecked(), 1_600));

    let speedups = board.speedups("zeebra");
    assert_eq!(speedups.len(), 1);
    assert_eq!(speedups[0].shared_invariants, 0);

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("NOT PUBLISHABLE"),
        "an unchecked ratio must be marked: {}",
        markdown
    );
}

/// Loading the board and writing it back is a **fixed point**, even on damaged input.
///
/// The property a regenerable artifact needs and did not have. An older writer stored the
/// *rendered* outcome detail, so each `competitive --write` read it into a variant and wrote
/// it back one prefix longer — six stored rows reached `unsupported: unsupported: ...` that
/// way, and the damage grew on every regeneration rather than staying put.
///
/// Asserted from deliberately damaged input, because healing is the behaviour that matters:
/// the rows already on disk have to come out clean.
#[test]
fn test_loading_and_rewriting_is_a_fixed_point() {
    let damaged = row(
        "msolve",
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        0,
    );
    let mut json = damaged.to_json();
    // Damage it exactly the way the old writer did, twice over.
    if let Json::Object(fields) = &mut json {
        for (key, value) in fields.iter_mut() {
            if key == "outcome_detail" {
                let inner = value.as_str().unwrap_or_default().to_string();
                *value = Json::string(format!("unsupported: unsupported: {}", inner));
            }
        }
    }

    let once = CompetitiveRecord::from_json(&json).expect("reads damaged input");
    let healed = once.to_json().to_json();
    assert!(
        !healed.contains("unsupported: "),
        "the first rewrite must heal the prefix, not carry it: {}",
        healed
    );

    // And it is stable: a second pass changes nothing.
    let twice =
        CompetitiveRecord::from_json(&Json::parse(&healed).expect("valid")).expect("round trips");
    assert_eq!(
        twice.to_json().to_json(),
        healed,
        "load -> write must be a fixed point"
    );

    // The same must hold for the other two reconstruction variants, whose `Display` wraps
    // their payload where `Unsupported::Representation`'s does not.
    for status in [
        RunStatus::Failed(RunFailure::Reported {
            message: "no @gbsize marker was printed".to_string(),
        }),
        RunStatus::StoppedByLimit(LimitStop::ToolCap {
            detail: "20006072 live nonzero entries".to_string(),
        }),
    ] {
        let first = row("singular", status, 0).to_json().to_json();
        let reloaded = CompetitiveRecord::from_json(&Json::parse(&first).expect("valid"))
            .expect("round trips")
            .to_json()
            .to_json();
        assert_eq!(reloaded, first, "a rewrite must not re-wrap the detail");
    }

    // The rendering still carries exactly one prefix.
    let rendered = twice.outcome.instead_of_a_time().expect("no time");
    assert_eq!(rendered.matches("unsupported").count(), 1, "{}", rendered);
}

/// A stored outcome detail is **bare**, so a round trip does not double-prefix it.
///
/// The first 72 rows the board ever held read `unsupported: unsupported: characteristic ...`,
/// because `to_json` stored `instead_of_a_time`'s prefixed rendering and `from_json` read it
/// back into the variant's detail field, where the next render prefixed it again. The stored
/// form has to be the datum, not a rendering of it.
#[test]
fn test_a_stored_outcome_detail_does_not_double_prefix_on_a_round_trip() {
    let row = row(
        "msolve",
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        0,
    );
    let text = row.to_json().to_json();
    assert!(
        !text.contains("unsupported: "),
        "the stored detail must be bare: {}",
        text
    );

    let back =
        CompetitiveRecord::from_json(&Json::parse(&text).expect("valid")).expect("round trips");
    let rendered = back.outcome.instead_of_a_time().expect("there is no time");
    assert_eq!(
        rendered.matches("unsupported").count(),
        1,
        "re-rendering a read-back row must prefix exactly once: {}",
        rendered
    );
}

/// A startup floor is observed from the board, and a ratio against it is disqualified.
///
/// The measured case, reproduced: Singular's floor on the real sweep was 36.0 ms, and
/// `mq-planted-6` finished in 0.08 ms against Singular's 36.01 ms — an apparent **450x** that
/// is entirely the cost of starting Singular. The board must refuse to call that an engine
/// comparison, and must still **keep the row**, because it is the artifact that stops somebody
/// recomputing the 450x from the raw numbers later.
#[test]
fn test_a_ratio_against_a_startup_floor_is_not_an_engine_comparison() {
    let mut board = CompetitiveBoard::new();
    // Four Singular rows at its floor, plus one far above it: the shape the real sweep had.
    // Named after real corpus rungs, because the provenance gate (#518) refuses a problem
    // the corpus has no recorded ideal equivalence for and would mark these rows on that
    // instead of on the floor.
    for (name, zeebra_ms, singular_ms) in [
        ("katsura-4", 0.08, 36.01),
        ("katsura-5", 0.14, 36.04),
        ("katsura-6", 0.58, 36.05),
        ("katsura-7", 0.55, 36.08),
        ("katsura-8", 29963.0, 7290.0),
    ] {
        board.add(named_row(name, "zeebra", answered(8), zeebra_ms));
        board.add(named_row(name, "singular", answered(8), singular_ms));
    }

    let floor = board
        .startup_floor("singular")
        .expect("five answered rows is enough to observe a floor");
    assert!(
        (floor.as_secs_f64() * 1e3 - 36.01).abs() < 0.001,
        "{:?} is not Singular's 36.0 ms floor",
        floor
    );

    // Asked from **Zeebra**'s side, which is how the report reads it, and the direction that
    // exposed the original bug: Zeebra runs in-process so its own floor is microseconds, and
    // measuring only the baseline against its own floor passed every ratio.
    let speedups = board.speedups("zeebra");
    let disqualified: Vec<&super::Speedup> = speedups
        .iter()
        .filter(|s| !s.is_engine_comparison())
        .collect();
    assert_eq!(
        disqualified.len(),
        4,
        "the four rows where Singular sits at its own floor must all be disqualified"
    );
    for speedup in &disqualified {
        assert!(!speedup.is_publishable());
        assert!(speedup.floor_multiple.unwrap() < 2.0);
    }

    // The one real row survives: Singular's wall there is 200x its floor.
    let real: Vec<&super::Speedup> = speedups
        .iter()
        .filter(|s| s.is_engine_comparison())
        .collect();
    assert_eq!(real.len(), 1);
    assert_eq!(real[0].problem, "katsura-8");
    assert!(real[0].is_publishable());
    assert!(
        (real[0].ratio - 29963.0 / 7290.0).abs() < 1e-6,
        "from Zeebra's side the ratio is Zeebra's wall over Singular's: {}",
        real[0].ratio
    );
    assert!(real[0].floor_multiple.unwrap() > 100.0);

    // And the rows are still on the board, all ten of them.
    assert_eq!(board.rows().len(), 10);
    let markdown = board.to_markdown();
    assert!(
        markdown.contains("NOT AN ENGINE COMPARISON"),
        "the renderer must mark the disqualification: {}",
        markdown
    );
}

/// Too few rows to observe a floor yields none, and does not disqualify anything.
///
/// Refusing on absent evidence would silently drop every row of a library that has only been
/// measured once or twice, which is worse than letting a reader check.
#[test]
fn test_too_few_rows_to_observe_a_floor_disqualifies_nothing() {
    let mut board = CompetitiveBoard::new();
    board.add(named_row("a", "zeebra", answered(8), 1.0));
    board.add(named_row("a", "singular", answered(8), 36.0));
    assert_eq!(board.startup_floor("singular"), None);

    let speedups = board.speedups("zeebra");
    assert_eq!(speedups.len(), 1);
    assert_eq!(speedups[0].floor_multiple, None);
    assert!(
        speedups[0].is_engine_comparison(),
        "an unknown floor must not be read as a disqualification"
    );
}

/// A ratio on a problem the corpus has no equivalence for is refused in the cell, not dropped.
///
/// The gate the corpus states and nothing read (#518): `licenses_timing` and
/// `is_corroborated` had no consumer in the renderer, so a rung's provenance could not change
/// anything the board published. Unlike the startup floor, absent evidence here is a refusal —
/// it is visible, where dropping the row would not be.
#[test]
fn test_a_ratio_with_no_recorded_equivalence_is_refused_in_the_cell() {
    let mut board = CompetitiveBoard::new();
    board.add(named_row(
        "not-a-corpus-rung",
        "zeebra",
        answered(64),
        100.0,
    ));
    board.add(named_row(
        "not-a-corpus-rung",
        "singular",
        answered(64),
        400.0,
    ));

    let speedups = board.speedups("zeebra");
    assert_eq!(speedups.len(), 1, "the pair is still computed");
    assert_eq!(speedups[0].equivalence, None);
    assert!(!speedups[0].licenses_timing());
    assert!(!speedups[0].is_corroborated());
    assert!(
        !speedups[0].is_publishable(),
        "an engine comparison with agreeing invariants is still unpublishable without \
         recorded provenance"
    );
    assert!(
        speedups[0].is_engine_comparison() && speedups[0].shared_invariants > 0,
        "the other two gates pass, so provenance is the only thing refusing it"
    );

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("is not a corpus rung"),
        "the refusal names the problem\n{}",
        markdown
    );
    assert!(
        markdown.contains("| **none recorded** |"),
        "and the provenance column says there is none\n{}",
        markdown
    );
    assert!(
        markdown.contains("0.25x"),
        "the ratio is still rendered, so nobody recomputes it from the raw rows\n{}",
        markdown
    );
    assert!(
        markdown.contains("1 refused for want of a recorded ideal equivalence"),
        "and the summary counts it\n{}",
        markdown
    );
}

/// Two rungs over `2^64 - 353`, where Groebner.jl is the only external engine that reaches.
fn wide_rungs() -> Vec<CorpusEntry> {
    ["wide64-n1", "wide64-n2"]
        .into_iter()
        .map(|name| CorpusEntry {
            name,
            family: "wide64",
            rung: Rung::Easy,
            zero_dimensional: true,
            quotient_dimension: Some(5),
            equivalence: Equivalence::SoleComparand {
                tool: "Groebner.jl",
                reason: "2^64 - 353 is above every other engine's ceiling",
            },
            digests: &[],
        })
        .collect()
}

/// A sole-comparand ratio is published **with the fact stated**, which is the corpus's rule.
///
/// A field above `2^62` is the real case: Groebner.jl is the only external engine that reaches
/// it, so the agreement is two-way and nothing can name the odd one out. Before #518 such a row
/// rendered exactly like a three-engine Katsura row. The rungs are the caller's own, supplied
/// through [`CompetitiveBoard::with_corpus`].
#[test]
fn test_a_sole_comparand_ratio_is_published_with_the_fact_stated() {
    let mut board = CompetitiveBoard::new().with_corpus(wide_rungs());
    for problem in ["wide64-n1", "wide64-n2"] {
        board.add(named_row(problem, "zeebra", answered(5), 4_000.0));
        board.add(named_row(problem, "groebner.jl", answered(5), 1_000.0));
    }

    let speedups = board.speedups("zeebra");
    assert_eq!(speedups.len(), 2);
    for speedup in &speedups {
        assert!(
            speedup.licenses_timing(),
            "one engine still licenses a ratio"
        );
        assert!(!speedup.is_corroborated(), "nothing triangulates it");
        assert!(
            speedup.is_publishable(),
            "publishable, with the fact stated"
        );
    }

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("sole-comparand (Groebner.jl)"),
        "the provenance column names the one engine\n{}",
        markdown
    );
    assert!(
        markdown.contains("NOT CORROBORATED"),
        "and the cell states the fact beside the ratio\n{}",
        markdown
    );
    assert!(
        markdown.contains("2 resting on a sole comparand and therefore uncorroborated"),
        "and the summary counts them among the publishable\n{}",
        markdown
    );
}

/// A board without the caller's corpus refuses those rows, and the public ladder still applies
/// to a board that has one.
#[test]
fn test_a_callers_corpus_extends_the_ladder_without_replacing_it() {
    let mut bare = CompetitiveBoard::new();
    let mut extended = CompetitiveBoard::new().with_corpus(wide_rungs());
    for board in [&mut bare, &mut extended] {
        board.add(named_row("wide64-n1", "zeebra", answered(5), 4_000.0));
        board.add(named_row("wide64-n1", "groebner.jl", answered(5), 1_000.0));
        board.add(named_row("katsura-4", "zeebra", answered(5), 4_000.0));
        board.add(named_row("katsura-4", "groebner.jl", answered(5), 1_000.0));
    }
    let licensed = |board: &CompetitiveBoard| -> Vec<String> {
        board
            .speedups("zeebra")
            .into_iter()
            .filter(|speedup| speedup.licenses_timing())
            .map(|speedup| speedup.problem)
            .collect()
    };
    assert_eq!(licensed(&bare), vec!["katsura-4".to_string()]);
    let mut both = licensed(&extended);
    both.sort();
    assert_eq!(both, vec!["katsura-4".to_string(), "wide64-n1".to_string()]);
}

/// A family no external engine can represent is refused by name, with the corpus's reason.
///
/// No ladder rung is `NoComparand` today — #386 moved the last of them to `SoleComparand` —
/// so the variant is exercised directly. It is the one the gate exists for: a refusal that
/// never fires on the current corpus still has to be the behaviour when a rung needs it.
#[test]
fn test_a_family_with_no_comparand_is_refused_by_name() {
    let unpublishable = super::Speedup {
        problem: "a-254-bit-family".to_string(),
        task: Task::ReducedGrobnerBasis,
        baseline: "zeebra".to_string(),
        subject: "singular".to_string(),
        ratio: 7.0,
        shared_invariants: 2,
        floor_multiple: Some(500.0),
        equivalence: Some(super::Equivalence::NoComparand {
            reason: "no surveyed engine reaches a 254-bit prime",
        }),
    };

    assert!(!unpublishable.licenses_timing());
    assert!(!unpublishable.is_publishable());
    let cell = super::verdict_cell(&unpublishable);
    assert!(
        cell.contains("NOT PUBLISHABLE")
            && cell.contains("no surveyed engine reaches a 254-bit prime"),
        "the refusal carries the corpus's own reason: {}",
        cell
    );
    assert_eq!(super::provenance_cell(&unpublishable), "no-comparand");
}

/// Rows from `tools/bench-job scoreboard` (#969) load and render; the Python test pins the same fixture.
#[test]
fn test_bench_job_scoreboard_rows_load_and_render() {
    let text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tools/test/fixtures/bench-job-competitive.json"
    ));
    let board = CompetitiveBoard::load(&Json::parse(text).expect("valid")).expect("loads");
    assert_eq!(board.rows().len(), 2);
    let (zeebra, msolve) = (&board.rows()[0], &board.rows()[1]);
    assert_eq!(zeebra.outcome, Outcome::Complete);
    assert_eq!(zeebra.wall, Some(Duration::from_millis(1_100)));
    assert_eq!(msolve.library, "msolve");
    assert_eq!(msolve.wall, Some(Duration::from_millis(2_050)));
    // #1019: the competitor row pairs with the scored Zeebra row and both carry the
    // reference's invariants, so the pair has invariants to agree on.
    assert!(
        zeebra.comparable_with(msolve),
        "rows of one job pair on the board"
    );
    assert_eq!(zeebra.agreed_timing_invariants(msolve), 2);
    assert_eq!(
        zeebra.verification.as_ref().map(|v| v.shared_invariants),
        Some(2)
    );
    assert!(board.to_markdown().contains("katsura-4"));
}

/// The board round-trips through its history form, contract and count included.
#[test]
fn test_the_board_round_trips_through_its_history_form() {
    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", answered(8), 400));
    board.add(row("singular", answered(8), 1_600));

    let json = board.to_json();
    assert_eq!(
        json.get("contract").and_then(Json::as_str),
        Some(COMPETITIVE_HISTORY_CONTRACT)
    );
    assert_eq!(json.get("row_count").and_then(Json::as_int), Some(2));

    let text = json.to_json();
    let back = CompetitiveBoard::load(&Json::parse(&text).expect("valid")).expect("loads");
    assert_eq!(back.rows().len(), 2);
    let order: Vec<&str> = back.rows().iter().map(|row| row.library.as_str()).collect();
    assert_eq!(
        order,
        ["zeebra", "singular"],
        "insertion order is preserved"
    );
}

/// The rendered table names the missing capability where a time would be.
#[test]
fn test_the_table_names_the_missing_capability_instead_of_a_time() {
    let mut board = CompetitiveBoard::new();
    board.add(row("zeebra", answered(8), 400));
    board.add(row(
        "msolve",
        RunStatus::Unsupported(Unsupported::Characteristic {
            characteristic: 1 << 61,
            supported_below: 1 << 31,
        }),
        0,
    ));

    let markdown = board.to_markdown();
    assert!(markdown.contains("## katsura"), "grouped by family");
    assert!(
        markdown.contains("unsupported: characteristic"),
        "{}",
        markdown
    );
    assert!(
        markdown.contains("| — |"),
        "an absent time renders as an em dash, not a zero"
    );
    assert!(markdown.contains("katsura-8"));
}

/// An empty board renders as an empty board rather than as a table of nothing.
#[test]
fn test_an_empty_board_says_so() {
    let markdown = CompetitiveBoard::new().to_markdown();
    assert!(markdown.contains("No rows yet"));
    assert!(!markdown.contains("| problem |"));
}

/// Two rows built from different source commits are not comparable, so a re-measure after a
/// change to the engine never ratios the new build against the old one.
#[test]
fn test_a_different_commit_is_not_comparable() {
    let before = named_row("p1", "zeebra", answered(64), 100.0);
    let mut after = named_row("p1", "zeebra", answered(64), 50.0);
    after.environment.commit = "cafef00d".to_string();

    assert!(!before.comparable_with(&after), "different source commits");

    // And the board does not pair across them: with one comparand at each commit, only the
    // one sharing the baseline's commit produces a ratio.
    let mut board = CompetitiveBoard::new();
    board.add(before);
    board.add(named_row("p1", "singular", answered(64), 400.0));
    let mut other_commit = named_row("p1", "singular", answered(64), 400.0);
    other_commit.environment.commit = "cafef00d".to_string();
    board.add(other_commit);
    assert_eq!(board.speedups("zeebra").len(), 1);
}

/// A ratio against a comparand that is recorded but not authoritative says so in the cell and
/// is counted apart from the conclusions, so the board cannot be read as if it were one.
#[test]
fn test_a_non_authoritative_comparand_is_marked_and_counted() {
    let mut board = CompetitiveBoard::new();
    // Each library needs four answered rows before it has a floor at all, and the compared
    // rows must sit far above it or the floor gate is what marks them instead.
    for problem in ["katsura-4", "katsura-5", "katsura-6", "katsura-7"] {
        board.add(named_row(problem, "zeebra", answered(64), 0.1));
        board.add(named_row(problem, "singular", answered(64), 0.1));
        board.add(named_row(problem, "sagebrush", answered(64), 0.1));
    }
    for problem in ["cyclic-4", "cyclic-5", "cyclic-6", "cyclic-7"] {
        board.add(named_row(problem, "zeebra", answered(64), 5_000.0));
        board.add(named_row(problem, "singular", answered(64), 1_000.0));
        board.add(named_row(problem, "sagebrush", answered(64), 1_000.0));
    }

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("NOT AUTHORITATIVE"),
        "a sagebrush ratio is marked in its own cell\n{}",
        markdown
    );
    assert!(
        markdown.contains("4 against a comparand that is not authoritative"),
        "and counted in the summary\n{}",
        markdown
    );
    assert!(
        !markdown.contains("| singular | 4 | 4 |\n| singular"),
        "the singular rows are untouched"
    );
}

/// Two rows taken under different measurement policies are not comparable, so a row measured
/// one-per-process is never ratioed against one measured many-per-process.
#[test]
fn test_a_different_measurement_policy_is_not_comparable() {
    let warm = named_row("p1", "singular", answered(64), 40.0);
    let mut cold = named_row("p1", "singular", answered(64), 40.0);
    cold.environment.policy = "60 s wall, 1 worker, one row per process".to_string();

    assert!(
        warm.comparable_with(&warm.clone()),
        "a row is comparable with itself"
    );
    assert!(
        !warm.comparable_with(&cold),
        "the policy differs, so these are two different measurements"
    );

    // And the board does not pair across the two, which is what doubled its pair count.
    let mut board = CompetitiveBoard::new();
    board.add(named_row("p1", "zeebra", answered(64), 1.0));
    board.add(warm);
    board.add(cold);
    assert_eq!(
        board.speedups("zeebra").len(),
        1,
        "only the row sharing zeebra's policy pairs with it"
    );
}

/// The board names the libraries it holds and how many rows each answered, so a short roster
/// is visible rather than inferred from the table.
#[test]
fn test_the_markdown_states_its_roster() {
    let mut board = CompetitiveBoard::new();
    board.add(named_row("p1", "zeebra", answered(64), 1.0));
    board.add(named_row("p1", "singular", answered(64), 40.0));
    board.add(named_row("p2", "zeebra", answered(64), 2.0));
    board.add(named_row(
        "p2",
        "singular",
        RunStatus::Failed(RunFailure::Unavailable {
            binary: "Singular".to_string(),
            reason: "not on PATH".to_string(),
        }),
        0.0,
    ));

    let markdown = board.to_markdown();
    assert!(markdown.contains("## Roster"), "{}", markdown);
    assert!(
        markdown.contains("| zeebra | 2 | 2 |"),
        "zeebra answered both of its rows\n{}",
        markdown
    );
    assert!(
        markdown.contains("| singular | 2 | 1 |"),
        "singular answered one of two\n{}",
        markdown
    );
}

/// An engine that was never reachable is counted as a library with zero answers, so a run
/// that silently lost an engine cannot read as a run that never had it.
#[test]
fn test_an_unavailable_engine_is_a_roster_row_with_no_answers() {
    let mut board = CompetitiveBoard::new();
    board.add(named_row("p1", "zeebra", answered(64), 1.0));
    board.add(named_row(
        "p1",
        "msolve",
        RunStatus::Failed(RunFailure::Unavailable {
            binary: "msolve".to_string(),
            reason: "not on PATH".to_string(),
        }),
        0.0,
    ));

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("| msolve | 1 | 0 |"),
        "an unreachable engine is on the roster at zero answers\n{}",
        markdown
    );
}

/// The speedup section counts what its own gates excluded, so a reader sees how many ratios
/// the floor rule and the invariant rule removed rather than only the survivors.
#[test]
fn test_the_speedup_summary_counts_its_exclusions() {
    let mut board = CompetitiveBoard::new();
    // Four pairs where the comparand sits on its floor, which is what defines the floor.
    // Distinct first letters at a common length, because `named_row`'s digest perturbation
    // is a function of the name's length and first byte — same-shaped names collide into one
    // problem and the board then cross-compares every pairing of them.
    for problem in ["katsura-4", "katsura-5", "katsura-6", "katsura-7"] {
        board.add(named_row(problem, "zeebra", answered(64), 0.05));
        board.add(named_row(problem, "singular", answered(64), 36.0));
    }
    // One pair far above it, and one inside the noise band.
    board.add(named_row("cyclic-5", "zeebra", answered(64), 29_963.0));
    board.add(named_row("cyclic-5", "singular", answered(64), 7_291.0));
    board.add(named_row("cyclic-6", "zeebra", answered(64), 1_000.0));
    board.add(named_row("cyclic-6", "singular", answered(64), 1_050.0));

    let markdown = board.to_markdown();
    assert!(
        markdown.contains("6 pairs"),
        "every pair is counted\n{}",
        markdown
    );
    assert!(
        markdown.contains("4 disqualified by the startup floor"),
        "the floor exclusions are counted\n{}",
        markdown
    );
    assert!(
        markdown.contains("1 inside the 20% noise band"),
        "a ratio too close to 1 to carry a conclusion is counted\n{}",
        markdown
    );
}

/// A malformed row is refused by name rather than silently skipped.
#[test]
fn test_a_malformed_row_is_refused_by_name() {
    let history = Json::object([(
        "rows",
        Json::Array(vec![Json::object([("schema", Json::int(1))])]),
    )]);
    match CompetitiveBoard::load(&history) {
        Err(super::BoardError::MalformedRow { field }) => assert_eq!(field, "problem"),
        other => panic!("expected a named malformed field, got {:?}", other),
    }
    assert!(matches!(
        CompetitiveBoard::load(&Json::object([("schema", Json::int(1))])),
        Err(super::BoardError::MalformedRow { field: "rows" })
    ));
}

/// Durations and byte counts render in readable units, and absence renders as an em dash.
#[test]
fn test_cells_render_in_readable_units() {
    assert_eq!(duration_cell(None), "—");
    assert_eq!(duration_cell(Some(Duration::from_millis(12))), "12.0 ms");
    assert_eq!(duration_cell(Some(Duration::from_secs(90))), "90.00 s");
    assert_eq!(bytes_cell(None), "—");
    assert_eq!(bytes_cell(Some(512)), "512 B");
    assert_eq!(bytes_cell(Some(2 << 20)), "2.0 MB");
    assert_eq!(bytes_cell(Some(3 << 30)), "3.00 GB");
}
