//! #1907: the signature call's remainder, split by stage.

use std::time::Duration;

use super::{sig_f4_reported, SigF4Options, SigF4Statistics, SignatureStages, SignatureTuning};
use crate::{fields::Zp32003, grobner::benchmark_systems::katsura, poly::MonomialOrder};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn options(workers: usize, pairs_team: bool, measure_stages: bool) -> SigF4Options {
    SigF4Options {
        workers,
        parallel_cascade: workers > 1,
        measure_stages,
        tuning: SignatureTuning {
            pairs_team,
            ..SignatureTuning::default()
        },
        ..SigF4Options::default()
    }
}

fn remainder(s: &SigF4Statistics) -> Duration {
    SignatureStages::remainder(s.total, s.symbolic + s.elimination + s.interreduction)
}

/// A measured serial call fills the five stages, they fit inside the call's remainder, and the
/// basis is the unmeasured call's.
#[test]
fn test_a_measured_serial_call_fills_the_remainder_stages() {
    let system = katsura::<7, Zp32003>();
    let (basis, s) = sig_f4_reported(&system, GREVLEX, &options(1, false, true));
    let r = s.remainder;
    for (name, stage) in [
        ("selection", r.selection),
        ("pairs", r.pairs),
        ("criteria", r.criteria),
        ("extraction", r.extraction),
        ("update", r.update),
    ] {
        assert!(stage > Duration::ZERO, "{name} is unread: {r:?}");
    }
    assert_eq!(r.pairs_team, Duration::ZERO);
    assert!(r.sum() <= remainder(&s), "{r:?} past {:?}", remainder(&s));
    let stages = s.signature_stages();
    assert_eq!(stages.elimination_setup, s.elimination_setup);
    assert_eq!(stages.elimination_settle, s.elimination_settle);
    assert!(stages.elimination_setup > Duration::ZERO);
    let (unmeasured, _) = sig_f4_reported(&system, GREVLEX, &options(1, false, false));
    assert_eq!(basis.unwrap(), unmeasured.unwrap());
}

/// Without `measure_stages` no per-query clock is read: the criteria stay inside the selection
/// and the pair loop, on the calling thread and on a team.
#[test]
fn test_an_unmeasured_call_reads_no_criteria_clock() {
    let system = katsura::<7, Zp32003>();
    for (workers, pairs_team) in [(1, false), (4, true)] {
        let (_, s) = sig_f4_reported(&system, GREVLEX, &options(workers, pairs_team, false));
        let r = s.remainder;
        assert_eq!(r.criteria, Duration::ZERO, "{workers} workers");
        assert!(r.pairs > Duration::ZERO && r.selection > Duration::ZERO);
        assert!(r.sum() <= remainder(&s));
    }
}

/// On a team the pair loop's wall is the calling thread's: the team's step is counted once, the
/// criteria take a share of it, and the stages still fit inside the remainder.
#[test]
fn test_a_team_pair_loop_is_attributed_by_wall() {
    let system = katsura::<7, Zp32003>();
    let (serial, _) = sig_f4_reported(&system, GREVLEX, &options(1, false, true));
    let (basis, s) = sig_f4_reported(&system, GREVLEX, &options(4, true, true));
    assert_eq!(basis.unwrap(), serial.unwrap());
    assert!(s.pairs_team_blocks > 0, "no block ran on the team");
    let r = s.remainder;
    assert!(r.pairs_team > Duration::ZERO, "{r:?}");
    assert!(r.criteria > Duration::ZERO, "{r:?}");
    assert!(r.pairs_team <= r.pairs + r.criteria, "{r:?}");
    assert!(r.sum() <= remainder(&s), "{r:?} past {:?}", remainder(&s));
}
