//! The live thread-cap check, run locally and in no GitHub job (`.config/nextest.toml`); the name
//! records where it began.
//!
//! #974 M33-Q thread high-water (plan §11.5, §12.1). One sampled test in its own binary, so the
//! only threads in the process are the harness's, the sampler and the solver's own; the checker's
//! own tests read no `/proc` and finish in microseconds.

use std::{
    sync::{
        atomic::{AtomicBool, Ordering::Relaxed},
        Arc,
    },
    time::Duration,
};
use zeebra::{
    fields::PrimeFieldElement64,
    grobner::{
        benchmark_systems::katsura, f4_reported, f4_signature_reported, F4Limits, F4Options,
        F4Parallel, ParallelForward, ParallelSymbolic, SignatureRoute,
    },
    MonomialOrder,
};

type Wide = PrimeFieldElement64<18446744073709551263>;
const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn tasks() -> usize {
    std::fs::read_dir("/proc/self/task").map_or(0, |d| d.count())
}

/// Threads of this process in state `R` (running or runnable), other than `own`. A thread blocked
/// on its team, as the caller is while the shipping F4's workers run, is not computing and is not
/// counted; the signature cascade's caller works beside its `team − 1` helpers and is.
fn running(own: &str) -> usize {
    let Ok(dir) = std::fs::read_dir("/proc/self/task") else {
        return 0;
    };
    dir.flatten()
        .filter(|t| t.file_name().to_str() != Some(own))
        .filter_map(|t| std::fs::read_to_string(t.path().join("stat")).ok())
        .filter(|stat| {
            stat.rsplit_once(") ")
                .is_some_and(|(_, rest)| rest.starts_with('R'))
        })
        .count()
}

/// While `body` runs, sampled every 50 µs and reduced by [`tally`]; and how many more threads are
/// alive once it has returned than before.
fn high_water(cap: usize, body: impl FnOnce()) -> (Tally, usize) {
    let before = tasks();
    let stop = Arc::new(AtomicBool::new(false));
    let flag = stop.clone();
    let sampler = std::thread::spawn(move || {
        let link = std::fs::read_link("/proc/thread-self").expect("thread-self");
        let own = link
            .file_name()
            .and_then(|n| n.to_str())
            .expect("tid")
            .to_string();
        let mut trace = Vec::new();
        while !flag.load(Relaxed) {
            trace.push(running(&own));
            std::thread::sleep(Duration::from_micros(50));
        }
        trace
    });
    body();
    stop.store(true, Relaxed);
    let trace = sampler.join().expect("sampler");
    (tally(cap, &trace), settled_excess(before))
}

/// Consecutive over-cap samples, spanning two sampling intervals, after which an excess is no longer
/// a spawn or join transient.
const PERSISTS: usize = 3;

/// A sampled trace of running-thread counts, reduced.
#[derive(Debug)]
struct Tally {
    /// Samples with two or more threads computing.
    parallel: usize,
    /// Samples with more than the cap.
    over: usize,
    /// Over-cap samples in runs of at least [`PERSISTS`].
    sustained: usize,
}

fn tally(cap: usize, trace: &[usize]) -> Tally {
    let parallel = trace.iter().filter(|&&n| n >= 2).count();
    let (mut over, mut sustained, mut run) = (0, 0, 0);
    for &n in trace.iter().chain([&0]) {
        if n > cap {
            over += 1;
            run += 1;
        } else {
            sustained += if run >= PERSISTS { run } else { 0 };
            run = 0;
        }
    }
    Tally {
        parallel,
        over,
        sustained,
    }
}

/// At most 1% of the parallel samples in a sustained excess over the cap, and at most 5% over it at
/// all. A caller spawning or joining its team is runnable beside it for a sample or two; a team
/// larger than the cap is over it for as long as it computes, and one that blocks often enough to
/// break every run is still caught by the 5%.
fn within_cap(t: &Tally) -> bool {
    t.sustained * 100 <= t.parallel && t.over * 20 <= t.parallel
}

/// Threads alive beyond `before`, once they have had up to a second to leave `/proc`: a joined
/// thread's task entry outlives the join by a moment, and a loaded runner stretches that moment.
fn settled_excess(before: usize) -> usize {
    let deadline = std::time::Instant::now() + Duration::from_secs(1);
    loop {
        let excess = tasks().saturating_sub(before);
        if excess == 0 || std::time::Instant::now() >= deadline {
            return excess;
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

fn capped(workers: usize) -> F4Options {
    (F4Options::default()).configured(|options| {
        options.limits = F4Limits {
            max_wall_time: Some(Duration::from_secs(3)),
            ..F4Limits::default()
        };
        options.parallel = F4Parallel {
            forward: ParallelForward::Auto {
                max_workers: workers,
            },
            symbolic: ParallelSymbolic::Auto {
                max_workers: workers,
            },
        };
    })
}

/// Fails unless a parallel phase was sampled, its samples were [`within_cap`], and no worker
/// outlived the call.
fn check(route: &str, cap: usize, (t, after): (Tally, usize)) {
    let Tally {
        parallel,
        over,
        sustained,
    } = t;
    eprintln!(
        "{route} cap {cap}: {over} of {parallel} parallel samples over the cap, {sustained} sustained"
    );
    assert!(
        parallel > 0,
        "{route}, cap {cap}: no parallel phase sampled; the cap was not exercised"
    );
    assert!(
        within_cap(&t),
        "{route}, cap {cap}: {over} of {parallel} parallel samples had more than {cap} threads \
         running, {sustained} of them for {PERSISTS} or more samples in a row"
    );
    assert_eq!(after, 0, "{route}, cap {cap}: workers outlived the call");
}

/// On the signature route and the shipping F4 no more threads compute at once than the caller's
/// cap (3 and 16 on Katsura-11, a 3 s slice of it), and no worker outlives the call.
#[test]
#[cfg_attr(not(target_os = "linux"), ignore = "samples threads through /proc")]
fn test_thread_high_water_stays_within_the_worker_cap() {
    let system = katsura::<11, Wide>();
    for cap in [3, 16] {
        let signature = high_water(cap, || {
            let (_, report) = f4_signature_reported(&system, GREVLEX, &capped(cap));
            assert_eq!(report.route, SignatureRoute::Signature);
            assert_eq!(report.workers, cap);
        });
        check("signature route", cap, signature);
        let shipping = high_water(cap, || {
            let _ = f4_reported(&system, GREVLEX, &capped(cap));
        });
        check("shipping F4", cap, shipping);
    }
}

/// A trace of `len` samples at `base` threads with `cap + 1` written over each `(start, width)`.
fn trace(len: usize, base: usize, cap: usize, spikes: &[(usize, usize)]) -> Vec<usize> {
    let mut trace = vec![base; len];
    for &(start, width) in spikes {
        trace[start..start + width].fill(cap + 1);
    }
    trace
}

/// The shape of #1237's failure: 1,264 parallel samples at cap 16 with 14 one-sample and 7
/// two-sample spikes, a caller briefly runnable beside its team as it spawns or joins it.
#[test]
fn test_spawn_and_join_transients_are_within_the_cap() {
    let cap = 16;
    let spikes: Vec<_> = (0..21)
        .map(|i| (30 + 60 * i, if i % 3 == 2 { 2 } else { 1 }))
        .collect();
    let t = tally(cap, &trace(1264, cap, cap, &spikes));
    assert_eq!((t.parallel, t.over, t.sustained), (1264, 28, 0));
    assert!(within_cap(&t), "{t:?} rejected");
}

/// A team one larger than the cap is a violation: for one run just over 1% of the parallel phase,
/// for the whole of it, or in runs too short to be sustained that add up to over 5% of it.
#[test]
fn test_a_sustained_excess_over_the_cap_is_caught() {
    let cap = 16;
    for spikes in [vec![(400, 13)], vec![(0, 1264)], vec![(1250, 14)]] {
        let t = tally(cap, &trace(1264, cap, cap, &spikes));
        assert!(!within_cap(&t), "{spikes:?}: {t:?} accepted");
    }
    let broken: Vec<_> = (0..421).map(|i| (3 * i, 2)).collect();
    let t = tally(cap, &trace(1264, cap, cap, &broken));
    assert_eq!(t.sustained, 0);
    assert!(!within_cap(&t), "{t:?} accepted");
}
