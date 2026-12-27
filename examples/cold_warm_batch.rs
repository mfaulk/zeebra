//! Cold solves against one learned trace and its applies, to a verified point (#1991).
//!
//! cargo run --release --example cold_warm_batch -- ARM --workers W [--attribute] < INPUT
//!
//! `ARM` is `cold` (conventional F4, the engine a trace is learned from), `cold-adaptive` (the
//! default engine, as a control on the baseline), `warm` (learn on the first system, apply to the
//! rest under the randomized output check), `warm-exact` (the same under the exact certificate) or
//! `trace-bytes` (learn on the first system and print the trace's heap bytes; not a timing arm).
//! Every arm runs grevlex F4, FGLM and the search, and answers with a point checked against the
//! original generators, or with the absence of one. `--attribute` runs each accepted output check
//! a second time under its own clock, so the process wall of such a run is not an arm's wall.
//!
//! INPUT is whitespace-separated integers: the characteristic and the arity, then any number of
//! systems, each a seed followed by research/1990-round-replay's encoding (the equation count;
//! each equation its term count, then a coefficient and an exponent vector per term). One JSON
//! line per system, then one for the process. research/1991-cold-warm has the runner.

use std::{
    alloc::{GlobalAlloc, Layout, System},
    sync::atomic::{AtomicBool, AtomicIsize, Ordering},
    time::{Duration, Instant},
};

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::{KoalaBear, Zp18446744069414584321 as Goldilocks, Zp2147483647},
    grobner::{
        classify_ideal, fglm_to_lex_with_options, randomized_output_check, solve_from_lex_basis,
        solve_one_reported, transform::satisfies, F4Options, F4Parallel, FglmOptions,
        OutputCheckOutcome, ParallelForward, ParallelSymbolic, ReplayCheck, ReplayOutcome,
        ReplayTrace, SolveOptions, SolveOutcome, SolveStages, SolveStrategy,
    },
    KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// Counts live heap bytes while `COUNTING` is set, which only `trace-bytes` does. Not
/// `support/tracking_allocator.rs`, which counts on every call: a timing arm pays one load here.
struct Counting;
static COUNTING: AtomicBool = AtomicBool::new(false);
static LIVE: AtomicIsize = AtomicIsize::new(0);

// SAFETY: every call is forwarded to `System` unchanged; the counter is read only.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            LIVE.fetch_add(layout.size() as isize, Ordering::Relaxed);
        }
        System.alloc(layout)
    }

    unsafe fn dealloc(&self, pointer: *mut u8, layout: Layout) {
        if COUNTING.load(Ordering::Relaxed) {
            LIVE.fetch_sub(layout.size() as isize, Ordering::Relaxed);
        }
        System.dealloc(pointer, layout)
    }

    unsafe fn realloc(&self, pointer: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            LIVE.fetch_add(size as isize - layout.size() as isize, Ordering::Relaxed);
        }
        System.realloc(pointer, layout, size)
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

type System_<const N: usize, F> = Vec<MultivariatePolynomial<N, F>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Arm {
    Cold,
    ColdAdaptive,
    Warm,
    WarmExact,
}

/// What a solve established. Coordinates are in decimal.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Answer {
    Point(Vec<String>),
    NoBaseFieldPoint,
    Inconsistent,
}

/// What one apply did beside its answer.
#[derive(Clone, Debug)]
struct Applied {
    /// Why the replay was abandoned for a full run, if it was.
    fallback: Option<String>,
    rounds: usize,
    forward_products: usize,
    backward_products: usize,
    check_products: u64,
    /// The accepted output check run again under its own clock (`--attribute`).
    check: Option<Duration>,
}

#[derive(Clone, Debug)]
struct Solved {
    seed: u64,
    role: &'static str,
    answer: Answer,
    /// The basis computation: full F4, the learning run, or the apply with its check and fallback.
    basis: Duration,
    stages: SolveStages,
    /// From the generators to the answer, the point's substitution included.
    total: Duration,
    applied: Option<Applied>,
}

fn solve_options(arm: Arm, workers: usize) -> SolveOptions {
    let f4 = match arm {
        Arm::ColdAdaptive => F4Options::recommended(),
        Arm::WarmExact => F4Options::conventional().configured(|o| o.verification.certify = true),
        Arm::Cold | Arm::Warm => F4Options::conventional(),
    };
    let f4 = f4.configured(|o| {
        o.parallel = if workers == 1 {
            F4Parallel::baseline()
        } else {
            F4Parallel {
                forward: ParallelForward::Auto {
                    max_workers: workers,
                },
                symbolic: ParallelSymbolic::Auto {
                    max_workers: workers,
                },
            }
        }
    });
    let mut fglm = FglmOptions::recommended();
    fglm.border_batch.workers = fglm.border_batch.workers.min(workers);
    fglm.wiedemann_workers = fglm.wiedemann_workers.min(workers);
    fglm.dependence_workers = fglm.dependence_workers.min(workers);
    SolveOptions {
        strategy: SolveStrategy::GrevlexF4ThenFglm,
        f4,
        fglm,
        measure_stages: true,
        ..SolveOptions::default()
    }
}

fn answer<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    outcome: SolveOutcome<N, F>,
) -> Answer {
    match outcome {
        SolveOutcome::Point(point) => {
            assert!(satisfies(system, &point), "an unverified point");
            Answer::Point(point.iter().map(|x| x.to_string()).collect())
        }
        SolveOutcome::NoBaseFieldPoint => Answer::NoBaseFieldPoint,
        SolveOutcome::Inconsistent => Answer::Inconsistent,
    }
}

/// One cold solve by the library's entry point.
fn cold<const N: usize, F: KnownOrder>(
    seed: u64,
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
) -> Solved {
    let started = Instant::now();
    let mut rng = StdRng::seed_from_u64(seed);
    let (outcome, statistics) = solve_one_reported(system, &mut rng, options);
    let total = started.elapsed();
    let stages = statistics.stages.expect("measured stages");
    Solved {
        seed,
        role: "cold",
        answer: answer(system, outcome.expect("a cold solve")),
        basis: stages.basis,
        stages,
        total,
        applied: None,
    }
}

/// The pipeline's second half, from a grevlex basis already in hand: what the library's entry
/// point does after its own basis, with the same options and the same seeded search.
fn finish<const N: usize, F: KnownOrder>(
    seed: u64,
    system: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
) -> (Answer, SolveStages) {
    assert!(
        classify_ideal(basis, GREVLEX).is_finite_dimensional(),
        "not zero-dimensional"
    );
    let fglm = FglmOptions {
        measure_stages: true,
        ..options.fglm
    };
    let (lex, conversion) = fglm_to_lex_with_options(basis, GREVLEX, &fglm).expect("a conversion");
    let mut rng = StdRng::seed_from_u64(seed);
    let (outcome, statistics) =
        solve_from_lex_basis(&lex, system, options, &mut rng).expect("a search");
    let stages = statistics
        .stages
        .unwrap_or_default()
        .with_conversion(&conversion.timings);
    (answer(system, outcome), stages)
}

/// The learning run: a cold solve whose basis computation also records the trace.
fn learn<const N: usize, F: KnownOrder>(
    seed: u64,
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
) -> (Solved, ReplayTrace<N>) {
    let started = Instant::now();
    let (basis, trace) = ReplayTrace::learn(system, GREVLEX, &options.f4).expect("a learning run");
    let spent = started.elapsed();
    let (answer, stages) = finish(seed, system, &basis, options);
    let solved = Solved {
        seed,
        role: "learn",
        answer,
        basis: spent,
        stages,
        total: started.elapsed(),
        applied: None,
    };
    (solved, trace)
}

/// One warm solve: the trace applied, its output checked, and a full run if either refuses.
fn apply<const N: usize, F: KnownOrder>(
    trace: &ReplayTrace<N>,
    seed: u64,
    system: &[MultivariatePolynomial<N, F>],
    options: &SolveOptions,
    attribute: bool,
) -> Solved {
    let started = Instant::now();
    let outcome = trace
        .apply(system, GREVLEX, &options.f4, ReplayCheck::new(seed))
        .expect("an apply");
    let spent = started.elapsed();
    let (basis, fallback, repetitions, replay) = match outcome {
        ReplayOutcome::Replayed(result) => {
            let repetitions = match result.guarantee.output_check {
                OutputCheckOutcome::Accepted { repetitions } => Some(repetitions),
                _ => None,
            };
            (result.basis, None, repetitions, result.statistics)
        }
        ReplayOutcome::FellBack {
            basis,
            reason,
            replay,
            ..
        } => (basis, Some(format!("{reason:?}")), None, replay),
    };
    let mut applied = Applied {
        fallback,
        rounds: replay.rounds,
        forward_products: replay.forward_products,
        backward_products: replay.backward_products,
        check_products: replay.check_products,
        check: None,
    };
    let (answer, stages) = finish(seed, system, &basis, options);
    let total = started.elapsed();
    // After the answer, so the second run of the check is in no stage and in no total.
    if let (true, Some(repetitions)) = (attribute, repetitions) {
        let again = Instant::now();
        let report = randomized_output_check(system, &basis, GREVLEX, seed, repetitions);
        applied.check = Some(again.elapsed());
        assert!(report.accepted && report.products == applied.check_products);
    }
    Solved {
        seed,
        role: "apply",
        answer,
        basis: spent,
        stages,
        total,
        applied: Some(applied),
    }
}

/// The arm over `systems` in order, and the number of applies that fell back.
fn batch<const N: usize, F: KnownOrder>(
    arm: Arm,
    systems: &[(u64, System_<N, F>)],
    workers: usize,
    attribute: bool,
    mut each: impl FnMut(&Solved),
) -> usize {
    let options = solve_options(arm, workers);
    let mut fallbacks = 0;
    match arm {
        Arm::Cold | Arm::ColdAdaptive => {
            for (seed, system) in systems {
                each(&cold(*seed, system, &options));
            }
        }
        Arm::Warm | Arm::WarmExact => {
            let (first, rest) = systems.split_first().expect("a system to learn on");
            let (solved, trace) = learn(first.0, &first.1, &options);
            each(&solved);
            for (seed, system) in rest {
                let solved = apply(&trace, *seed, system, &options, attribute);
                fallbacks += usize::from(solved.applied.as_ref().unwrap().fallback.is_some());
                each(&solved);
            }
        }
    }
    fallbacks
}

fn read<const N: usize, F: KnownOrder>(it: &mut impl Iterator<Item = u64>) -> System_<N, F> {
    (0..it.next().expect("an equation count"))
        .map(|_| {
            let pairs: Vec<_> = (0..it.next().expect("a term count"))
                .map(|_| {
                    let c = F::new(it.next().expect("a coefficient"));
                    let mut e = [0; N];
                    for x in &mut e {
                        *x = u32::try_from(it.next().expect("an exponent")).unwrap();
                    }
                    (c, Monomial::new(&e))
                })
                .collect();
            MultivariatePolynomial::new(&pairs)
        })
        .collect()
}

fn ms(d: Duration) -> String {
    format!("{:.3}", d.as_secs_f64() * 1e3)
}

fn line(solved: &Solved) -> String {
    let (outcome, point) = match &solved.answer {
        Answer::Point(point) => ("point", format!("[\"{}\"]", point.join("\",\""))),
        Answer::NoBaseFieldPoint => ("no-base-field-point", String::from("null")),
        Answer::Inconsistent => ("inconsistent", String::from("null")),
    };
    let s = &solved.stages;
    let mut out = format!(
        "{{\"seed\":{},\"role\":\"{}\",\"outcome\":\"{outcome}\",\"point\":{point},\
         \"total_ms\":{},\"basis_ms\":{},\"operators_ms\":{},\"sequence_ms\":{},\
         \"dependence_ms\":{},\"extraction_ms\":{},\"verify_ms\":{}",
        solved.seed,
        solved.role,
        ms(solved.total),
        ms(solved.basis),
        ms(s.operators),
        ms(s.sequence),
        ms(s.dependence),
        ms(s.extraction),
        ms(s.check),
    );
    if let Some(a) = &solved.applied {
        let fallback = a
            .fallback
            .as_ref()
            .map_or(String::from("null"), |reason| format!("\"{reason}\""));
        let check = a.check.map_or(String::from("null"), ms);
        out += &format!(
            ",\"fallback\":{fallback},\"rounds\":{},\"forward_products\":{},\
             \"backward_products\":{},\"check_products\":{},\"check_ms\":{check}",
            a.rounds, a.forward_products, a.backward_products, a.check_products
        );
    }
    out + "}"
}

fn run<const N: usize, F: KnownOrder>(
    arm: &str,
    workers: usize,
    attribute: bool,
    it: &mut impl Iterator<Item = u64>,
    started: Instant,
) {
    let mut systems = Vec::new();
    while let Some(seed) = it.next() {
        systems.push((seed, read::<N, F>(it)));
    }
    assert!(!systems.is_empty(), "no system");
    let parsed = started.elapsed();
    if arm == "trace-bytes" {
        let options = solve_options(Arm::Warm, workers).f4;
        COUNTING.store(true, Ordering::Relaxed);
        let before = LIVE.load(Ordering::Relaxed);
        let (basis, trace) = ReplayTrace::learn(&systems[0].1, GREVLEX, &options).unwrap();
        drop(basis);
        let retained = LIVE.load(Ordering::Relaxed) - before;
        let copy = trace.clone();
        let cloned = LIVE.load(Ordering::Relaxed) - before - retained;
        COUNTING.store(false, Ordering::Relaxed);
        let work = trace.learned_work();
        drop(copy);
        println!(
            "{{\"arm\":\"trace-bytes\",\"seed\":{},\"retained_bytes\":{retained},\
             \"clone_bytes\":{cloned},\"rounds\":{},\"barren_rounds\":{},\"rows\":{},\
             \"zero_rows\":{},\"forward_products\":{},\"zero_row_products\":{}}}",
            systems[0].0,
            work.rounds,
            work.barren_rounds,
            work.rows,
            work.zero_rows,
            work.forward_products,
            work.zero_row_products
        );
        return;
    }
    let kind = match arm {
        "cold" => Arm::Cold,
        "cold-adaptive" => Arm::ColdAdaptive,
        "warm" => Arm::Warm,
        "warm-exact" => Arm::WarmExact,
        other => panic!("unknown arm {other}"),
    };
    let fallbacks = batch(kind, &systems, workers, attribute, |solved| {
        println!("{}", line(solved))
    });
    println!(
        "{{\"arm\":\"{arm}\",\"workers\":{workers},\"instances\":{},\"fallbacks\":{fallbacks},\
         \"attributed\":{attribute},\"parse_ms\":{},\"process_ms\":{}}}",
        systems.len(),
        ms(parsed),
        ms(started.elapsed())
    );
}

fn main() {
    let started = Instant::now();
    let args: Vec<String> = std::env::args().skip(1).collect();
    let arm = args.first().expect("an arm").clone();
    let mut workers = 1;
    let mut attribute = false;
    let mut rest = args[1..].iter();
    while let Some(flag) = rest.next() {
        match flag.as_str() {
            "--workers" => workers = rest.next().expect("a count").parse().expect("a count"),
            "--attribute" => attribute = true,
            other => panic!("unknown flag {other}"),
        }
    }
    assert!(workers >= 1, "at least one worker");
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let mut it = text.split_whitespace().map(|s| s.parse::<u64>().unwrap());
    match (it.next().unwrap(), it.next().unwrap()) {
        (2130706433, 20) => run::<20, KoalaBear>(&arm, workers, attribute, &mut it, started),
        (2130706433, 21) => run::<21, KoalaBear>(&arm, workers, attribute, &mut it, started),
        (18446744069414584321, 11) => {
            run::<11, Goldilocks>(&arm, workers, attribute, &mut it, started)
        }
        (2147483647, 3) => run::<3, Zp2147483647>(&arm, workers, attribute, &mut it, started),
        shape => panic!("unsupported shape {shape:?}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type F = Zp2147483647;

    /// Three quadrics with eight solutions over the closure; the seed moves the constants only.
    fn instance(seed: u64) -> System_<3, F> {
        let text = [
            format!("x^2 + 5*y*z - {}", seed + 1),
            format!("y^2 + 7*x*z - {}", 2 * seed + 3),
            format!("z^2 + 9*x*y - {}", 3 * seed + 5),
        ];
        text.iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap())
            .collect()
    }

    /// The same leading monomials and none of the mixed terms, so the learned rows do not recur.
    fn diverging() -> System_<3, F> {
        ["x^2 - 11", "y^2 - 12", "z^2 - 13"]
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).unwrap())
            .collect()
    }

    fn family(seeds: std::ops::Range<u64>) -> Vec<(u64, System_<3, F>)> {
        seeds.map(|seed| (seed, instance(seed))).collect()
    }

    fn answers(arm: Arm, systems: &[(u64, System_<3, F>)]) -> (Vec<Solved>, usize) {
        let mut all = Vec::new();
        let fallbacks = batch(arm, systems, 1, false, |solved| all.push(solved.clone()));
        (all, fallbacks)
    }

    #[test]
    fn every_warm_answer_is_its_cold_answer() {
        let systems = family(0..16);
        let (cold, _) = answers(Arm::Cold, &systems);
        for arm in [Arm::Warm, Arm::WarmExact, Arm::ColdAdaptive] {
            let (other, fallbacks) = answers(arm, &systems);
            assert_eq!(fallbacks, 0, "{arm:?}");
            assert_eq!(other.len(), cold.len());
            for (a, b) in cold.iter().zip(&other) {
                assert_eq!((a.seed, &a.answer), (b.seed, &b.answer), "{arm:?}");
            }
        }
    }

    #[test]
    fn the_learning_run_answers_as_a_cold_run_does() {
        let systems = family(3..5);
        let (cold, _) = answers(Arm::Cold, &systems);
        let (warm, _) = answers(Arm::Warm, &systems);
        assert_eq!(cold[0].role, "cold");
        assert_eq!(warm[0].role, "learn");
        assert!(warm[0].applied.is_none());
        assert_eq!(warm[0].answer, cold[0].answer);
        assert_eq!(warm[1].role, "apply");
        assert!(warm[1].applied.as_ref().unwrap().fallback.is_none());
    }

    #[test]
    fn a_seed_without_a_point_is_a_negative_in_every_arm() {
        let systems = family(0..16);
        let (cold, _) = answers(Arm::Cold, &systems);
        let empty: Vec<usize> = (0..cold.len())
            .filter(|&i| cold[i].answer == Answer::NoBaseFieldPoint)
            .collect();
        let found = cold
            .iter()
            .filter(|s| matches!(s.answer, Answer::Point(_)))
            .count();
        assert!(!empty.is_empty() && found > 0, "{empty:?} {found}");
        assert_eq!(empty.len() + found, cold.len());
        for arm in [Arm::Warm, Arm::WarmExact, Arm::ColdAdaptive] {
            let (other, _) = answers(arm, &systems);
            for &i in &empty {
                assert_eq!(other[i].answer, Answer::NoBaseFieldPoint, "{arm:?} {i}");
            }
        }
        // Learned on a seed with no point, applied to seeds with one, and the reverse.
        let from = |first: usize| {
            let mut order = vec![systems[first].clone()];
            order.extend(systems.iter().filter(|s| s.0 != systems[first].0).cloned());
            let (warm, fallbacks) = answers(Arm::Warm, &order);
            assert_eq!(fallbacks, 0);
            for solved in &warm {
                let at = cold.iter().position(|c| c.seed == solved.seed).unwrap();
                assert_eq!(solved.answer, cold[at].answer);
            }
        };
        from(empty[0]);
        from((0..cold.len()).find(|i| !empty.contains(i)).unwrap());
    }

    #[test]
    fn a_divergence_falls_back_and_is_counted() {
        let mut systems = family(0..3);
        systems.insert(2, (99, diverging()));
        let (cold, _) = answers(Arm::Cold, &systems);
        for arm in [Arm::Warm, Arm::WarmExact] {
            let (warm, fallbacks) = answers(arm, &systems);
            assert_eq!(fallbacks, 1, "{arm:?}");
            let reasons: Vec<bool> = warm
                .iter()
                .map(|s| s.applied.as_ref().is_some_and(|a| a.fallback.is_some()))
                .collect();
            assert_eq!(reasons, [false, false, true, false], "{arm:?}");
            for (a, b) in cold.iter().zip(&warm) {
                assert_eq!(a.answer, b.answer, "{arm:?} seed {}", a.seed);
            }
            assert!(line(&warm[2]).contains("\"fallback\":\""), "{arm:?}");
            assert!(line(&warm[1]).contains("\"fallback\":null"), "{arm:?}");
        }
    }

    #[test]
    fn attribution_reruns_the_accepted_check_and_only_that() {
        let systems = family(0..3);
        let mut all = Vec::new();
        batch(Arm::Warm, &systems, 1, true, |solved| {
            all.push(solved.clone())
        });
        assert!(all[0].applied.is_none());
        for solved in &all[1..] {
            let applied = solved.applied.as_ref().unwrap();
            // The second run has its own clock, so its length is not held against a stage's.
            assert!(applied.check.is_some() && applied.check_products > 0);
        }
        let mut exact = Vec::new();
        batch(Arm::WarmExact, &systems, 1, true, |solved| {
            exact.push(solved.clone())
        });
        // The certificate replaces the randomized check, so there is nothing to run again.
        assert!(exact[1].applied.as_ref().unwrap().check.is_none());
    }

    #[test]
    fn the_wire_format_reads_seeded_systems() {
        let text = "2 1 5 0 0 0  1 2 0 0 1";
        let mut it = text.split_whitespace().map(|s| s.parse::<u64>().unwrap());
        let system = read::<3, F>(&mut it);
        assert_eq!(system.len(), 2);
        assert_eq!(system[0].terms().len(), 1);
        assert_eq!(
            system[1].terms().keys().next().unwrap().exponents(),
            [0, 0, 1]
        );
        assert_eq!(it.next(), None);
    }
}
