//! Conventional F4 on the Plonky3 Poseidon2 AIR chain, one basis per repetition (#1916).
//!
//! ```text
//! wide_ring_counts DIRECTORY HEIGHT|GUARD [--workers W] [--reps K] [--stages] [--point]
//! ```
//!
//! `--point` times the default one-point solve of a chain height instead of its basis (#2339).
//!
//! `GUARD` is `katsura7`, `katsura10`, `cyclic5`, `cyclic7` or `mq20`: narrow rings a wide-ring
//! change must not slow. `DIRECTORY` is not read for one.
//!
//! `DIRECTORY` holds `poseidon2_chain.json` and its trace; heights 1 to 4 are 314 to 1,208
//! variables. Prints one JSON line a repetition: the call's wall, a fingerprint of the returned
//! basis (FNV-1a over its terms in a canonical order; not the corpus's `reduced-basis-v1`), the
//! engine's always-on counters and, with `--stages`, the stage clocks. Built with
//! `research-wide-ring`, each line also carries the census of `grobner::wide_census`: the
//! full-width monomials each stage passed over and how many of their exponents were nonzero.

use std::{env, path::Path, time::Instant};
use zeebra::{
    fields::BabyBear,
    grobner::f4::{f4_reported, F4Options, F4Statistics, ParallelForward, ParallelSymbolic},
    grobner::{
        solve_one_with_options, F4Diagnostics, F4Parallel, F4Reduction, GradedEngine, SolveOptions,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

#[path = "support/air_chain_system.rs"]
mod air_chain_system;
use air_chain_system::{bound_chain, PUBLIC, WIDTH};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// FNV-1a over the basis: each element's `(variable, exponent)*` and coefficient per term, terms
/// sorted by exponent vector, elements sorted by their rendering.
fn fingerprint<const N: usize>(basis: &[MultivariatePolynomial<N, BabyBear>]) -> u64 {
    let mut elements: Vec<Vec<u8>> = basis
        .iter()
        .map(|p| {
            let mut terms: Vec<_> = p.terms().iter().collect();
            terms.sort_unstable_by(|a, b| a.0.exponents().cmp(b.0.exponents()));
            let mut out = Vec::new();
            for (monomial, coefficient) in terms {
                for (variable, &exponent) in monomial.exponents().iter().enumerate() {
                    if exponent != 0 {
                        out.extend((variable as u32).to_le_bytes());
                        out.extend(exponent.to_le_bytes());
                    }
                }
                out.extend(format!(":{coefficient};").bytes());
            }
            out
        })
        .collect();
    elements.sort_unstable();
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for byte in elements.iter().flat_map(|e| e.iter().chain(b"|")) {
        hash = (hash ^ u64::from(*byte)).wrapping_mul(0x0100_0000_01b3);
    }
    hash
}

fn stages_json(s: &F4Statistics) -> String {
    let r = &s.signature_stages;
    let ms = |d: std::time::Duration| d.as_secs_f64() * 1e3;
    let named = s.stages.sum() + r.sum();
    format!(
        ",\"total_ms\":{:.2},\"setup_ms\":{:.2},\"setup_sort_ms\":{:.2},\"selection_ms\":{:.2},\
         \"criteria_ms\":{:.2},\"symbolic_ms\":{:.2},\"construction_ms\":{:.2},\
         \"elimination_ms\":{:.2},\"extraction_ms\":{:.2},\"update_ms\":{:.2},\"pairs_ms\":{:.2},\
         \"interreduction_ms\":{:.2},\"other_ms\":{:.2}",
        ms(s.total),
        ms(r.setup),
        ms(r.setup_sort),
        ms(r.selection),
        ms(r.criteria),
        ms(s.stages.symbolic),
        ms(s.stages.construction),
        ms(s.stages.elimination),
        ms(s.stages.extraction),
        ms(r.update),
        ms(r.pairs),
        ms(s.stages.interreduction),
        ms(s.total.saturating_sub(named)),
    )
}

fn counters_json(s: &F4Statistics) -> String {
    let p = &s.pair_update;
    format!(
        ",\"pairs_reduced\":{},\"elements_added\":{},\"inserted_terms\":{},\"reducer_rows\":{},\"initial_nonzeros\":{},\
         \"divisor_queries\":{},\"divisor_scan_steps\":{},\"pair_updates\":{},\
         \"pairs_inserted\":{},\"pair_lcms\":{},\"pair_divisibility_tests\":{},\
         \"pair_prefiltered\":{}",
        s.pairs_reduced,
        s.elements_added,
        s.inserted_terms,
        s.reducer_rows,
        s.total_initial_nonzeros,
        s.divisor_queries,
        s.divisor_scan_steps,
        p.updates,
        p.pairs_inserted,
        p.lcms,
        p.divisibility_tests,
        p.prefiltered,
    )
}

#[cfg(feature = "research-wide-ring")]
fn census_json() -> String {
    let census = zeebra::grobner::wide_census::snapshot();
    let sites: Vec<String> = census
        .sites
        .iter()
        .map(|(site, t)| format!("\"{site:?}\":[{},{},{}]", t.monomials, t.slots, t.nonzero))
        .collect();
    let events: Vec<String> = census
        .events
        .iter()
        .map(|(event, count)| format!("\"{event:?}\":{count}"))
        .collect();
    format!(
        ",\"dense\":{{{}}},\"sparse\":{{{}}}",
        sites.join(","),
        events.join(",")
    )
}

#[cfg(not(feature = "research-wide-ring"))]
fn census_json() -> String {
    String::new()
}

/// The caller's cap of `workers` on the forward pass and the closure.
fn parallel(workers: usize) -> F4Parallel {
    if workers == 1 {
        return F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    }
    F4Parallel {
        forward: ParallelForward::Auto {
            max_workers: workers,
        },
        symbolic: ParallelSymbolic::Auto {
            max_workers: workers,
        },
    }
}

/// One basis of `system` under grevlex on `engine`'s route, with its statistics.
fn solve<const N: usize>(
    system: &[MultivariatePolynomial<N, BabyBear>],
    engine: GradedEngine,
    workers: usize,
    stages: bool,
) -> (Vec<MultivariatePolynomial<N, BabyBear>>, F4Statistics) {
    let options = F4Options::conventional().configured(|options| {
        options.reduction = F4Reduction {
            graded_engine: engine,
            ..options.reduction
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: stages,
            ..F4Diagnostics::default()
        };
        options.parallel = parallel(workers);
    });
    #[cfg(feature = "research-wide-ring")]
    zeebra::grobner::wide_census::reset();
    let (basis, statistics) = f4_reported(system, ORDER, &options);
    (basis.expect("a basis"), statistics)
}

/// The run's worker count, repetitions and whether to read the stage clocks.
#[derive(Clone, Copy)]
struct Run {
    workers: usize,
    reps: usize,
    stages: bool,
    point: bool,
}

fn chain<const N: usize>(directory: &Path, height: usize, run: Run) {
    let (system, _) = bound_chain::<N>(directory, height);
    if run.point {
        return point(height, &system, run);
    }
    report(&height.to_string(), &system, run);
}

/// The default one-point solve of `system` (#2339), one line a repetition: the call's wall, a
/// fingerprint of the point and the probe's work.
fn point<const N: usize>(height: usize, system: &[MultivariatePolynomial<N, BabyBear>], run: Run) {
    use rand::SeedableRng;
    let mut options = SolveOptions::default();
    options.f4.parallel = parallel(run.workers);
    for rep in 0..run.reps {
        let mut rng = rand::rngs::StdRng::seed_from_u64(1);
        let started = Instant::now();
        let (found, statistics) =
            solve_one_with_options(system, &mut rng, &options).expect("within the default limits");
        let call = started.elapsed();
        let found = found.expect("the chain has a point");
        let print = found
            .iter()
            .flat_map(|value| value.to_string().into_bytes())
            .fold(0xcbf2_9ce4_8422_2325u64, |hash, byte| {
                (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
            });
        let work = statistics.probe.map_or(0, |probe| probe.work);
        println!(
            "{{\"task\":\"point\",\"height\":\"{height}\",\"variables\":{N},\"workers\":{},\
             \"rep\":{rep},\"call_ms\":{:.2},\"point\":\"{print:016x}\",\"probe_work\":{work}}}",
            run.workers,
            call.as_secs_f64() * 1e3,
        );
    }
}

/// A narrow guard: the planted quadratic system's point is fixed, so every build solves the same
/// one.
fn guard(name: &str, run: Run) {
    use zeebra::grobner::benchmark_systems::{cyclic, katsura, planted};
    match name {
        "katsura7" => report(name, &katsura::<8, BabyBear>(), run),
        "cyclic5" => report(name, &cyclic::<5, BabyBear>(), run),
        "katsura10" => report(name, &katsura::<11, BabyBear>(), run),
        "cyclic7" => report(name, &cyclic::<7, BabyBear>(), run),
        "mq20" => {
            let point: Vec<BabyBear> = (0..20u64).map(|i| BabyBear::new(3 * i * i + 7)).collect();
            report(name, &planted::<20, BabyBear>(&point), run)
        }
        _ => {
            panic!("heights are 1 to 4; guards are katsura7, katsura10, cyclic5, cyclic7 and mq20")
        }
    }
}

fn report<const N: usize>(height: &str, system: &[MultivariatePolynomial<N, BabyBear>], run: Run) {
    let Run {
        workers,
        reps,
        stages,
        ..
    } = run;
    for rep in 0..reps {
        let started = Instant::now();
        let (basis, statistics) = solve(system, GradedEngine::Adaptive, workers, stages);
        let call = started.elapsed();
        println!(
            "{{\"height\":\"{height}\",\"variables\":{N},\"workers\":{workers},\"rep\":{rep},\
             \"call_ms\":{:.2},\"elements\":{},\"fingerprint\":\"{:016x}\",\"batches\":{}{}{}{}}}",
            call.as_secs_f64() * 1e3,
            basis.len(),
            fingerprint(&basis),
            statistics.batches,
            counters_json(&statistics),
            if stages {
                stages_json(&statistics)
            } else {
                String::new()
            },
            census_json(),
        );
    }
}

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let mut take = |flag: &str, default: usize| {
        args.iter().position(|a| a == flag).map_or(default, |at| {
            let value = args[at + 1].parse().expect("a count");
            args.drain(at..at + 2);
            value
        })
    };
    let (workers, reps) = (take("--workers", 8), take("--reps", 1));
    let stages = args
        .iter()
        .position(|a| a == "--stages")
        .map(|at| args.remove(at))
        .is_some();
    let point = args
        .iter()
        .position(|a| a == "--point")
        .map(|at| args.remove(at))
        .is_some();
    let [directory, height] = args.as_slice() else {
        panic!(
            "usage: wide_ring_counts DIRECTORY HEIGHT|GUARD [--workers W] [--reps K] [--stages] [--point]"
        );
    };
    let directory = Path::new(directory);
    let run = Run {
        workers,
        reps,
        stages,
        point,
    };
    match height.as_str() {
        "1" => chain::<{ PUBLIC + WIDTH }>(directory, 1, run),
        "2" => chain::<{ PUBLIC + 2 * WIDTH }>(directory, 2, run),
        "3" => chain::<{ PUBLIC + 3 * WIDTH }>(directory, 3, run),
        "4" => chain::<{ PUBLIC + 4 * WIDTH }>(directory, 4, run),
        guard_name => guard(guard_name, run),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::{Monomial, One};

    /// `x_i^2 - x_{i+1}` for `i < 39` with `x_39 - 1`: forty variables, three exponents a term
    /// at most.
    fn squares() -> Vec<MultivariatePolynomial<40, BabyBear>> {
        let one = BabyBear::ONE;
        let mut system: Vec<_> = (0..39)
            .map(|i| {
                MultivariatePolynomial::new(&[
                    (Monomial::univariate(i, 2), one),
                    (Monomial::univariate(i + 1, 1), -one),
                ])
            })
            .collect();
        system.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(39, 1), one),
            (Monomial::one(), -one),
        ]));
        system
    }

    /// The fingerprint does not depend on the order of the elements.
    #[test]
    fn test_the_fingerprint_ignores_element_order() {
        let mut system = squares();
        let forward = fingerprint(&system);
        system.reverse();
        assert_eq!(fingerprint(&system), forward);
        system.pop();
        assert_ne!(fingerprint(&system), forward);
    }

    /// On a forty-variable system the census sees every generator term at setup, and at most
    /// two exponents in forty of what it passes are nonzero.
    #[cfg(feature = "research-wide-ring")]
    #[test]
    fn test_the_census_reads_a_wide_run() {
        use zeebra::grobner::wide_census::{snapshot, Site};
        let system = squares();
        let (basis, statistics) = solve(&system, GradedEngine::Conventional, 1, false);
        assert_eq!(basis.len(), 40);
        let tallies = snapshot().sites;
        let of = |site: Site| tallies.iter().find(|(s, _)| *s == site).unwrap().1;
        assert_eq!(of(Site::SetupSortKey).monomials, 80);
        assert_eq!(of(Site::SetupSortKey).slots, 80 * 40);
        assert_eq!(of(Site::IndexGenerators).monomials, 80);
        assert_eq!(
            of(Site::IndexRows).monomials as usize,
            statistics.inserted_terms
        );
        let (slots, nonzero) = tallies
            .iter()
            .fold((0, 0), |(s, n), (_, t)| (s + t.slots, n + t.nonzero));
        assert!(slots > 0 && nonzero * 20 <= slots);
    }
}
