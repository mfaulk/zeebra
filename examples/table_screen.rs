//! #1653 / #1652 step 1: a standalone replay of the monomial table's lookup stream, the shipped
//! lookups against a round's readers and their merge (`sigf4::table_rounds`).
//!
//! ```text
//! table_screen (--traces A.tabletrace,B.tabletrace | --synthetic) [--workers 1,8] [--rounds R]
//!              [--min-terms T] [--split S] [--piece-cap C] [--counts-only]
//! ```
//!
//! A trace is one run's lookups of the run-wide monomial table by batch and row
//! (`sigf4::table_trace`; `research/1653-table-rounds/screen.py capture` writes the kernel
//! rows'). Every arm replays the whole run from an empty table: each symbolic batch's products
//! and lookups, then the column sort and the renumbering. The reducer searches are not replayed.
//!
//! - `shipped`: the shipped lookups, a row at a time on the calling thread.
//! - `rounds@W`: W workers that read the table and write nothing, and a merge on one thread. A
//!   round of at least `--min-terms` terms (default 16384) is dealt to the workers in pieces: the
//!   first of `--min-terms` terms, each later one `--split` times the one before (default 4; 0
//!   keeps a round whole) and at most `--piece-cap` terms (default 0, no bound). A narrower
//!   round is built as `shipped` builds it, and so is every round of `rounds@1`: at one worker
//!   the design takes the shipped lookups (#1652), so `rounds@1` over `shipped` reads what the
//!   design costs one worker and not what a reader costs alone.
//!
//! Before any timing each arm is run once counted and digested, and the run stops unless every
//! arm leaves the shipped arm's columns, rows and table with its products, lookups, inserts and
//! first sightings. Timing: `--rounds` rounds (default 5), each timing every arm once in an
//! order rotated one place a round. A ratio is the median over rounds of the round's two times.
//!
//! The rule of `docs/MILESTONE-SERIAL-STAGES.md` §6 ("S's step 1") is printed against them: at 8
//! workers at least 2.5x the one-thread replay on two traces, and `rounds@1` within 1.03x of
//! `shipped` on every trace. It is a bench-host rule; a figure from any other machine is
//! indicative. The process pins nothing: run it under `taskset` on as many CPUs as the widest
//! arm has workers.
//!
//! The last stdout line is one JSON object (`table-screen-v1`); the tables go to stderr.

use zeebra::{
    grobner::sigf4::{
        table_rounds::{replay, synthetic, Arm, Check, Plan, Replay, RoundCounts, Shape, Work},
        table_trace::TableTrace,
    },
    MonomialOrder,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const GO_SPEEDUP: f64 = 2.5;
const GO_WORKERS: usize = 8;
const GO_TRACES: usize = 2;
const READER_TOLERANCE: f64 = 1.03;

#[derive(Clone, Debug, PartialEq, Eq)]
struct Args {
    traces: Vec<String>,
    synthetic: bool,
    workers: Vec<usize>,
    rounds: usize,
    min_terms: usize,
    split: usize,
    cap: usize,
    counts_only: bool,
}

fn parse(args: &[&str]) -> Result<Args, String> {
    let mut a = Args {
        traces: Vec::new(),
        synthetic: false,
        workers: vec![1, 8],
        rounds: 5,
        min_terms: 16_384,
        split: 4,
        cap: 0,
        counts_only: false,
    };
    let mut it = args.iter();
    while let Some(&flag) = it.next() {
        let mut value = || it.next().copied().ok_or(format!("{flag} needs a value"));
        let number = |v: &str| v.parse::<usize>().map_err(|_| format!("{flag} {v}"));
        match flag {
            "--traces" => a.traces = value()?.split(',').map(str::to_owned).collect(),
            "--synthetic" => a.synthetic = true,
            "--workers" => {
                a.workers = value()?.split(',').map(number).collect::<Result<_, _>>()?;
            }
            "--rounds" => a.rounds = number(value()?)?,
            "--min-terms" => a.min_terms = number(value()?)?,
            "--split" => a.split = number(value()?)?,
            "--piece-cap" => a.cap = number(value()?)?,
            "--counts-only" => a.counts_only = true,
            other => return Err(format!("unknown argument {other}")),
        }
    }
    if a.traces.is_empty() != a.synthetic {
        return Err("one of --traces and --synthetic".into());
    }
    if a.workers.is_empty() || a.workers.contains(&0) || a.rounds == 0 {
        return Err("--workers and --rounds take positive counts".into());
    }
    if !a.workers.contains(&1) {
        a.workers.insert(0, 1);
    }
    Ok(a)
}

fn median(values: &mut [f64]) -> f64 {
    values.sort_by(f64::total_cmp);
    let mid = values.len() / 2;
    if values.len() % 2 == 1 {
        values[mid]
    } else {
        (values[mid - 1] + values[mid]) / 2.0
    }
}

/// One trace's read: its counts, each arm's counted work, and each arm's times by round.
struct Read {
    name: String,
    variables: usize,
    bytes: usize,
    batches: usize,
    deepest: usize,
    totals: RoundCounts,
    /// `shipped`, then `rounds@W` for each W.
    arms: Vec<(String, Replay)>,
    /// Per arm, per round: `(rows_ns, merge_ns, sort_ns)`.
    times: Vec<Vec<(u64, u64, u64)>>,
}

impl Read {
    fn total(&self, arm: usize, round: usize) -> f64 {
        let (rows, _, sort) = self.times[arm][round];
        (rows + sort) as f64
    }

    /// The median over rounds of arm `over`'s time over arm `under`'s, rows and sort together,
    /// or the rows alone.
    fn ratio(&self, over: usize, under: usize, rows_only: bool) -> f64 {
        let of = |arm: usize, round: usize| {
            if rows_only {
                self.times[arm][round].0 as f64
            } else {
                self.total(arm, round)
            }
        };
        let rounds = self.times[0].len();
        let mut ratios: Vec<f64> = (0..rounds).map(|r| of(over, r) / of(under, r)).collect();
        median(&mut ratios)
    }

    fn median_ns(&self, arm: usize, part: impl Fn(&(u64, u64, u64)) -> u64) -> f64 {
        let mut values: Vec<f64> = self.times[arm].iter().map(|t| part(t) as f64).collect();
        median(&mut values)
    }
}

fn read<const N: usize>(name: &str, trace: &TableTrace, bytes: usize, args: &Args) -> Read {
    let plan = Plan::<N>::new(trace).unwrap_or_else(|e| panic!("{name}: {e}"));
    let counts = plan.counts();
    let mut totals = RoundCounts::default();
    for round in counts.iter().flatten() {
        totals.searches += round.searches;
        totals.rows += round.rows;
        totals.terms += round.terms;
        totals.longest_row = totals.longest_row.max(round.longest_row);
        totals.inserts += round.inserts;
        totals.sightings += round.sightings;
        totals.repeats_in_round += round.repeats_in_round;
    }
    let mut arms = vec![("shipped".to_owned(), Arm::Shipped)];
    for &workers in &args.workers {
        let arm = Arm::Rounds {
            workers,
            min_terms: args.min_terms,
            split: args.split,
            cap: args.cap,
        };
        arms.push((format!("rounds@{workers}"), arm));
    }
    let both = Check {
        digest: true,
        count: true,
    };
    let checked: Vec<(String, Replay)> = arms
        .iter()
        .map(|(label, arm)| (label.clone(), replay(&plan, ORDER, *arm, both)))
        .collect();
    let same = |w: &Work| (w.products, w.lookups, w.inserts, w.sightings);
    for (label, arm) in &checked[1..] {
        assert_eq!(arm.digest, checked[0].1.digest, "{name}: {label}'s digest");
        assert_eq!(same(&arm.work), same(&checked[0].1.work), "{name}: {label}");
    }
    let mut times = vec![Vec::new(); arms.len()];
    if !args.counts_only {
        for round in 0..args.rounds {
            for k in 0..arms.len() {
                let arm = (k + round) % arms.len();
                let run = replay(&plan, ORDER, arms[arm].1, Check::default());
                times[arm].push((run.rows_ns, run.merge_ns, run.sort_ns));
            }
        }
    }
    Read {
        name: name.to_owned(),
        variables: N,
        bytes,
        batches: counts.len(),
        deepest: counts.iter().map(Vec::len).max().unwrap_or(0),
        totals,
        arms: checked,
        times,
    }
}

/// Monomorphizes `read` for the trace's variable count.
fn dispatch(name: &str, trace: &TableTrace, bytes: usize, args: &Args) -> Result<Read, String> {
    macro_rules! shapes {
        ($($n:literal)*) => {
            match trace.variables() {
                $($n => Ok(read::<$n>(name, trace, bytes, args)),)*
                other => Err(format!("{name}: no replay is built for {other} variables")),
            }
        };
    }
    shapes!(2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24)
}

fn report(read: &Read, args: &Args) -> String {
    let t = &read.totals;
    let share = |x: u64| 100.0 * x as f64 / t.terms.max(1) as f64;
    eprintln!(
        "\n{}: {} variables, {} batches, at most {} rounds, {} rows, {} lookups",
        read.name, read.variables, read.batches, read.deepest, t.rows, t.terms
    );
    eprintln!(
        "  inserts {} ({:.3}%), first sightings {} ({:.3}%), repeats of a round's own columns {} ({:.2}%), searches {}",
        t.inserts,
        share(t.inserts),
        t.sightings,
        share(t.sightings),
        t.repeats_in_round,
        share(t.repeats_in_round),
        t.searches
    );
    let mut arms = Vec::new();
    for (k, (label, arm)) in read.arms.iter().enumerate() {
        let w = &arm.work;
        eprintln!(
            "  {label:>10}: reader pieces {} of {} rounds, probes {}, deferred {} ({:.2}%), merged {}, merge probes {}",
            arm.reader_pieces,
            arm.rounds,
            w.probes,
            w.deferred,
            share(w.deferred),
            w.merged,
            w.merge_probes
        );
        let mut json = format!(
            "{{\"arm\":\"{label}\",\"reader_pieces\":{},\"rounds\":{},\"digest\":\"{:016x}\",\"products\":{},\"lookups\":{},\"probes\":{},\"inserts\":{},\"sightings\":{},\"deferred\":{},\"merged\":{},\"merge_probes\":{}",
            arm.reader_pieces, arm.rounds, arm.digest, w.products, w.lookups, w.probes, w.inserts,
            w.sightings, w.deferred, w.merged, w.merge_probes
        );
        if !args.counts_only {
            let rows = read.median_ns(k, |t| t.0);
            let merge = read.median_ns(k, |t| t.1);
            let sort = read.median_ns(k, |t| t.2);
            let against = read.ratio(0, k, false);
            eprintln!(
                "  {:>10}  rows {:9.2} ms (merge {:7.2} ms), sort {:8.2} ms; shipped/arm {:.3} (rows alone {:.3})",
                "",
                rows / 1e6,
                merge / 1e6,
                sort / 1e6,
                against,
                read.ratio(0, k, true)
            );
            json += &format!(
                ",\"rows_ns\":{rows:.0},\"merge_ns\":{merge:.0},\"sort_ns\":{sort:.0},\"shipped_over_arm\":{against:.4},\"shipped_over_arm_rows\":{:.4},\"rounds_ns\":{:?}",
                read.ratio(0, k, true),
                read.times[k]
                    .iter()
                    .map(|t| [t.0, t.1, t.2])
                    .collect::<Vec<_>>()
            );
        }
        arms.push(json + "}");
    }
    format!(
        "{{\"trace\":\"{}\",\"variables\":{},\"bytes\":{},\"batches\":{},\"deepest_batch_rounds\":{},\"rows\":{},\"lookups\":{},\"inserts\":{},\"sightings\":{},\"repeats_in_round\":{},\"searches\":{},\"longest_row\":{},\"arms\":[{}]}}",
        read.name,
        read.variables,
        read.bytes,
        read.batches,
        read.deepest,
        t.rows,
        t.terms,
        t.inserts,
        t.sightings,
        t.repeats_in_round,
        t.searches,
        t.longest_row,
        arms.join(",")
    )
}

/// The rule, on what was read: `(traces at or above the speedup, traces whose reader is within
/// tolerance, traces read)`, or `None` without a `rounds@8` arm.
fn rule(reads: &[Read], args: &Args) -> Option<(usize, usize, usize)> {
    let one = 1 + args.workers.iter().position(|&w| w == 1)?;
    let wide = 1 + args.workers.iter().position(|&w| w == GO_WORKERS)?;
    let fast = |r: &&Read| r.ratio(one, wide, false) >= GO_SPEEDUP;
    let near = |r: &&Read| r.ratio(one, 0, false) <= READER_TOLERANCE;
    Some((
        reads.iter().filter(fast).count(),
        reads.iter().filter(near).count(),
        reads.len(),
    ))
}

fn run(args: &Args) -> Result<String, String> {
    let mut reads = Vec::new();
    if args.synthetic {
        let shape = Shape {
            batches: 12,
            targets: 400,
            terms: 300,
            reducers: 4_000,
        };
        let trace = synthetic::<12>(1653, shape);
        let bytes = trace.to_bytes().len();
        reads.push(dispatch("synthetic", &trace, bytes, args)?);
    }
    for path in &args.traces {
        let bytes = std::fs::read(path).map_err(|e| format!("{path}: {e}"))?;
        let trace = TableTrace::from_bytes(&bytes).map_err(|e| format!("{path}: {e}"))?;
        let name = std::path::Path::new(path)
            .file_stem()
            .map_or(path.clone(), |s| s.to_string_lossy().into_owned());
        reads.push(dispatch(&name, &trace, bytes.len(), args)?);
    }
    let traces: Vec<String> = reads.iter().map(|r| report(r, args)).collect();
    let mut verdict = "null".to_owned();
    if !args.counts_only {
        if let Some((fast, near, of)) = rule(&reads, args) {
            let one = 1 + args
                .workers
                .iter()
                .position(|&w| w == 1)
                .expect("one worker");
            let wide = 1 + args
                .workers
                .iter()
                .position(|&w| w == GO_WORKERS)
                .expect("the wide arm");
            eprintln!("\nrounds@1 over rounds@{GO_WORKERS} (rule: {GO_SPEEDUP}x on {GO_TRACES} traces), and rounds@1 over shipped (rule: {READER_TOLERANCE} on every trace):");
            for r in &reads {
                eprintln!(
                    "  {:<28} {:6.3}x   {:6.3}   (shipped over rounds@{GO_WORKERS}: {:.3}x)",
                    r.name,
                    r.ratio(one, wide, false),
                    r.ratio(one, 0, false),
                    r.ratio(0, wide, false)
                );
            }
            let pass = fast >= GO_TRACES && near == of;
            eprintln!(
                "{fast} of {of} at {GO_SPEEDUP}x or more, {near} of {of} within {READER_TOLERANCE}: {} on this machine (the rule is the bench host's)",
                if pass { "pass" } else { "fail" }
            );
            verdict = format!(
                "{{\"speedup_at_least\":{GO_SPEEDUP},\"workers\":{GO_WORKERS},\"traces_at_speedup\":{fast},\"traces_needed\":{GO_TRACES},\"reader_tolerance\":{READER_TOLERANCE},\"traces_within_tolerance\":{near},\"traces\":{of},\"pass\":{pass}}}"
            );
        }
    }
    let cpus = std::thread::available_parallelism().map_or(0, usize::from);
    Ok(format!(
        "{{\"schema\":\"table-screen-v1\",\"workers\":{:?},\"rounds\":{},\"min_terms\":{},\"split\":{},\"piece_cap\":{},\"cpus_allowed\":{cpus},\"rule\":{verdict},\"traces\":[{}]}}",
        args.workers,
        args.rounds,
        args.min_terms,
        args.split,
        args.cap,
        traces.join(",")
    ))
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match parse(&args).and_then(|a| run(&a)) {
        Ok(json) => println!("{json}"),
        Err(error) => {
            eprintln!("table_screen: {error}");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The arguments name traces or the synthetic one, never both or neither, take positive
    /// counts, and always time one worker.
    #[test]
    fn arguments_are_parsed() {
        assert!(parse(&[]).is_err());
        assert!(parse(&["--synthetic", "--traces", "a"]).is_err());
        assert!(parse(&["--synthetic", "--workers", "0"]).is_err());
        assert!(parse(&["--synthetic", "--rounds", "0"]).is_err());
        assert!(parse(&["--synthetic", "--bogus"]).is_err());
        let a = parse(&["--traces", "a,b", "--workers", "8,16", "--rounds", "3"]).unwrap();
        assert_eq!(a.traces, ["a", "b"]);
        assert_eq!(a.workers, [1, 8, 16]);
        assert_eq!((a.rounds, a.min_terms, a.split), (3, 16_384, 4));
        let b = [
            "--synthetic",
            "--min-terms",
            "9",
            "--split",
            "0",
            "--piece-cap",
            "7",
        ];
        let b = parse(&b).unwrap();
        assert_eq!((b.min_terms, b.split, b.cap), (9, 0, 7));
        assert!(
            parse(&["--synthetic", "--counts-only"])
                .unwrap()
                .counts_only
        );
    }

    /// The median of an odd count is its middle value and of an even count the mean of its two.
    #[test]
    fn median_is_the_middle() {
        assert_eq!(median(&mut [3.0, 1.0, 2.0]), 2.0);
        assert_eq!(median(&mut [4.0, 1.0, 2.0, 3.0]), 2.5);
    }

    /// A counted run of a small synthetic trace holds every arm to the shipped digest and
    /// reports one object with the counts and no times.
    #[test]
    fn a_counted_run_reports_every_arm() {
        let args = parse(&["--synthetic", "--counts-only", "--workers", "2,8"]).unwrap();
        let shape = Shape {
            batches: 3,
            targets: 20,
            terms: 16,
            reducers: 80,
        };
        let trace = synthetic::<12>(7, shape);
        let read = dispatch("small", &trace, 0, &args).unwrap();
        assert_eq!(read.arms.len(), 4);
        assert!(read
            .arms
            .iter()
            .all(|(_, a)| a.digest == read.arms[0].1.digest));
        let json = report(&read, &args);
        assert!(json.starts_with("{\"trace\":\"small\",\"variables\":12,"));
        assert!(json.contains("\"arm\":\"rounds@8\"") && !json.contains("rows_ns"));
    }

    /// A timed run fills every arm's rounds, and the rule needs a `rounds@8` arm.
    #[test]
    fn a_timed_run_reads_the_rule() {
        let mut args = parse(&["--synthetic", "--rounds", "2"]).unwrap();
        args.min_terms = 0;
        let shape = Shape {
            batches: 2,
            targets: 20,
            terms: 16,
            reducers: 40,
        };
        let trace = synthetic::<12>(8, shape);
        let read = dispatch("small", &trace, 0, &args).unwrap();
        assert!(read.times.iter().all(|t| t.len() == 2));
        assert!(read.ratio(0, 0, false) == 1.0);
        assert!(report(&read, &args).contains("\"shipped_over_arm\""));
        assert!(rule(&[read], &args).is_some_and(|(_, _, of)| of == 1));
        let narrow = parse(&["--synthetic", "--workers", "2"]).unwrap();
        assert!(rule(&[], &narrow).is_none());
    }
}
