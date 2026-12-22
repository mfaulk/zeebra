//! Capture the monomial operations of one conventional-F4 run and replay them (#2001).
//!
//! ```text
//! monomial_trace air DIRECTORY HEIGHT OUT [--passes K]   the Plonky3 chain, heights 1 to 4
//! monomial_trace mq VARIABLES SEED OUT [--passes K]      dense quadratic control, 10 to 14
//! monomial_trace replay TRACE [--passes K]               the replays alone, on a stored trace
//! ```
//!
//! A `BatchObserver` records, per batch, the basis elements that are new (their leading
//! monomials are the index's inserts, their term lists the sort workload) and the batch's
//! columns (one divisor query each). The engine is not changed and nothing is recorded inside
//! it. `OUT` is the trace; the external replays under `research/2001-monomial-replay/` read it.
//! Its layout is in that directory's README.
//!
//! The same process then replays the trace through three first-applicable scans written as the
//! engine writes them (`MonicBasis::find_divisor`, #1937's folded mask, #1939's support lists)
//! and through the comparator sort, checks every answer against an exhaustive scan and the
//! stored term order, and prints one JSON object. Counts are deterministic. Times are the
//! minimum of `K` passes (default 5; the full-width scan is read once) and mean little unpinned.

use rand::{rngs::StdRng, Rng, SeedableRng};
use std::{cell::Cell, env, hint::black_box, io::Write, path::Path, time::Instant};
use zeebra::{
    fields::BabyBear,
    grobner::f4::{f4_observed, BatchObserver, F4Options, MacaulayMatrix},
    grobner::{f4::symbolic::MonicBasis, CriticalPair},
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

#[path = "support/air_chain_system.rs"]
mod air_chain_system;
use air_chain_system::{bound_chain, PUBLIC, WIDTH};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// A monomial as `(variable, exponent)` with nonzero exponents, by ascending variable.
type Sparse = Vec<(u16, u16)>;

fn sparse<const N: usize>(monomial: &Monomial<N>) -> Sparse {
    monomial
        .exponents()
        .iter()
        .enumerate()
        .filter(|(_, &e)| e != 0)
        .map(|(i, &e)| {
            (
                u16::try_from(i).expect("a variable index fits 16 bits"),
                u16::try_from(e).expect("an exponent fits 16 bits"),
            )
        })
        .collect()
}

fn dense<const N: usize>(entries: &[(u16, u16)]) -> Monomial<N> {
    let mut exponents = [0u32; N];
    for &(variable, exponent) in entries {
        exponents[usize::from(variable)] = u32::from(exponent);
    }
    Monomial::new(&exponents)
}

fn folded(entries: &[(u16, u16)]) -> u128 {
    entries
        .iter()
        .fold(0, |mask, &(variable, _)| mask | 1 << (variable % 128))
}

/// Whether `divisor` divides `monomial`, by a merge of the two support lists.
fn sparse_divides(divisor: &[(u16, u16)], monomial: &[(u16, u16)]) -> bool {
    let mut rest = monomial.iter();
    divisor.iter().all(|&(variable, exponent)| {
        rest.by_ref()
            .find(|&&(v, _)| v >= variable)
            .is_some_and(|&(v, e)| v == variable && e >= exponent)
    })
}

struct Batch {
    basis_len: usize,
    queries: Vec<Sparse>,
}

#[derive(Default)]
struct Capture {
    leads: Vec<Sparse>,
    terms: Vec<Vec<Sparse>>,
    batches: Vec<Batch>,
    basis_len: usize,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Capture {
    fn batch(&mut self, basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {
        // The index is append-only: an element keeps its position and its lead.
        assert!(basis.len() >= self.leads.len());
        for (index, lead) in self.leads.iter().enumerate() {
            assert_eq!(&sparse(&basis.element(index).leading_monomial), lead);
        }
        for index in self.leads.len()..basis.len() {
            let element = basis.element(index);
            self.leads.push(sparse(&element.leading_monomial));
            self.terms
                .push(element.terms.iter().map(|(m, _)| sparse(m)).collect());
        }
        self.basis_len = basis.len();
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        self.batches.push(Batch {
            basis_len: self.basis_len,
            queries: matrix.columns().iter().map(sparse).collect(),
        });
    }
}

/// The first divisor in index order and the number of divisors, by exhaustive scan.
fn exhaustive(leads: &[Sparse], query: &[(u16, u16)]) -> (Option<usize>, usize) {
    let mut first = None;
    let mut count = 0;
    for (index, lead) in leads.iter().enumerate() {
        if sparse_divides(lead, query) {
            first.get_or_insert(index);
            count += 1;
        }
    }
    (first, count)
}

fn put_monomial(out: &mut Vec<u8>, entries: &[(u16, u16)]) {
    out.extend(u16::try_from(entries.len()).unwrap().to_le_bytes());
    for &(variable, exponent) in entries {
        out.extend(variable.to_le_bytes());
        out.extend(exponent.to_le_bytes());
    }
}

/// The trace file and, per batch, the exhaustive answers `(first divisor, divisors)`.
#[allow(clippy::type_complexity)]
fn encode(variables: usize, capture: &Capture) -> (Vec<u8>, Vec<Vec<(Option<usize>, usize)>>) {
    let mut out = b"ZBMT0001".to_vec();
    out.extend(u32::try_from(variables).unwrap().to_le_bytes());
    out.extend(1u32.to_le_bytes()); // grevlex, x_0 the largest variable
    let mut answers = Vec::new();
    let mut written = 0;
    for (index, batch) in capture.batches.iter().enumerate() {
        out.push(b'B');
        out.extend(u32::try_from(index).unwrap().to_le_bytes());
        out.extend(u32::try_from(batch.basis_len).unwrap().to_le_bytes());
        for element in written..batch.basis_len {
            out.push(b'I');
            put_monomial(&mut out, &capture.leads[element]);
            out.push(b'S');
            out.extend(
                u32::try_from(capture.terms[element].len())
                    .unwrap()
                    .to_le_bytes(),
            );
            for term in &capture.terms[element] {
                put_monomial(&mut out, term);
            }
        }
        written = batch.basis_len;
        let leads = &capture.leads[..batch.basis_len];
        let mut batch_answers = Vec::with_capacity(batch.queries.len());
        for query in &batch.queries {
            let (first, count) = exhaustive(leads, query);
            out.push(b'Q');
            put_monomial(&mut out, query);
            out.extend(
                first
                    .map_or(-1, |i| i32::try_from(i).unwrap())
                    .to_le_bytes(),
            );
            out.extend(u32::try_from(count).unwrap().to_le_bytes());
            batch_answers.push((first, count));
        }
        answers.push(batch_answers);
    }
    out.push(b'E');
    (out, answers)
}

#[derive(Default)]
struct Arm {
    /// Elements visited.
    steps: u64,
    /// Elements whose exponents were read.
    exponent_tests: u64,
    best_ns: u128,
}

/// Replay every query through the three scans. Returns the arms in the order
/// full-width scan, folded mask then full width, folded mask then support lists.
fn replay_queries<const N: usize>(
    capture: &Capture,
    answers: &[Vec<(Option<usize>, usize)>],
    passes: usize,
) -> [Arm; 3] {
    let leads: Vec<Monomial<N>> = capture.leads.iter().map(|l| dense(l)).collect();
    let masks: Vec<u128> = capture.leads.iter().map(|l| folded(l)).collect();
    let mut arms: [Arm; 3] = Default::default();
    for pass in 0..passes {
        let mut ns = [0u128; 3];
        let mut steps = [0u64; 3];
        let mut tests = [0u64; 3];
        for (batch, expected) in capture.batches.iter().zip(answers) {
            let queries: Vec<Monomial<N>> = batch.queries.iter().map(|q| dense(q)).collect();
            let leads = &leads[..batch.basis_len];
            let masks = &masks[..batch.basis_len];
            let sparse_leads = &capture.leads[..batch.basis_len];

            // `MonicBasis::find_divisor`: a full-width quotient attempt per element. The
            // reference arm, read once: it is 50 to 200 times the others at these widths.
            let started = Instant::now();
            for (query, &(first, _)) in queries.iter().zip(expected).take_while(|_| pass == 0) {
                let mut found = None;
                for (index, lead) in leads.iter().enumerate() {
                    steps[0] += 1;
                    tests[0] += 1;
                    if let Some(quotient) = query.checked_div(lead) {
                        found = Some((index, quotient));
                        break;
                    }
                }
                assert_eq!(black_box(found).map(|(index, _)| index), first);
            }
            ns[0] += started.elapsed().as_nanos();

            // #1937: the folded support of the query, then the mask before any exponent.
            let started = Instant::now();
            for (query, &(first, _)) in queries.iter().zip(expected) {
                let mut mask = 0u128;
                for (index, &exponent) in query.exponents().iter().enumerate() {
                    mask |= u128::from(exponent != 0) << (index % 128);
                }
                let mut found = None;
                for (index, (lead, &lead_mask)) in leads.iter().zip(masks).enumerate() {
                    steps[1] += 1;
                    if lead_mask & !mask != 0 {
                        continue;
                    }
                    tests[1] += 1;
                    if let Some(quotient) = query.checked_div(lead) {
                        found = Some((index, quotient));
                        break;
                    }
                }
                assert_eq!(black_box(found).map(|(index, _)| index), first);
            }
            ns[1] += started.elapsed().as_nanos();

            // #1939: the same scan with the query and the leads as support lists.
            let started = Instant::now();
            for (query, &(first, _)) in batch.queries.iter().zip(expected) {
                let mask = folded(query);
                let mut found = None;
                for (index, (lead, &lead_mask)) in sparse_leads.iter().zip(masks).enumerate() {
                    steps[2] += 1;
                    if lead_mask & !mask != 0 {
                        continue;
                    }
                    tests[2] += 1;
                    if sparse_divides(lead, query) {
                        let quotient: Sparse = query
                            .iter()
                            .filter_map(|&(v, e)| {
                                let d = lead.iter().find(|&&(w, _)| w == v).map_or(0, |&(_, d)| d);
                                (e > d).then_some((v, e - d))
                            })
                            .collect();
                        found = Some((index, quotient));
                        break;
                    }
                }
                assert_eq!(black_box(found).map(|(index, _)| index), first);
            }
            ns[2] += started.elapsed().as_nanos();
        }
        for arm in usize::from(pass > 0)..3 {
            arms[arm].steps = steps[arm];
            arms[arm].exponent_tests = tests[arm];
            if pass == 0 || ns[arm] < arms[arm].best_ns {
                arms[arm].best_ns = ns[arm];
            }
        }
    }
    arms
}

/// The permutation every replay applies to a stored term list before sorting it.
fn shuffle<T>(list: &mut [T], index: usize) {
    let mut state = (index as u64 + 1).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    for j in (1..list.len()).rev() {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        let draw = state.wrapping_mul(0x2545_F491_4F6C_DD1D);
        list.swap(j, (draw % (j as u64 + 1)) as usize);
    }
}

#[derive(Clone, Copy, Default)]
struct Sorts {
    lists: usize,
    terms: usize,
    comparisons: u64,
    best_ns: u128,
}

/// Sort every element's shuffled terms descending with the order's comparator. The first class
/// is the elements present at the first batch (the generators, which setup sorts); the second
/// is every later element (a new row, which arrives in column order).
fn replay_sorts<const N: usize>(capture: &Capture, passes: usize) -> [Sorts; 2] {
    let generators = capture.batches.first().map_or(0, |b| b.basis_len);
    let comparisons = Cell::new(0u64);
    let mut classes = [Sorts::default(); 2];
    for pass in 0..passes {
        let mut ns = [0u128; 2];
        for (index, stored) in capture.terms.iter().enumerate() {
            let class = usize::from(index >= generators);
            let sorted: Vec<Monomial<N>> = stored.iter().map(|t| dense(t)).collect();
            let mut list = sorted.clone();
            shuffle(&mut list, index);
            if pass == 0 {
                classes[class].lists += 1;
                classes[class].terms += list.len();
                let mut counted = list.clone();
                comparisons.set(0);
                counted.sort_by(|a, b| {
                    comparisons.set(comparisons.get() + 1);
                    ORDER.cmp(b, a)
                });
                classes[class].comparisons += comparisons.get();
                assert!(counted == sorted, "the stored order is the comparator's");
            }
            let started = Instant::now();
            list.sort_by(|a, b| ORDER.cmp(b, a));
            ns[class] += started.elapsed().as_nanos();
            black_box(&list);
        }
        for class in 0..2 {
            if pass == 0 || ns[class] < classes[class].best_ns {
                classes[class].best_ns = ns[class];
            }
        }
    }
    classes
}

fn histogram(values: impl Iterator<Item = usize>) -> String {
    let mut counts: Vec<u64> = Vec::new();
    for value in values {
        if counts.len() <= value {
            counts.resize(value + 1, 0);
        }
        counts[value] += 1;
    }
    let cells: Vec<_> = counts.iter().map(u64::to_string).collect();
    format!("[{}]", cells.join(","))
}

fn run<const N: usize>(
    row: &str,
    system: &[MultivariatePolynomial<N, BabyBear>],
    out: &Path,
    passes: usize,
) {
    let mut capture = Capture::default();
    let started = Instant::now();
    let (basis, statistics) = f4_observed(system, ORDER, &F4Options::conventional(), &mut capture)
        .expect("the row completes at the recommended limits");
    let call_ns = started.elapsed().as_nanos();
    let (trace, answers) = encode(N, &capture);
    std::fs::File::create(out)
        .and_then(|mut file| file.write_all(&trace))
        .expect("write the trace");
    let engine = format!(
        r#"{{"call_ns":{},"basis":{},"divisor_queries":{},"divisor_scan_steps":{}}}"#,
        call_ns,
        basis.len(),
        statistics.divisor_queries,
        statistics.divisor_scan_steps
    );
    report::<N>(row, &capture, &answers, &trace, &engine, passes);
}

/// The trace as `encode` wrote it: the variable count, the capture and the stored answers.
#[allow(clippy::type_complexity)]
fn decode(bytes: &[u8]) -> (usize, Capture, Vec<Vec<(Option<usize>, usize)>>) {
    assert!(bytes.starts_with(b"ZBMT0001"), "not a ZBMT0001 trace");
    let mut at = 8;
    let mut take = |width: usize| {
        let mut word = [0u8; 4];
        word[..width].copy_from_slice(&bytes[at..at + width]);
        at += width;
        u32::from_le_bytes(word)
    };
    let variables = take(4) as usize;
    assert_eq!(take(4), 1, "the order is grevlex");
    let monomial = |take: &mut dyn FnMut(usize) -> u32| -> Sparse {
        (0..take(2))
            .map(|_| (take(2) as u16, take(2) as u16))
            .collect()
    };
    let mut capture = Capture::default();
    let mut answers = Vec::new();
    loop {
        match take(1) as u8 {
            b'E' => break,
            b'B' => {
                assert_eq!(take(4) as usize, capture.batches.len());
                let basis_len = take(4) as usize;
                capture.batches.push(Batch {
                    basis_len,
                    queries: Vec::new(),
                });
                answers.push(Vec::new());
            }
            b'I' => capture.leads.push(monomial(&mut take)),
            b'S' => {
                let terms = (0..take(4)).map(|_| monomial(&mut take)).collect();
                capture.terms.push(terms);
            }
            b'Q' => {
                let query = monomial(&mut take);
                let first = usize::try_from(take(4) as i32).ok();
                let count = take(4) as usize;
                capture.batches.last_mut().unwrap().queries.push(query);
                answers.last_mut().unwrap().push((first, count));
            }
            tag => panic!("unknown record {tag}"),
        }
    }
    (variables, capture, answers)
}

/// Run the replays on a capture and print the reply. `engine` is the call's own figures as
/// JSON, or `null` for a stored trace.
fn report<const N: usize>(
    row: &str,
    capture: &Capture,
    answers: &[Vec<(Option<usize>, usize)>],
    trace: &[u8],
    engine: &str,
    passes: usize,
) {
    // A stored answer is the exhaustive scan's, whoever wrote the trace.
    for (batch, expected) in capture.batches.iter().zip(answers) {
        for (query, answer) in batch.queries.iter().zip(expected) {
            assert_eq!(
                &exhaustive(&capture.leads[..batch.basis_len], query),
                answer
            );
        }
    }
    let all = || {
        capture
            .terms
            .iter()
            .flatten()
            .chain(capture.batches.iter().flat_map(|b| &b.queries))
    };
    let queries: usize = capture.batches.iter().map(|b| b.queries.len()).sum();
    let flat = || answers.iter().flatten();
    let [scan, mask, lists] = replay_queries::<N>(capture, answers, passes);
    let [setup_sort, row_sort] = replay_sorts::<N>(capture, passes);
    let sort = |s: &Sorts| {
        format!(
            r#"{{"lists":{},"terms":{},"comparisons":{},"ns":{}}}"#,
            s.lists, s.terms, s.comparisons, s.best_ns
        )
    };
    let arm = |a: &Arm| {
        format!(
            r#"{{"steps":{},"exponent_tests":{},"ns":{}}}"#,
            a.steps, a.exponent_tests, a.best_ns
        )
    };
    println!(
        concat!(
            r#"{{"row":"{}","variables":{},"field":{},"order":"grevlex","trace_bytes":{},"#,
            r#""trace_sha256":"{}","engine":{},"batches":{},"#,
            r#""inserts":{},"removes":0,"queries":{},"queries_with_divisor":{},"#,
            r#""divisors_per_query_max":{},"divisors_total":{},"#,
            r#""support_histogram":{},"max_exponent":{},"max_degree":{},"#,
            r#""bytes_per_term":{{"full_width":{},"support_list_mean":{:.2}}},"#,
            r#""scan_full":{},"mask_full":{},"mask_lists":{},"#,
            r#""sort_generators":{},"sort_new_rows":{},"passes":{}}}"#
        ),
        row,
        N,
        BabyBear::characteristic_limbs()[0],
        trace.len(),
        zeebra::util::sha256_hex(trace),
        engine,
        capture.batches.len(),
        capture.batches.last().map_or(0, |b| b.basis_len),
        queries,
        flat().filter(|(first, _)| first.is_some()).count(),
        flat().map(|&(_, count)| count).max().unwrap_or(0),
        flat().map(|&(_, count)| count).sum::<usize>(),
        histogram(all().map(Vec::len)),
        all().flatten().map(|&(_, e)| e).max().unwrap_or(0),
        all()
            .map(|m| m.iter().map(|&(_, e)| u32::from(e)).sum::<u32>())
            .max()
            .unwrap_or(0),
        std::mem::size_of::<Monomial<N>>(),
        2.0 + 4.0 * all().map(Vec::len).sum::<usize>() as f64 / all().count() as f64,
        arm(&scan),
        arm(&mask),
        arm(&lists),
        sort(&setup_sort),
        sort(&row_sort),
        passes,
    );
}

/// `N` dense quadratics in `N` variables with every coefficient nonzero.
fn dense_mq<const N: usize>(seed: u64) -> Vec<MultivariatePolynomial<N, BabyBear>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let prime = BabyBear::characteristic_limbs()[0];
    let mut monomials = vec![Monomial::<N>::one()];
    for i in 0..N {
        monomials.push(Monomial::univariate(i, 1));
        for j in i..N {
            monomials.push(Monomial::univariate(i, 1) * Monomial::univariate(j, 1));
        }
    }
    (0..N)
        .map(|_| {
            let terms: Vec<_> = monomials
                .iter()
                .map(|m| (*m, BabyBear::new(rng.gen_range(1..prime))))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn main() {
    let mut args: Vec<String> = env::args().skip(1).collect();
    let mut passes = 5;
    if let Some(at) = args.iter().position(|a| a == "--passes") {
        passes = args[at + 1].parse().expect("--passes K");
        args.drain(at..at + 2);
    }
    if let [kind, trace] = args.as_slice() {
        assert_eq!(kind, "replay", "usage: monomial_trace replay TRACE");
        let bytes = std::fs::read(trace).expect("read the trace");
        let (variables, capture, answers) = decode(&bytes);
        macro_rules! widths {
            ($($n:literal)*) => {
                match variables {
                    $($n => report::<$n>(trace, &capture, &answers, &bytes, "null", passes),)*
                    _ => panic!("no instantiation for {variables} variables"),
                }
            };
        }
        return widths!(10 11 12 13 14 314 612 910 1208);
    }
    let [kind, first, second, out] = args.as_slice() else {
        panic!("usage: monomial_trace air DIRECTORY HEIGHT OUT | mq VARIABLES SEED OUT");
    };
    let out = Path::new(out);
    macro_rules! air {
        ($height:literal) => {{
            let (system, _) =
                bound_chain::<{ PUBLIC + $height * WIDTH }>(Path::new(first), $height);
            run(
                concat!("poseidon2-air-chain-", $height, "@babybear"),
                &system,
                out,
                passes,
            )
        }};
    }
    macro_rules! mq {
        ($n:literal) => {{
            let seed: u64 = second.parse().expect("a seed");
            let row = format!(concat!("mq-dense-", $n, "-s{}@babybear"), seed);
            run(&row, &dense_mq::<$n>(seed), out, passes)
        }};
    }
    match (kind.as_str(), first.as_str(), second.as_str()) {
        ("air", _, "1") => air!(1),
        ("air", _, "2") => air!(2),
        ("air", _, "3") => air!(3),
        ("air", _, "4") => air!(4),
        ("mq", "10", _) => mq!(10),
        ("mq", "11", _) => mq!(11),
        ("mq", "12", _) => mq!(12),
        ("mq", "13", _) => mq!(13),
        ("mq", "14", _) => mq!(14),
        _ => panic!("air heights are 1 to 4 and mq widths 10 to 14"),
    }
}
