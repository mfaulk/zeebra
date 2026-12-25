//! #2259: dense quadratic systems over GF(2), GF(16) and GF(256), and one boolean-ring row, through
//! Zeebra's conventional F4, its dispatcher and its signature engine, and through msolve 0.12.0 by
//! the `MsolveSolver` adapter. One JSON line per cell, with a digest of the reduced basis that is
//! the same function of the basis on both sides.
//!
//!     binary_field_rows --field gf2 --row mq-n12-m12-s1 --engine adaptive --workers 1
//!     binary_field_rows --field gf256 --row mq-n10-m10-s1 --engine sig --workers 8 --stages
//!     binary_field_rows --field gf2 --row bool-n16-m16-s1 --engine msolve-boolean \
//!         --msolve ~/.local/opt/zeebra-ext/bin/msolve --work-dir /tmp/w
//!
//! Fields: `gf2` is `Zp2`, `gf16` is `Gf16` (t^4 + t + 1), `gf256` is `Gf256` (t^8 + t^4 + t^3 +
//! t + 1, AES's 0x11B). Those are msolve's moduli, so one bit pattern is one element on both sides.
//! `gf2in256` is the GF(2) row's coefficients posed over `Gf256`.
//!
//! Rows: `mq-n<n>-m<m>-s<seed>` is `m` quadratics in `n` variables with every coefficient of
//! every monomial of degree at most two drawn uniformly from the field, no field equations.
//! `bool-n<n>-m<m>-s<seed>` (GF(2) only) is `m` squarefree quadratics with a planted root, plus
//! `x^2 + x` for every variable as generators.
//!
//! Engines: `f4` (`F4Options::conventional()`), `adaptive` (`F4Options::default()`, the
//! dispatcher), `sig` (the signature engine forced), `msolve` (`-g 2`), `msolve-f4` (`-g 2
//! --signature-f4 0`) and `msolve-boolean` (`MsolveSolver::in_boolean_ring`, the `boolean` field
//! line; a `bool-` row only).
//!
//! `--stages` sets `measure_stages`, which costs a few percent, so a timed cell is run without it.
//! `--live-gib G` lifts the engines' matrix and entry budgets and sets the live-byte budget.
use std::{
    collections::HashMap,
    time::{Duration, Instant},
};

use rand::{rngs::StdRng, RngCore, SeedableRng};
use zeebra::{
    fields::{Gf16, Gf256, KnownOrder, Zp2},
    grobner::{
        external::{
            ExternalSolver, FieldSpec, Instance, Limits, MsolveSolver, RunReport, RunStatus, Task,
        },
        f4_reported,
        sigf4::{sig_f4_reported, SigF4Options},
        F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    util::sha256_hex,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

struct Args {
    field: String,
    row: String,
    engine: String,
    workers: usize,
    stages: bool,
    wall: Duration,
    live_gib: Option<usize>,
    msolve: String,
    work_dir: String,
}

/// `getrusage`'s leading fields, which have one layout on 64-bit Linux and macOS: two `timeval`s
/// of sixteen bytes, then `ru_maxrss`.
#[repr(C)]
struct Rusage {
    times: [i64; 4],
    maxrss: i64,
    rest: [i64; 13],
}

extern "C" {
    fn getrusage(who: i32, usage: *mut Rusage) -> i32;
}

/// Peak resident bytes of this process (`who` 0) or of its waited-for children (`who` -1).
fn peak_rss(who: i32) -> u64 {
    let mut usage = Rusage {
        times: [0; 4],
        maxrss: 0,
        rest: [0; 13],
    };
    // SAFETY: `usage` is a writable `struct rusage` of the platform's size (144 bytes on 64-bit
    // Linux and macOS), which is all `getrusage` writes.
    let status = unsafe { getrusage(who, &mut usage) };
    assert_eq!(status, 0, "getrusage");
    // macOS reports bytes, Linux kilobytes.
    let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
    usage.maxrss as u64 * unit
}

fn element<F: KnownOrder>(rng: &mut StdRng) -> F {
    let q = F::order_u128().expect("a small field");
    F::element_at(u128::from(rng.next_u64()) % q).expect("below the order")
}

/// The monomials of degree at most two, `x_i^2` included unless `squarefree`.
fn quadratic_monomials<const N: usize>(squarefree: bool) -> Vec<Monomial<N>> {
    let mut monomials = Vec::new();
    for i in 0..N {
        for j in i..N {
            if squarefree && i == j {
                continue;
            }
            let mut e = [0u32; N];
            e[i] += 1;
            e[j] += 1;
            monomials.push(Monomial::new(&e));
        }
    }
    for i in 0..N {
        monomials.push(Monomial::univariate(i, 1));
    }
    monomials.push(Monomial::one());
    monomials
}

/// `m` quadratics with every coefficient uniform over `F`.
fn dense_mq<const N: usize, F: FiniteField + KnownOrder>(
    m: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let monomials = quadratic_monomials::<N>(false);
    (0..m)
        .map(|_| {
            let terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|mono| (*mono, element(&mut rng)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// `m` squarefree quadratics over GF(2) vanishing at a seeded point, then `x^2 + x` for every
/// variable.
fn boolean_mq<const N: usize, F: FiniteField + KnownOrder>(
    m: usize,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let mut rng = StdRng::seed_from_u64(seed);
    let point: Vec<F> = (0..N).map(|_| element(&mut rng)).collect();
    let monomials = quadratic_monomials::<N>(true);
    let mut system: Vec<MultivariatePolynomial<N, F>> = (0..m)
        .map(|_| {
            let mut terms: Vec<(Monomial<N>, F)> = monomials[..monomials.len() - 1]
                .iter()
                .map(|mono| (*mono, element(&mut rng)))
                .collect();
            let value = terms
                .iter()
                .fold(F::zero(), |acc, (mono, c)| acc + *c * mono.eval(&point));
            terms.push((Monomial::one(), F::zero() - value));
            MultivariatePolynomial::new(&terms)
        })
        .collect();
    for i in 0..N {
        system.push(MultivariatePolynomial::new(&[
            (Monomial::univariate(i, 2), F::one()),
            (Monomial::univariate(i, 1), F::one()),
        ]));
    }
    system
}

/// A polynomial in the external contract's text: decimal coefficients, `x1..xN`.
fn text<const N: usize, F: FiniteField>(p: &MultivariatePolynomial<N, F>) -> String {
    let mut terms: Vec<_> = p.terms().iter().collect();
    terms.sort_by(|a, b| ORDER.cmp(b.0, a.0));
    let parts: Vec<String> = terms
        .iter()
        .map(|(mono, c)| {
            let mut factors = vec![c.to_string()];
            for (i, e) in mono.exponents().iter().enumerate() {
                match e {
                    0 => {}
                    1 => factors.push(format!("x{}", i + 1)),
                    e => factors.push(format!("x{}^{e}", i + 1)),
                }
            }
            factors.join("*")
        })
        .collect();
    parts.join("+")
}

/// One basis element as its terms, exponents descending, each `coefficient@e1.e2...`.
fn canonical_terms(mut terms: Vec<(Vec<u32>, String)>) -> String {
    terms.sort_by(|a, b| b.0.cmp(&a.0));
    terms
        .iter()
        .map(|(e, c)| {
            let e: Vec<String> = e.iter().map(u32::to_string).collect();
            format!("{c}@{}", e.join("."))
        })
        .collect::<Vec<_>>()
        .join(" ")
}

/// The digest of a reduced basis as a set of polynomials, and of its leading monomials alone.
/// The second does not depend on how the field's elements are written.
fn digests(mut elements: Vec<String>, mut leads: Vec<String>) -> (String, String) {
    elements.sort_unstable();
    leads.sort_unstable();
    (
        sha256_hex(elements.join("\n").as_bytes()),
        sha256_hex(leads.join("\n").as_bytes()),
    )
}

fn zeebra_digests<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
) -> (String, String) {
    let exponents = |m: &Monomial<N>| -> Vec<u32> { m.exponents().to_vec() };
    let elements = basis
        .iter()
        .map(|p| {
            canonical_terms(
                p.terms()
                    .iter()
                    .map(|(m, c)| (exponents(m), c.to_string()))
                    .collect(),
            )
        })
        .collect();
    let leads = basis
        .iter()
        .map(|p| canonical_terms(vec![(exponents(&p.leading_monomial(ORDER)), "1".into())]))
        .collect();
    digests(elements, leads)
}

/// The same two digests from the adapter's basis text (`1*x2^2+87*x1^1+1*x3^1`), whose first
/// term is the leading one.
fn text_digests(basis: &[String], variables: &[String]) -> (String, String) {
    let index: HashMap<&str, usize> = variables
        .iter()
        .enumerate()
        .map(|(i, name)| (name.as_str(), i))
        .collect();
    let term = |term: &str| -> (Vec<u32>, String) {
        let mut exponents = vec![0u32; variables.len()];
        let mut coefficient = "1".to_string();
        for factor in term.split('*') {
            match factor.split_once('^') {
                Some((name, e)) => exponents[index[name]] += e.parse::<u32>().expect("exponent"),
                None if factor.as_bytes()[0].is_ascii_digit() => coefficient = factor.to_string(),
                None => exponents[index[factor]] += 1,
            }
        }
        (exponents, coefficient)
    };
    let mut elements = Vec::with_capacity(basis.len());
    let mut leads = Vec::with_capacity(basis.len());
    for element in basis {
        let terms: Vec<(Vec<u32>, String)> = element.split('+').map(term).collect();
        leads.push(canonical_terms(vec![(terms[0].0.clone(), "1".into())]));
        elements.push(canonical_terms(terms));
    }
    digests(elements, leads)
}

fn f4_options(base: F4Options, a: &Args) -> F4Options {
    let w = a.workers;
    base.configured(|o| {
        o.parallel = F4Parallel {
            forward: if w == 1 {
                ParallelForward::Serial
            } else {
                ParallelForward::Auto { max_workers: w }
            },
            symbolic: if w == 1 {
                ParallelSymbolic::Serial
            } else {
                ParallelSymbolic::Auto { max_workers: w }
            },
        };
        o.limits.max_wall_time = Some(a.wall);
        o.diagnostics.measure_stages = a.stages;
        if let Some(gib) = a.live_gib {
            o.limits.max_live_bytes = gib << 30;
            o.limits.max_live_nonzeros = usize::MAX;
            o.limits.max_matrix_rows = usize::MAX;
            o.limits.max_matrix_columns = usize::MAX;
        }
    })
}

fn zeebra<const N: usize, F: FiniteField + KnownOrder>(
    a: &Args,
    system: &[MultivariatePolynomial<N, F>],
) -> String {
    let clock = Instant::now();
    let extra;
    let result: Result<Vec<MultivariatePolynomial<N, F>>, String> = match a.engine.as_str() {
        "f4" | "adaptive" => {
            let base = if a.engine == "f4" {
                F4Options::conventional()
            } else {
                F4Options::default()
            };
            let (result, s) = f4_reported(system, ORDER, &f4_options(base, a));
            let route = s
                .graded_route
                .as_ref()
                .map(|d| format!("{:?}", d.route))
                .unwrap_or_default();
            let st = &s.stages;
            let sig = &s.signature_stages;
            extra = format!(
                ",\"route\":{route:?},\"batches\":{},\"max_matrix_rows\":{},\"max_matrix_columns\":{},\
                 \"pairs_reduced\":{},\"zero_rows\":{},\"reducer_rows\":{},\"row_operations\":{},\
                 \"backward_products\":{},\"initial_nonzeros\":{},\
                 \"packed_batches\":{},\"packed_declined\":{},\"packed_row_xors\":{},\"packed_xor_words\":{},\
                 \"packed_tables\":{},\"packed_workspace_bytes\":{},\"parallel_batches\":{},\
                 \"symbolic_ns\":{},\"construction_ns\":{},\"elimination_ns\":{},\"forward_ns\":{},\
                 \"backward_ns\":{},\"extraction_ns\":{},\"interreduction_ns\":{},\
                 \"signature_remainder_ns\":{},\"engine_total_ns\":{}",
                s.batches,
                s.max_matrix_rows,
                s.max_matrix_columns,
                s.pairs_reduced,
                s.zero_rows,
                s.reducer_rows,
                s.row_operations,
                s.candidate_reduction.coefficient_products,
                s.total_initial_nonzeros,
                s.packed_gf2.batches,
                s.packed_gf2.declined_batches,
                s.packed_gf2.row_xors,
                s.packed_gf2.xor_words,
                s.packed_gf2.tables,
                s.packed_gf2.workspace_bytes,
                s.parallel_forward.batches,
                st.symbolic.as_nanos(),
                st.construction.as_nanos(),
                st.elimination.as_nanos(),
                st.forward.as_nanos(),
                st.backward.as_nanos(),
                st.extraction.as_nanos(),
                st.interreduction.as_nanos(),
                sig.sum().as_nanos(),
                s.total.as_nanos(),
            );
            result.map_err(|e| format!("{e:?}"))
        }
        "sig" => {
            let options = SigF4Options::default().configured(|o| {
                o.max_wall_time = Some(a.wall);
                o.workers = a.workers;
                o.measure_stages = a.stages;
                if let Some(gib) = a.live_gib {
                    o.max_live_bytes = Some(gib << 30);
                    o.max_matrix_rows = usize::MAX;
                    o.max_matrix_columns = usize::MAX;
                }
            });
            let (result, s) = sig_f4_reported(system, ORDER, &options);
            extra = format!(
                ",\"route\":\"Signature\",\"batches\":{},\"targets\":{},\"zero_rows\":{},\"products\":{},\
                 \"products_on_zero_rows\":{},\"max_matrix_rows\":{},\"max_matrix_columns\":{},\
                 \"lane_batches\":{},\"symbolic_ns\":{},\"elimination_ns\":{},\"interreduction_ns\":{},\"bookkeeping_ns\":{},\
                 \"engine_total_ns\":{}",
                s.batches,
                s.targets,
                s.zero_rows,
                s.coefficient_products,
                s.products_on_zero_rows,
                s.max_matrix_rows,
                s.max_matrix_columns,
                s.lane_batches,
                s.symbolic.as_nanos(),
                s.elimination.as_nanos(),
                s.interreduction.as_nanos(),
                s.bookkeeping.as_nanos(),
                s.total.as_nanos()
            );
            result.map_err(|e| format!("{e:?}"))
        }
        other => panic!("unknown engine {other}"),
    };
    let call = clock.elapsed();
    let rss = peak_rss(0);
    match result {
        Ok(basis) => {
            let (basis_sha256, leads_sha256) = zeebra_digests(&basis);
            let max_degree = basis.iter().map(|g| g.degree()).max().unwrap_or(0);
            format!(
                "\"status\":\"completed\",\"call_ns\":{},\"peak_rss_bytes\":{rss},\"basis\":{},\
                 \"max_degree\":{max_degree},\"basis_sha256\":\"{basis_sha256}\",\
                 \"leads_sha256\":\"{leads_sha256}\"{extra}",
                call.as_nanos(),
                basis.len()
            )
        }
        Err(e) => format!(
            "\"status\":\"refused\",\"call_ns\":{},\"peak_rss_bytes\":{rss},\"error\":{:?}{extra}",
            call.as_nanos(),
            e
        ),
    }
}

/// The `-v 2` round table: `[deg, sel, pairs, rows, columns, new, zero]` per round.
fn rounds(log: &str) -> Vec<[u64; 7]> {
    log.lines()
        .filter_map(|line| {
            let t: Vec<&str> = line.split_whitespace().collect();
            if t.len() < 11 || t[4] != "x" || t[8] != "new" || t[10] != "zero" {
                return None;
            }
            let n = |i: usize| t[i].parse::<u64>().ok();
            Some([n(0)?, n(1)?, n(2)?, n(3)?, n(5)?, n(7)?, n(9)?])
        })
        .collect()
}

fn datum(log: &str, label: &str) -> u64 {
    log.lines()
        .find(|line| line.trim_start().starts_with(label))
        .and_then(|line| line.split_whitespace().last()?.parse().ok())
        .unwrap_or(0)
}

fn msolve<const N: usize, F: FiniteField>(
    a: &Args,
    field: FieldSpec,
    system: &[MultivariatePolynomial<N, F>],
) -> String {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let mut instance = Instance::new(
        a.row.clone(),
        a.row.split('-').next().unwrap_or("mq"),
        field,
        names.clone(),
        system.iter().map(text).collect(),
        ORDER,
    );
    if a.row.starts_with("bool-") {
        instance = instance.transformed("field equations added");
    }
    let mut solver = MsolveSolver::new(&a.msolve, &a.work_dir);
    if a.engine == "msolve-boolean" {
        solver = solver.in_boolean_ring();
    }
    let version = solver
        .probe_version()
        .map(|v| v.version)
        .unwrap_or_else(|e| format!("unprobed: {e:?}"));
    let mut limits = Limits::wall(a.wall)
        .with_workers(a.workers)
        .with_tool_cap("-v 2");
    if a.engine == "msolve-f4" {
        limits = limits.with_tool_cap("--signature-f4 0");
    }
    let report: RunReport = solver.run(&instance, Task::ReducedGrobnerBasis, &limits);
    // msolve is the only child this process has waited for.
    let rss = peak_rss(-1);
    let log = report
        .log_path
        .as_ref()
        .and_then(|path| std::fs::read_to_string(path).ok())
        .unwrap_or_default();
    let stage = |name: &str| -> u128 {
        report
            .measurement
            .stages
            .iter()
            .find(|(label, _)| label == name)
            .map_or(0, |(_, d)| d.as_nanos())
    };
    let table = rounds(&log);
    let table_text: Vec<String> = table
        .iter()
        .map(|r| {
            let r: Vec<String> = r.iter().map(u64::to_string).collect();
            format!("[{}]", r.join(","))
        })
        .collect();
    let common = format!(
        "\"msolve_version\":{version:?},\"process_wall_ns\":{},\"peak_rss_bytes\":{rss},\
         \"f4_overall_ns\":{},\"f4_symbolic_ns\":{},\"f4_linear_algebra_ns\":{},\"f4_update_ns\":{},\
         \"f4_convert_ns\":{},\"f4_select_ns\":{},\"f4_reduce_gb_ns\":{},\
         \"computation_ns\":{},\"output_ns\":{},\
         \"rows_reduced\":{},\"pairs_reduced\":{},\"zero_reductions\":{},\"rounds\":[{}],\
         \"max_matrix_rows\":{},\"max_matrix_columns\":{},\"sum_matrix_rows\":{}",
        report.measurement.wall.as_nanos(),
        stage("f4/overall(elapsed)"),
        stage("f4/symbolic prep."),
        stage("f4/linear algebra"),
        stage("f4/update"),
        stage("f4/convert"),
        stage("f4/select"),
        stage("f4/reduce gb"),
        stage("msolve/computation time"),
        stage("msolve/output time"),
        datum(&log, "#rows reduced"),
        datum(&log, "#pairs reduced"),
        datum(&log, "#zero reductions"),
        table_text.join(","),
        table.iter().map(|r| r[3]).max().unwrap_or(0),
        table.iter().map(|r| r[4]).max().unwrap_or(0),
        table.iter().map(|r| r[3]).sum::<u64>(),
    );
    match &report.status {
        RunStatus::Complete(answer) => {
            let basis = answer.basis.as_deref().unwrap_or(&[]);
            let (basis_sha256, leads_sha256) = text_digests(basis, &names);
            format!(
                "\"status\":\"completed\",\"basis\":{},\"basis_sha256\":\"{basis_sha256}\",\
                 \"leads_sha256\":\"{leads_sha256}\",{common}",
                basis.len()
            )
        }
        other => format!(
            "\"status\":{:?},\"error\":{:?},{common}",
            other.tag(),
            format!("{other:?}").chars().take(400).collect::<String>()
        ),
    }
}

fn numbers(name: &str) -> Vec<usize> {
    name.split('-')
        .skip(1)
        .map(|part| part[1..].parse().expect("a number"))
        .collect()
}

fn cell<const N: usize, F: FiniteField + KnownOrder>(a: &Args, field: FieldSpec) {
    let v = numbers(&a.row);
    assert_eq!(v[0], N);
    let system: Vec<MultivariatePolynomial<N, F>> = if a.row.starts_with("mq-") {
        // The subfield row draws GF(2) coefficients and lifts them.
        if a.field == "gf2in256" {
            lifted::<N, F>(&dense_mq::<N, Zp2>(v[1], v[2] as u64))
        } else {
            dense_mq::<N, F>(v[1], v[2] as u64)
        }
    } else if a.row.starts_with("bool-") {
        assert_eq!(a.field, "gf2", "the boolean row is over GF(2)");
        boolean_mq::<N, F>(v[1], v[2] as u64)
    } else {
        panic!("unknown row {}", a.row)
    };
    let out = if a.engine.starts_with("msolve") {
        msolve(a, field, &system)
    } else {
        zeebra(a, &system)
    };
    println!(
        "{{\"row\":{:?},\"field\":{:?},\"variables\":{N},\"generators\":{},\"engine\":{:?},\
         \"workers\":{},\"stages\":{},\"live_gib\":{},{out}}}",
        a.row,
        a.field,
        system.len(),
        a.engine,
        a.workers,
        a.stages,
        a.live_gib.map_or("null".to_string(), |g| g.to_string()),
    );
}

fn dispatch<F: FiniteField + KnownOrder>(a: &Args, field: FieldSpec) {
    macro_rules! sized {
        ($($n:literal)*) => {
            match numbers(&a.row)[0] {
                $($n => cell::<$n, F>(a, field),)*
                n => panic!("no instantiation for {n} variables"),
            }
        };
    }
    sized!(6 8 10 11 12 13 14 16 18 20 22 24)
}

/// Item 1: one small system through each route at one worker and at four, as one line per run.
/// The three routes must return one basis; the line's counters say which kernel eliminated.
fn routes<const N: usize, F: FiniteField + KnownOrder>(
    label: &str,
    system: &[MultivariatePolynomial<N, F>],
) {
    for workers in [1usize, 4] {
        let mut digests = Vec::new();
        for engine in ["f4", "adaptive", "sig"] {
            let a = Args {
                field: label.to_string(),
                row: format!("routes-n{N}"),
                engine: engine.to_string(),
                workers,
                stages: false,
                wall: Duration::from_secs(300),
                live_gib: None,
                msolve: String::new(),
                work_dir: String::new(),
            };
            let out = zeebra(&a, system);
            let digest = out
                .split("\"basis_sha256\":\"")
                .nth(1)
                .map(|rest| rest[..64].to_string())
                .unwrap_or_else(|| panic!("{label} {engine} at {workers} did not complete: {out}"));
            digests.push(digest);
            println!(
                "{{\"element\":{label:?},\"variables\":{N},\"generators\":{},\"engine\":{engine:?},\
                 \"workers\":{workers},{out}}}",
                system.len()
            );
        }
        assert!(
            digests.windows(2).all(|pair| pair[0] == pair[1]),
            "{label}: the routes disagree at {workers} workers"
        );
    }
}

/// A GF(2) system's monomials with coefficient one over `F`.
fn lifted<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, Zp2>],
) -> Vec<MultivariatePolynomial<N, F>> {
    system
        .iter()
        .map(|p| {
            let terms: Vec<(Monomial<N>, F)> =
                p.terms().iter().map(|(m, _)| (*m, F::one())).collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn all_routes() {
    use zeebra::fields::{BinaryFieldElement, BinaryTower8, Gf256Mq};
    let unit = dense_mq::<8, Zp2>(8, 1);
    routes("Zp2", &unit);
    routes(
        "BinaryFieldElement<0b11>",
        &lifted::<8, BinaryFieldElement<0b11>>(&unit),
    );
    routes("Gf16", &dense_mq::<8, Gf16>(8, 1));
    routes("Gf256", &dense_mq::<8, Gf256>(8, 1));
    routes("Gf256Mq", &dense_mq::<8, Gf256Mq>(8, 1));
    routes("BinaryTower8", &dense_mq::<8, BinaryTower8>(8, 1));
    routes("Gf256, coefficients in GF(2)", &lifted::<8, Gf256>(&unit));
    routes(
        "BinaryTower8, coefficients in GF(2)",
        &lifted::<8, BinaryTower8>(&unit),
    );
    routes("Zp2 with field equations", &boolean_mq::<14, Zp2>(14, 1));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.iter().any(|a| a == "--routes") {
        all_routes();
        return;
    }
    let value = |flag: &str| {
        args.iter()
            .position(|a| a == flag)
            .map(|i| args[i + 1].clone())
    };
    let a = Args {
        field: value("--field").expect("--field"),
        row: value("--row").expect("--row"),
        engine: value("--engine").expect("--engine"),
        workers: value("--workers").map_or(1, |w| w.parse().expect("--workers")),
        stages: args.iter().any(|a| a == "--stages"),
        wall: Duration::from_secs(value("--wall-s").map_or(1200, |w| w.parse().expect("--wall-s"))),
        live_gib: value("--live-gib").map(|g| g.parse().expect("--live-gib")),
        msolve: value("--msolve").unwrap_or_else(|| "msolve".into()),
        work_dir: value("--work-dir").unwrap_or_else(|| ".".into()),
    };
    match a.field.as_str() {
        "gf2" => dispatch::<Zp2>(&a, FieldSpec::prime(2)),
        "gf16" => dispatch::<Gf16>(&a, FieldSpec::extension(2, 4, "t^4+t+1")),
        "gf256" | "gf2in256" => {
            dispatch::<Gf256>(&a, FieldSpec::extension(2, 8, "t^8+t^4+t^3+t+1"))
        }
        other => panic!("unknown field {other}"),
    }
}
