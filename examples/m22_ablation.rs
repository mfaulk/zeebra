//! M22's strategies, one table, every configuration asserted to return the same basis.
//!
//! M22-I. The plan's §11.1 ablation, with two departures that the earlier workstreams forced and
//! that are stated rather than quietly made:
//!
//! - **There is no mutant configuration**, because M22-D added no mutant mode. Its configurations D
//!   and Combined would be byte-identical to A and C. Inventing a mode to fill a row would be worse
//!   than the gap: see `docs/research/mutants.md` for why degree-first selection already gives
//!   lower-degree relations immediate priority.
//! - **A fixed batch cap is included**, because M22-A and M22-C established that it, not the
//!   uncapped baseline, is the reference a Hilbert-driven cap has to beat. §11.1 permits
//!   configurations "needed to isolate interaction effects", and without this one the strongest
//!   result in the milestone is attributed to the wrong cause.
//!
//! Every row reports **solve and certification separately and their total**, and the total is the
//! only figure a production decision may use — §11.1's "complete end-to-end computation time".
//!
//! ```text
//! cargo run --release --example m22_ablation
//! cargo run --release --example m22_ablation -- list
//! cargo run --release --example m22_ablation -- katsura-7
//! ```
//!
//! Variable order is held fixed at the generated layout throughout, so its effect is not
//! attributed to whichever F4 strategy happened to vary alongside it.

use std::time::Instant;

use zeebra::{
    fields::PrimeFieldElement64,
    grobner::{
        benchmark_systems::{cyclic, katsura, planted},
        certify_f4_output, classify_ideal, f4_reported, F4Diagnostics, F4Limits, F4Options,
        F4Pairs, F4Statistics, HilbertSelection, IdealClass, PairSchedule,
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

type P = PrimeFieldElement64<2_147_483_647>;

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The ablation matrix.
///
/// Named as §11.1 names them, with the two departures the module docs explain.
fn configurations() -> Vec<(&'static str, F4Options)> {
    let base = || {
        (F4Options::conventional()).configured(|options| {
            options.diagnostics = F4Diagnostics {
                profile_degrees: true,
                ..F4Diagnostics::default()
            };
            options.limits = F4Limits {
                max_matrix_columns: 60_000,
                max_live_bytes: 400_000_000,
                max_batches: Some(20_000),
                ..F4Limits::default()
            };
        })
    };
    vec![
        ("Baseline", base()),
        (
            "A  small-mult monomial",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    schedule: PairSchedule::SmallMultiplierMonomial,
                    ..base().pairs
                };
            }),
        ),
        (
            "A' small-mult degree",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    schedule: PairSchedule::SmallMultiplierDegree,
                    ..base().pairs
                };
            }),
        ),
        (
            "B  hilbert observe",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    hilbert: HilbertSelection::Observe,
                    ..base().pairs
                };
            }),
        ),
        (
            "C  A + hilbert+16",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    schedule: PairSchedule::SmallMultiplierMonomial,
                    hilbert: HilbertSelection::CertifiedLimited { slack: 16 },
                    ..base().pairs
                };
            }),
        ),
        (
            "Cap  fixed cap 64",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    max_pairs_per_batch: Some(64),
                    ..base().pairs
                };
            }),
        ),
        (
            "A+Cap",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    schedule: PairSchedule::SmallMultiplierMonomial,
                    max_pairs_per_batch: Some(64),
                    ..base().pairs
                };
            }),
        ),
        (
            "D  = A (no mutant mode)",
            (base()).configured(|options| {
                options.pairs = F4Pairs {
                    schedule: PairSchedule::SmallMultiplierMonomial,
                    ..base().pairs
                };
            }),
        ),
    ]
}

/// One measured configuration.
struct Row {
    label: String,
    pairs: usize,
    batches: usize,
    degree: u64,
    columns: usize,
    peak_bytes: usize,
    solve: f64,
    certify: f64,
    elements: usize,
    note: String,
}

fn header() {
    println!(
        "| {:<24} | {:>6} | {:>5} | {:>3} | {:>7} | {:>8} | {:>9} | {:>8} | {:>9} | {:>4} |",
        "configuration",
        "pairs",
        "batch",
        "deg",
        "cols",
        "peak MB",
        "solve ms",
        "cert ms",
        "total ms",
        "|G|"
    );
    println!(
        "|{}|{}|{}|{}|{}|{}|{}|{}|{}|{}|",
        "-".repeat(26),
        "-".repeat(8),
        "-".repeat(7),
        "-".repeat(5),
        "-".repeat(9),
        "-".repeat(10),
        "-".repeat(11),
        "-".repeat(10),
        "-".repeat(11),
        "-".repeat(6),
    );
}

fn print_row(row: &Row) {
    if !row.note.is_empty() {
        println!("| {:<24} | {} |", truncate(&row.label, 24), row.note);
        return;
    }
    println!(
        "| {:<24} | {:>6} | {:>5} | {:>3} | {:>7} | {:>8} | {:>9} | {:>8} | {:>9} | {:>4} |",
        truncate(&row.label, 24),
        row.pairs,
        row.batches,
        row.degree,
        row.columns,
        format!("{:.1}", row.peak_bytes as f64 / 1e6),
        format!("{:.1}", row.solve),
        format!("{:.1}", row.certify),
        format!("{:.1}", row.solve + row.certify),
        row.elements,
    );
}

fn truncate(s: &str, width: usize) -> String {
    if s.chars().count() <= width {
        s.to_string()
    } else {
        format!("{}…", s.chars().take(width - 1).collect::<String>())
    }
}

fn measure(
    label: &str,
    statistics: &F4Statistics,
    solve: f64,
    certify: f64,
    elements: usize,
) -> Row {
    Row {
        label: label.to_string(),
        pairs: statistics.pairs_reduced,
        batches: statistics.batches,
        degree: statistics.max_pair_degree,
        columns: statistics.max_matrix_columns,
        peak_bytes: statistics.max_estimated_bytes,
        solve,
        certify,
        elements,
        note: String::new(),
    }
}

/// §11.4's verification, in full, on one computed basis.
///
/// Five checks. Buchberger's criterion; every original generator reduces to zero; the result
/// generates nothing outside the input ideal; the basis is reduced; and exact comparison against
/// the reference.
///
/// The first, second and fourth are `certify_f4_output`. The third and fifth are both the equality
/// assertion: a reduced Gröbner basis is unique for an ideal and an order, so equality with the
/// baseline's *is* the statement that the ideal did not change. That is why it is an assertion and
/// not a column — a differing basis is a defect, and reporting it in a table would bury it.
fn verify<const N: usize, F: FiniteField>(
    label: &str,
    generators: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
    reference: Option<&[MultivariatePolynomial<N, F>]>,
) -> f64 {
    if let Some(reference) = reference {
        assert_eq!(
            basis, reference,
            "{}: the reduced Gröbner basis is not the baseline's — a strategy changed the answer",
            label
        );
    }
    let report = certify_f4_output(generators, basis, GREVLEX);
    assert!(
        report.is_complete(),
        "{}: certification failed — {:?}",
        label,
        report.first_failure()
    );
    report.elapsed.as_secs_f64() * 1e3
}

/// Run the whole ablation on one system.
fn ablate<const N: usize, F: FiniteField>(
    name: &str,
    system: &[MultivariatePolynomial<N, F>],
    note: &str,
) {
    println!("### {}", name);
    println!();
    if !note.is_empty() {
        println!("{}", note);
        println!();
    }

    let mut reference: Option<Vec<MultivariatePolynomial<N, F>>> = None;
    let mut rows: Vec<Row> = Vec::new();
    let mut dimension: Option<IdealClass> = None;

    for (label, options) in configurations() {
        let at = Instant::now();
        let (result, statistics) = f4_reported(system, GREVLEX, &options);
        let solve = at.elapsed().as_secs_f64() * 1e3;

        match result {
            Err(e) => rows.push(Row {
                label: label.to_string(),
                note: e.to_string(),
                pairs: 0,
                batches: 0,
                degree: 0,
                columns: 0,
                peak_bytes: 0,
                solve,
                certify: 0.0,
                elements: 0,
            }),
            Ok(basis) => {
                let certify = verify(label, system, &basis, reference.as_deref());
                if dimension.is_none() {
                    dimension = Some(classify_ideal(&basis, GREVLEX));
                }
                let elements = basis.len();
                if reference.is_none() {
                    reference = Some(basis);
                }
                rows.push(measure(label, &statistics, solve, certify, elements));
            }
        }
    }

    println!(
        "- {} variables, {} generators; the ideal is {}",
        N,
        system.len(),
        match dimension {
            Some(IdealClass::ZeroDimensional) => "zero-dimensional",
            Some(IdealClass::PositiveDimensional) => "positive-dimensional",
            Some(IdealClass::Unit) => "the whole ring — inconsistent",
            None => "of undetermined dimension (nothing finished)",
        }
    );
    println!();
    header();
    for row in &rows {
        print_row(row);
    }
    println!();
}

/// A nonradical ideal: `<x^2, y^2>` has the origin as its only point, with multiplicity.
fn nonradical() -> Vec<MultivariatePolynomial<3, P>> {
    ["x^2", "y^2", "z^2 - z"]
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).expect("parses"))
        .collect()
}

/// A positive-dimensional ideal: `z` appears in no generator.
fn positive_dimensional() -> Vec<MultivariatePolynomial<3, P>> {
    ["x^2 - y", "x*y - 1"]
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, ["x", "y", "z"]).expect("parses"))
        .collect()
}

fn instances() -> Vec<&'static str> {
    vec![
        "katsura-5",
        "katsura-6",
        "katsura-7",
        "cyclic-5",
        "cyclic-6",
        "planted-6",
        "nonradical",
        "positive-dimensional",
    ]
}

fn run_instance(name: &str) {
    match name {
        "katsura-5" => ablate("katsura-5", &katsura::<5, P>(), "Regression against M16."),
        "katsura-6" => ablate("katsura-6", &katsura::<6, P>(), "Regression against M16."),
        "katsura-7" => ablate(
            "katsura-7",
            &katsura::<7, P>(),
            "The largest classical instance in the corpus; M16's hardest grevlex case.",
        ),
        "cyclic-5" => ablate(
            "cyclic-5",
            &cyclic::<5, P>(),
            "Different Gröbner geometry from katsura.",
        ),
        "cyclic-6" => ablate("cyclic-6", &cyclic::<6, P>(), ""),
        "planted-6" => {
            let point: Vec<P> = (0..6).map(|i| P::new(7 + 11 * i as u64)).collect();
            ablate(
                "planted-6",
                &planted::<6, P>(&point),
                "An easy-lex counterexample: the lex basis is triangular by construction.",
            )
        }
        "nonradical" => ablate(
            "nonradical",
            &nonradical(),
            "`<x^2, y^2, z^2 - z>` — the origin with multiplicity, so radical membership is not \
             the same question as ideal membership.",
        ),
        "positive-dimensional" => ablate(
            "positive-dimensional",
            &positive_dimensional(),
            "`z` appears in no generator, so the ideal is positive-dimensional and every \
             configuration has to terminate on it anyway.",
        ),
        other => println!("unknown instance `{}`; `-- list` names them.\n", other),
    }
}

fn main() {
    let argument = std::env::args().nth(1);
    if argument.as_deref() == Some("list") {
        println!("instances:");
        for name in instances() {
            println!("  {}", name);
        }
        return;
    }

    println!("# M22 ablation");
    println!();
    println!(
        "Configuration: `F4Options::conventional()` as the baseline, with `profile_degrees`, \
         `max_matrix_columns = 60_000`, `max_live_bytes = 400 MB`, `max_batches = 20_000`, grevlex \
         throughout. Variable order is the generated layout on every row, so its effect is not \
         attributed to whichever F4 strategy varied alongside it. Reproduce with `cargo run --release --example m22_ablation`."
    );
    println!();
    println!(
        "**`total ms` is solve plus certification, and it is the only column a production decision \
         may use.** Every row's basis is asserted equal to the baseline's and certified: every \
         original generator reduces to zero modulo it, Buchberger's criterion holds, and it is \
         reduced. A differing basis would be a defect, so it is an assertion rather than a column."
    );
    println!();
    println!(
        "There is **no mutant row**: M22-D added no mutant mode, so §11.1's D and Combined would be \
         identical to A and C. `D = A` is printed to make the gap explicit rather than silent."
    );
    println!();

    match argument {
        Some(name) => run_instance(&name),
        None => {
            for name in instances() {
                run_instance(name);
            }
        }
    }
}
