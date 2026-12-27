//! #2431: one panel row against Di Muzio–Semaev (ePrint 2026/3007): the degree of regularity of
//! the leading forms, what each exact engine reached and the pairs it formed, rejected and
//! reduced. The paper's pair bounds are computed from `(n, q, d_reg)` by
//! `research/2431-solving-degree-bounds/bounds.py`, which reads these records.
//!
//! ```text
//! cargo run --release --features research-sigf4 --example solving_degree_bounds -- \
//!     --field gf2|gf7|gf31|m31|goldilocks --row ROW [--seed S] [--catalog FILE] \
//!     [--engine f4|sigf4|both] [--field-equations auto|on|off] [--wall-s S] [--workers W]
//! ```
//!
//! `ROW` is `mq-homogeneous-N` (#2479's `m = n` quadratic forms at `--seed`), `mq-dense-N` (#945's
//! planted `m = 2n` family at `--seed`, full density, half density over `gf2`), `katsura-N` (`N`
//! variables), or the `id` of a `corpus-instance-v1` record in `--catalog`, such as a
//! `tools/permutation_corpus.py` Poseidon2 rung. `--field-equations auto` appends `x_i^q - x_i`
//! when `q <= 8`, the regime the paper's `R^h` differs from the polynomial ring in.
//!
//! One JSON line. Every counter is read from outside the engines through counters they already
//! publish; nothing is added to `f4/` or `sigf4/`.
//!
//! **`top_forms`**: the paper's `d_reg` is the first degree at which the leading forms span every
//! form of that degree in `R^h = F_q[x] / <x_i^q>`. It is read off the Hilbert function of the
//! leading ideal of a grevlex basis of the top forms (with `x_i^q` adjoined when the field
//! equations are on), computed by conventional F4; the counters of that computation are what the
//! planning-feature question costs. The semiregular prediction for the same degrees is beside it.
//!
//! **`f4`**: conventional F4 (`F4Options::conventional()`, every pair criterion, `profile_degrees`
//! on). `max_pair_degree` is the largest lcm degree selected, `max_monomial_degree` the largest
//! matrix column degree — the paper's "degree of a polynomial processed" — and `step_degrees`
//! the batch sequence. `pairs_inserted` are the pairs the Gebauer–Möller update put in the queue,
//! `rejected_gebauer_moller` those it discarded at insertion or removed unselected (criteria M, F
//! and B together; the split is not counted), `pairs_considered` those taken off the queue,
//! `rejected_product` and `rejected_chain` the selection-time discards, and `pairs_reduced` the
//! pairs that reached a matrix — the paper's processed pairs. `batches` holds one entry per
//! matrix from a `BatchObserver`: its lcm degree, pairs, rows, columns, and how many columns sit
//! at or above that degree, since a batch selected at degree `d` can be a degree-`(d − 1)`
//! reduction under a few degree-`d` pivot columns.
//!
//! **`sigf4`**: the signature engine (`SigF4Options::default()`, `measure_stages` on): pairs
//! created, the rejections by criterion, targets reduced, zero reductions and the largest
//! signature degree of a round.

#[path = "support/basis_digest.rs"]
mod basis_digest;

use std::time::{Duration, Instant};
use zeebra::{
    fields::{PrimeFieldElement64, Zp2, Zp2147483647, Zp31, Zp7},
    grobner::{
        benchmark_systems::{homogeneous_mq, katsura},
        external::corpus,
        f4::{macaulay::MacaulayMatrix, BatchObserver, MonicBasis},
        f4_observed_reported,
        field_equations::with_field_equations,
        hilbert::{is_homogeneous, top_forms, HilbertSeries, SemiregularSeries},
        sigf4::{sig_f4_reported, SigF4Options},
        CriticalPair, F4Diagnostics, F4Limits, F4Options, F4Parallel, F4Statistics,
        ParallelForward, ParallelSymbolic,
    },
    util::Json,
    FiniteField, KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial,
};

/// One conventional matrix as built: how many of its columns sit at the batch's lcm degree and
/// how many below it. The paper's `d_solv` counts the degree of a polynomial processed, and a
/// batch selected at degree `d` can be a degree-`(d − 1)` reduction with a few degree-`d` pivot
/// columns, which only this split can tell apart.
struct Batch {
    degree: u64,
    pairs: usize,
    rows: usize,
    columns: usize,
    columns_at_degree: usize,
    columns_above_degree: usize,
    nonzeros: usize,
}

#[derive(Default)]
struct Matrices {
    batches: Vec<Batch>,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Matrices {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        self.batches.push(Batch {
            degree: pairs.iter().map(|p| p.degree).max().unwrap_or(0),
            pairs: pairs.len(),
            rows: 0,
            columns: 0,
            columns_at_degree: 0,
            columns_above_degree: 0,
            nonzeros: 0,
        });
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        if let Some(batch) = self.batches.last_mut() {
            batch.rows = matrix.num_rows();
            batch.columns = matrix.num_columns();
            batch.nonzeros = matrix.nonzeros();
            for column in matrix.columns() {
                let degree = column.degree();
                if degree == batch.degree {
                    batch.columns_at_degree += 1;
                } else if degree > batch.degree {
                    batch.columns_above_degree += 1;
                }
            }
        }
    }
}

fn batches_json(matrices: &Matrices) -> Json {
    Json::Array(
        matrices
            .batches
            .iter()
            .map(|b| {
                Json::object([
                    ("degree", Json::int(b.degree)),
                    ("pairs", size(b.pairs)),
                    ("rows", size(b.rows)),
                    ("columns", size(b.columns)),
                    ("columns_at_degree", size(b.columns_at_degree)),
                    ("columns_above_degree", size(b.columns_above_degree)),
                    ("nonzeros", size(b.nonzeros)),
                ])
            })
            .collect(),
    )
}

/// Conventional F4 under `options`, observed.
fn conventional_run<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    args: &Args,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, String>,
    F4Statistics,
    Json,
) {
    let mut matrices = Matrices::default();
    let (result, s) =
        f4_observed_reported(system, ORDER, &conventional_options(args), &mut matrices);
    (
        result.map_err(|e| e.to_string()),
        s,
        batches_json(&matrices),
    )
}

type Goldilocks = PrimeFieldElement64<18446744069414584321>;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// `--field-equations auto` adjoins them up to this characteristic.
const AUTO_FIELD_EQUATIONS_UP_TO: u64 = 8;

struct Args {
    field: String,
    row: String,
    seed: u64,
    catalog: Option<String>,
    engine: String,
    field_equations: String,
    workers: usize,
    wall: Duration,
}

fn parse_args(raw: &[String]) -> Result<Args, String> {
    let mut args = Args {
        field: String::new(),
        row: String::new(),
        seed: 0,
        catalog: None,
        engine: "both".into(),
        field_equations: "auto".into(),
        workers: 1,
        wall: Duration::from_secs(600),
    };
    let mut it = raw.iter();
    while let Some(flag) = it.next() {
        let value = it.next().ok_or(format!("{flag} takes a value"))?;
        let number = || value.parse::<u64>().map_err(|_| format!("{flag} {value}"));
        match flag.as_str() {
            "--field" => args.field = value.clone(),
            "--row" => args.row = value.clone(),
            "--seed" => args.seed = number()?,
            "--catalog" => args.catalog = Some(value.clone()),
            "--engine" => args.engine = value.clone(),
            "--field-equations" => args.field_equations = value.clone(),
            "--workers" => args.workers = number()?.max(1) as usize,
            "--wall-s" => args.wall = Duration::from_secs(number()?),
            _ => return Err(format!("unknown flag {flag}")),
        }
    }
    if !["f4", "sigf4", "both"].contains(&args.engine.as_str()) {
        return Err("--engine f4|sigf4|both".into());
    }
    if !["auto", "on", "off"].contains(&args.field_equations.as_str()) {
        return Err("--field-equations auto|on|off".into());
    }
    if args.row.is_empty() {
        return Err("--row is required".into());
    }
    Ok(args)
}

fn size(n: usize) -> Json {
    Json::size(n)
}

/// The trailing number of `prefix-N`, if `row` has that shape.
fn trailing(row: &str, prefix: &str) -> Option<usize> {
    row.strip_prefix(prefix)
        .and_then(|rest| rest.parse::<usize>().ok())
}

/// The variable count of a row, before any type is chosen: the `N` of a generated row, or the
/// record's variable count.
fn variables_of(row: &str, catalog: Option<&str>) -> Result<usize, String> {
    for prefix in ["mq-homogeneous-", "mq-dense-", "katsura-"] {
        if let Some(n) = trailing(row, prefix) {
            return Ok(n);
        }
    }
    let catalog = catalog.ok_or(format!("{row}: not a generated row and no --catalog"))?;
    let text = std::fs::read_to_string(catalog).map_err(|e| format!("{catalog}: {e}"))?;
    let records = Json::parse(&text).map_err(|e| format!("{catalog}: not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(row))
        .ok_or(format!("{catalog}: no record {row}"))?;
    Ok(record.get("variables").map_or(0, |v| v.items().len()))
}

/// A record's equations as polynomials, from its exponent vectors and residues.
fn catalog_system<const N: usize, F: KnownOrder>(
    catalog: &str,
    row: &str,
    modulus: u64,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    let text = std::fs::read_to_string(catalog).map_err(|e| format!("{catalog}: {e}"))?;
    let records = Json::parse(&text).map_err(|e| format!("{catalog}: not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(row))
        .ok_or(format!("{catalog}: no record {row}"))?;
    let string = |j: Option<&Json>| j.and_then(Json::as_str).unwrap_or("").to_string();
    if string(record.get("schema")) != "corpus-instance-v1"
        || string(record.get("order")) != "grevlex"
    {
        return Err(format!("{row}: not a grevlex corpus-instance-v1 record"));
    }
    let characteristic = string(record.get("field").and_then(|f| f.get("characteristic")));
    if characteristic != modulus.to_string() {
        return Err(format!(
            "{row}: characteristic {characteristic} is not --field's {modulus}"
        ));
    }
    let mut system = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let mut terms: Vec<(Monomial<N>, F)> = Vec::new();
        for term in equation.items() {
            let coefficient = string(term.get("coefficient").and_then(|c| c.items().first()))
                .parse::<u64>()
                .map_err(|e| format!("{row}: coefficient: {e}"))?;
            let exponents: Vec<u32> = term
                .get("exponents")
                .map_or(&[][..], Json::items)
                .iter()
                .map(|e| e.as_int().unwrap_or(0) as u32)
                .collect();
            if exponents.len() != N {
                return Err(format!(
                    "{row}: an exponent vector of length {}",
                    exponents.len()
                ));
            }
            let coefficient = F::new(coefficient);
            if coefficient != F::zero() {
                terms.push((Monomial::new(&exponents), coefficient));
            }
        }
        system.push(MultivariatePolynomial::new(&terms));
    }
    Ok(system)
}

/// The row's generators, without field equations.
fn system_of<const N: usize, F: KnownOrder>(
    args: &Args,
    modulus: u64,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    if trailing(&args.row, "mq-homogeneous-").is_some() {
        return Ok(homogeneous_mq::homogeneous_mq::<N, F>(args.seed));
    }
    if trailing(&args.row, "katsura-").is_some() {
        return Ok(katsura::<N, F>());
    }
    if trailing(&args.row, "mq-dense-").is_some() {
        // #945's row at full density; over GF(2) a full-density generator is one polynomial, so the
        // family's only row there is the half-density one, as `sig_f4_study` generates it.
        let density = if modulus == 2 { 500 } else { 1000 };
        let instance = corpus::dense_mq_shaped(N, 2 * N, density, args.seed, modulus, ORDER, true);
        let names: Vec<&str> = instance.variables.iter().map(String::as_str).collect();
        let names: [&str; N] = names
            .try_into()
            .map_err(|_| format!("{}: {} variables", args.row, instance.variables.len()))?;
        return instance
            .system
            .iter()
            .map(|s| {
                MultivariatePolynomial::parse(s, names).map_err(|e| format!("{}: {e}", args.row))
            })
            .collect();
    }
    let catalog = args.catalog.as_deref().ok_or(format!(
        "{}: not a generated row and no --catalog",
        args.row
    ))?;
    catalog_system::<N, F>(catalog, &args.row, modulus)
}

fn limits(args: &Args) -> F4Limits {
    F4Limits {
        max_wall_time: Some(args.wall),
        ..F4Limits::default()
    }
}

fn conventional_options(args: &Args) -> F4Options {
    (F4Options::conventional()).configured(|options| {
        options.limits = limits(args);
        options.parallel = F4Parallel {
            forward: match args.workers {
                1 => ParallelForward::Serial,
                max_workers => ParallelForward::Auto { max_workers },
            },
            symbolic: match args.workers {
                1 => ParallelSymbolic::Serial,
                max_workers => ParallelSymbolic::Auto { max_workers },
            },
        };
        options.diagnostics = F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        };
    })
}

/// The conventional engine's counters the paper's quantities are read against.
fn conventional_counters(s: &F4Statistics) -> Json {
    let degrees = s
        .degrees
        .iter()
        .map(|d| {
            Json::object([
                ("degree", Json::int(d.degree)),
                ("pairs_considered", size(d.pairs_considered)),
                (
                    "pairs_rejected_at_selection",
                    size(d.pairs_rejected_by_criteria),
                ),
                ("pairs_reduced", size(d.pairs_reduced)),
                ("batches", size(d.batches)),
                ("reducer_rows", size(d.reducer_rows)),
                ("pair_rows", size(d.candidate_rows)),
                ("new_pivots", size(d.candidate_rank_contribution)),
                ("zero_reductions", size(d.dependent_candidate_rows)),
                ("max_rows", size(d.max_matrix_rows)),
                ("max_columns", size(d.max_matrix_columns)),
                ("new_basis_elements", size(d.new_basis_elements)),
                (
                    "new_elements_below_degree",
                    size(d.new_elements_below_degree),
                ),
                ("max_column_degree", Json::int(d.max_column_degree)),
            ])
        })
        .collect();
    Json::object([
        ("batches", size(s.common.batches)),
        ("elements_added", size(s.common.elements_added)),
        ("max_pair_degree", Json::int(s.max_pair_degree)),
        ("max_monomial_degree", Json::int(s.max_monomial_degree)),
        (
            "step_degrees",
            Json::Array(s.step_degrees.iter().map(|&d| Json::int(d)).collect()),
        ),
        ("pair_updates", size(s.pair_update.updates)),
        ("pairs_inserted", size(s.pair_update.pairs_inserted)),
        ("rejected_gebauer_moller", size(s.criteria.gebauer_moller)),
        ("pairs_considered", size(s.pairs_considered)),
        ("rejected_product", size(s.criteria.product)),
        ("rejected_chain", size(s.criteria.chain)),
        ("pairs_reduced", size(s.pairs_reduced)),
        ("zero_rows", size(s.zero_rows)),
        ("reducer_rows", size(s.reducer_rows)),
        ("max_matrix_rows", size(s.common.max_matrix_rows)),
        ("max_matrix_columns", size(s.common.max_matrix_columns)),
        ("degrees", Json::Array(degrees)),
    ])
}

/// A basis's leading monomials and the Hilbert function of their ideal, `H(0..=up_to)`.
fn hilbert_of<const N: usize, F: KnownOrder>(
    basis: &[MultivariatePolynomial<N, F>],
    up_to: u64,
) -> Result<(Vec<Monomial<N>>, Vec<i128>), String> {
    let leads: Vec<Monomial<N>> = basis.iter().map(|p| p.leading_monomial(ORDER)).collect();
    let series = HilbertSeries::of_monomial_ideal(&leads).map_err(|e| format!("{e:?}"))?;
    let values = series.values(up_to).map_err(|e| format!("{e:?}"))?;
    Ok((leads, values))
}

/// The paper's `d_reg`: the first degree at which the leading forms' ideal holds every form.
fn first_zero(values: &[i128]) -> Option<u64> {
    values.iter().position(|&v| v == 0).map(|d| d as u64)
}

/// The top-form side: `d_reg` from a basis of the leading forms, its cost, and the prediction.
fn top_form_record<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    field_equations: bool,
    modulus: u64,
    args: &Args,
) -> (Option<u64>, Json) {
    let mut top = top_forms(system);
    let mut degrees: Vec<u64> = system.iter().map(|p| p.degree()).collect();
    if field_equations {
        for i in 0..N {
            let mut power = [0u32; N];
            power[i] = modulus as u32;
            top.push(MultivariatePolynomial::new(&[(
                Monomial::new(&power),
                F::one(),
            )]));
        }
        degrees.extend(std::iter::repeat_n(modulus, N));
    }
    // Past the Macaulay bound of the `N` largest degrees nothing homogeneous is left to find.
    let mut sorted = degrees.clone();
    sorted.sort_unstable_by(|a, b| b.cmp(a));
    let macaulay: u64 = sorted.iter().take(N).map(|d| d - 1).sum::<u64>() + 1;
    let up_to = macaulay + 2;
    let predicted = SemiregularSeries::new(N, &degrees, up_to)
        .ok()
        .and_then(|s| s.degree_of_regularity());

    let started = Instant::now();
    let (result, s, batches) = conventional_run(&top, args);
    let call = started.elapsed();
    let mut fields = vec![
        ("generators", size(top.len())),
        (
            "input_degrees",
            Json::Array(degrees.iter().map(|&d| Json::int(d)).collect()),
        ),
        ("macaulay_bound", Json::int(macaulay)),
        ("semiregular_dreg", predicted.map_or(Json::Null, Json::int)),
        ("call_ns", Json::nanos(call)),
        ("f4", conventional_counters(&s)),
        ("batches", batches),
    ];
    let dreg = match result {
        Err(error) => {
            fields.push(("status", Json::string(format!("stopped: {error}"))));
            None
        }
        Ok(basis) => match hilbert_of(&basis, up_to) {
            Err(error) => {
                fields.push(("status", Json::string(format!("hilbert: {error}"))));
                None
            }
            Ok((leads, values)) => {
                let dreg = first_zero(&values);
                let lead_degrees: Vec<u64> = leads.iter().map(Monomial::degree).collect();
                fields.extend([
                    ("status", Json::string("complete")),
                    ("basis_elements", size(basis.len())),
                    (
                        "max_lead_degree",
                        Json::int(lead_degrees.iter().copied().max().unwrap_or(0)),
                    ),
                    (
                        "hilbert",
                        Json::Array(values.iter().map(|&v| Json::int(v)).collect()),
                    ),
                    ("dreg", dreg.map_or(Json::Null, Json::int)),
                ]);
                dreg
            }
        },
    };
    (dreg, Json::object(fields))
}

fn conventional_record<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    modulus: u64,
    args: &Args,
) -> Json {
    let started = Instant::now();
    let (result, s, batches) = conventional_run(system, args);
    let call = started.elapsed();
    let mut fields = vec![
        ("call_ns", Json::nanos(call)),
        ("counters", conventional_counters(&s)),
        ("batches", batches),
    ];
    fields.extend(basis_fields(result, modulus));
    Json::object(fields)
}

fn signature_record<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    modulus: u64,
    args: &Args,
) -> Json {
    let options = (SigF4Options::default()).configured(|options| {
        options.max_wall_time = Some(args.wall);
        options.workers = args.workers;
        options.measure_stages = true;
    });
    let started = Instant::now();
    let (result, s) = sig_f4_reported(system, ORDER, &options);
    let call = started.elapsed();
    let rounds = s
        .batch_series
        .iter()
        .map(|b| {
            Json::object([
                ("degree", Json::int(b.degree)),
                ("entries", size(b.entries)),
                ("selected", size(b.selected)),
                ("rows", size(b.rows)),
                ("columns", size(b.columns)),
                ("rejected_product", size(b.rejected_product)),
                ("rejected_koszul", size(b.rejected_koszul)),
                ("rejected_zero_row", size(b.rejected_zero_row)),
                ("rejected_rewrite", size(b.rejected_rewrite)),
                ("rejected_duplicate", size(b.rejected_duplicate)),
                ("zero_rows", size(b.zero_rows)),
            ])
        })
        .collect();
    let counters = Json::object([
        ("batches", size(s.common.batches)),
        ("elements_added", size(s.common.elements_added)),
        (
            "max_round_degree",
            Json::int(s.batch_series.iter().map(|b| b.degree).max().unwrap_or(0)),
        ),
        ("pairs_created", size(s.pairs_created)),
        ("pairs_singular", size(s.pairs_singular)),
        ("rejected_product", size(s.rejected_product)),
        ("rejected_koszul", size(s.rejected_koszul)),
        ("rejected_zero_row", size(s.rejected_zero_row)),
        ("rejected_rewrite", size(s.rejected_rewrite)),
        ("rejected_duplicate", size(s.rejected_duplicate)),
        ("targets", size(s.targets)),
        ("reductions_to_zero", size(s.reductions_to_zero)),
        ("zero_rows", size(s.zero_rows)),
        ("reducer_rows", size(s.reducer_rows)),
        ("max_matrix_rows", size(s.common.max_matrix_rows)),
        ("max_matrix_columns", size(s.common.max_matrix_columns)),
        ("signature_basis_elements", size(s.signature_basis_elements)),
        ("syzygy_signatures", size(s.syzygy_signatures)),
        ("rounds", Json::Array(rounds)),
    ]);
    let mut fields = vec![("call_ns", Json::nanos(call)), ("counters", counters)];
    fields.extend(basis_fields(result.map_err(|e| e.to_string()), modulus));
    Json::object(fields)
}

/// What a finished engine says about its basis: digest, size, the leading ideal's Hilbert
/// function and the largest leading-monomial degree.
fn basis_fields<const N: usize, F: KnownOrder>(
    result: Result<Vec<MultivariatePolynomial<N, F>>, String>,
    modulus: u64,
) -> Vec<(&'static str, Json)> {
    match result {
        Err(error) => vec![("status", Json::string(format!("stopped: {error}")))],
        Ok(basis) => {
            let max_lead = basis
                .iter()
                .map(|p| p.leading_monomial(ORDER).degree())
                .max()
                .unwrap_or(0);
            let hilbert = hilbert_of(&basis, max_lead + 2)
                .map(|(_, v)| Json::Array(v.iter().map(|&v| Json::int(v)).collect()))
                .unwrap_or(Json::Null);
            vec![
                ("status", Json::string("complete")),
                (
                    "basis_m33",
                    Json::string(basis_digest::basis_digest(&basis, modulus.into())),
                ),
                ("basis_elements", size(basis.len())),
                ("max_lead_degree", Json::int(max_lead)),
                ("lead_hilbert", hilbert),
            ]
        }
    }
}

fn run<const N: usize, F: KnownOrder>(args: &Args, modulus: u64) -> Json {
    let system = match system_of::<N, F>(args, modulus) {
        Ok(system) => system,
        Err(error) => {
            return Json::object([
                ("schema", Json::string("solving-degree-bounds-v1")),
                ("row", Json::string(&args.row)),
                ("status", Json::string(format!("input: {error}"))),
            ])
        }
    };
    let field_equations = match args.field_equations.as_str() {
        "on" => true,
        "off" => false,
        _ => modulus <= AUTO_FIELD_EQUATIONS_UP_TO,
    };
    let solved = if field_equations {
        with_field_equations(&system).expect("a prime modulus fits an exponent")
    } else {
        system.clone()
    };
    let degrees: Vec<u64> = system.iter().map(|p| p.degree()).collect();
    let terms: Vec<usize> = system.iter().map(|p| p.terms().len()).collect();
    let (dreg, top) = top_form_record(&system, field_equations, modulus, args);
    let mut fields = vec![
        ("schema", Json::string("solving-degree-bounds-v1")),
        ("row", Json::string(&args.row)),
        ("field", Json::string(&args.field)),
        ("q", Json::string(modulus.to_string())),
        ("n", size(N)),
        ("m", size(system.len())),
        ("seed", Json::int(args.seed)),
        (
            "degrees",
            Json::Array(degrees.iter().map(|&d| Json::int(d)).collect()),
        ),
        (
            "terms",
            Json::Array(terms.iter().map(|&t| size(t)).collect()),
        ),
        ("homogeneous", Json::Bool(is_homogeneous(&system))),
        ("field_equations", Json::Bool(field_equations)),
        ("generators_solved", size(solved.len())),
        ("workers", size(args.workers)),
        ("dreg", dreg.map_or(Json::Null, Json::int)),
        ("top_forms", top),
    ];
    if args.engine != "sigf4" {
        fields.push(("f4", conventional_record(&solved, modulus, args)));
    }
    if args.engine != "f4" {
        fields.push(("sigf4", signature_record(&solved, modulus, args)));
    }
    Json::object(fields)
}

fn main() {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|e| panic!("{e}"));
    let n = variables_of(&args.row, args.catalog.as_deref()).unwrap_or_else(|e| panic!("{e}"));
    macro_rules! dispatch {
        ($($field:literal => ($f:ty, $p:expr, [$($n:literal),*])),*) => {
            match (args.field.as_str(), n) {
                $($(($field, $n) => run::<$n, $f>(&args, $p),)*)*
                (field, n) => panic!("no instantiation for {field} with {n} variables"),
            }
        };
    }
    let report = dispatch!(
        "gf2" => (Zp2, 2, [8, 10, 12, 14]),
        "gf7" => (Zp7, 7, [5, 6, 7, 8, 9]),
        "gf31" => (Zp31, 31, [5, 6, 7, 8, 9, 10]),
        "m31" => (Zp2147483647, 2147483647, [6, 7, 8, 9, 10, 11, 12]),
        "goldilocks" => (Goldilocks, 18446744069414584321, [6, 7, 8, 9, 10, 11])
    );
    println!("{}", report.to_json().replace('\n', ""));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(row: &str, field: &str, field_equations: &str) -> Args {
        Args {
            field: field.into(),
            row: row.into(),
            seed: 0,
            catalog: None,
            engine: "both".into(),
            field_equations: field_equations.into(),
            workers: 1,
            wall: Duration::from_secs(60),
        }
    }

    fn text(json: &Json, key: &str) -> String {
        json.get(key).and_then(Json::as_str).unwrap().to_string()
    }

    /// Six regular quadratic forms in six variables: the Hilbert function is `(1 + z)^6`, so the
    /// leading forms span everything from degree 7, and both engines reach one basis.
    #[test]
    fn homogeneous_row_reads_dreg_off_the_top_forms() {
        let report = run::<6, Zp31>(&args("mq-homogeneous-6", "gf31", "auto"), 31);
        assert_eq!(report.get("dreg"), Some(&Json::int(7)));
        assert_eq!(report.get("field_equations"), Some(&Json::Bool(false)));
        assert_eq!(
            report
                .get("top_forms")
                .and_then(|t| t.get("semiregular_dreg")),
            Some(&Json::int(7))
        );
        let f4 = report.get("f4").unwrap();
        let sig = report.get("sigf4").unwrap();
        assert_eq!(text(f4, "status"), "complete");
        assert_eq!(text(sig, "status"), "complete");
        assert_eq!(text(f4, "basis_m33"), text(sig, "basis_m33"));
        let counters = f4.get("counters").unwrap();
        assert!(
            counters
                .get("pairs_reduced")
                .and_then(Json::as_int)
                .unwrap()
                > 0
        );
        assert!(
            counters
                .get("max_pair_degree")
                .and_then(Json::as_int)
                .unwrap()
                >= 7
        );
    }

    /// Over GF(7) the field equations are adjoined by default and `x_i^7` joins the top forms, so
    /// the prediction is for degrees `2^5 7^5` and the system solved has ten generators.
    #[test]
    fn small_prime_row_adjoins_the_field_equations() {
        let report = run::<5, Zp7>(&args("mq-homogeneous-5", "gf7", "auto"), 7);
        assert_eq!(report.get("field_equations"), Some(&Json::Bool(true)));
        assert_eq!(report.get("generators_solved"), Some(&Json::size(10)));
        let top = report.get("top_forms").unwrap();
        assert_eq!(top.get("generators"), Some(&Json::size(10)));
        assert_eq!(text(report.get("f4").unwrap(), "status"), "complete");
    }

    #[test]
    fn arguments_are_validated() {
        let list = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(parse_args(&list(&["--field", "gf31", "--row", "katsura-6"])).is_ok());
        assert!(parse_args(&list(&["--field", "gf31"])).is_err());
        assert!(parse_args(&list(&["--row", "x", "--engine", "buchberger"])).is_err());
        assert_eq!(variables_of("mq-dense-10", None), Ok(10));
        assert!(variables_of("poseidon2-rf2-rp1-s0@goldilocks", None).is_err());
    }
}
