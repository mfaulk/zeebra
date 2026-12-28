//! #2425: what each exact engine builds, degree by degree, on one cell of #2479's homogeneous
//! `m = n` quadratic corpus, for reading against the column and row bounds of ePrint 2026/3150
//! (`research/2425-f4-matrix-growth/bounds.py`).
//!
//! ```text
//! cargo run --release --features research-sigf4 --example homogeneous_mq_counts -- \
//!     --field gf31|m31|goldilocks --n 6..=12 --seed S --engine f4|sigf4|input [--workers W] [--wall-s S]
//!     [--reducer FirstApplicable|LargestLeadingMonomial|FewestTerms|MostTerms]
//! ```
//!
//! One JSON line. Every counter is read from outside the engines, through counters they already
//! publish; nothing here is added to `f4/` or `sigf4/`.
//!
//! **`--engine f4`**, conventional F4 (`F4Options::conventional`, `profile_degrees` on). `batches`
//! holds one entry per matrix, from the `BatchObserver` of `examples/support/batch_observer.rs`
//! that sees the matrix as built and before elimination: the pairs' lcm `degree`, the `pairs` that
//! reached it, its `rows`, `columns` and `nonzeros`, and the columns at and above the lcm degree
//! (on a homogeneous input every column of a round has the round's degree). `degrees` is the engine's `DegreeProfile`, one entry per selection degree: pairs
//! taken off the queue, those the product and chain criteria discarded at selection, pairs
//! reduced, reducer rows, pair rows, the rank the pair rows added (new pivots), the pair rows that
//! added none (zero reductions), the largest matrix and new basis elements. `criteria` are the
//! run's totals by criterion (Gebauer–Möller discards at insertion have no selection degree) and
//! `pairs_inserted` the pairs the updates put in the queue.
//!
//! **`--engine sigf4`**, the signature engine (`SigF4Options::default`, `measure_stages` on).
//! `batches` is the engine's `batch_series`, one entry per queue round: the signature `degree`,
//! pending `entries` taken, targets `selected`, matrix `rows`, `columns`, `reducer_rows` and
//! `nonzeros` (`matrix_entries`), the discards by criterion and `zero_rows`. `totals` are the
//! run's sums. A signature round is not an F4 round: its rows are signature targets and their
//! reducers, not pair halves.
//!
//! Both arms report the reduced basis's `m33-basis-v1` digest, its leading monomials as exponent
//! vectors (`leads`), the Hilbert function `hilbert` of the leading ideal for degrees `0..=n + 2`,
//! `regular_sequence` and `quotient_dimension`. `call_ns` is a development figure on whatever
//! machine ran it. `--engine input` solves nothing and prints the row's digest and text.

#[path = "support/basis_digest.rs"]
mod basis_digest;
// The observer `solving_degree_bounds` (#2431) reads each matrix through, columns split against
// the batch's lcm degree.
#[path = "support/batch_observer.rs"]
mod batch_observer;
use batch_observer::{batches_json, Matrices};

use std::time::{Duration, Instant};
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647, Zp31},
    grobner::{
        benchmark_systems::homogeneous_mq::{self, is_regular},
        f4_observed_reported,
        hilbert::HilbertSeries,
        sigf4::{sig_f4_reported, SigF4Options},
        F4Diagnostics, F4Limits, F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
        ReducerSelection,
    },
    util::Json,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

struct Args {
    field: String,
    n: usize,
    seed: u64,
    engine: String,
    workers: usize,
    wall: Duration,
    reducer: Option<ReducerSelection>,
}

fn parse_args(raw: &[String]) -> Result<Args, String> {
    let mut args = Args {
        field: String::new(),
        n: 0,
        seed: 0,
        engine: String::new(),
        workers: 1,
        wall: Duration::from_secs(600),
        reducer: None,
    };
    let mut it = raw.iter();
    while let Some(flag) = it.next() {
        let value = it.next().ok_or(format!("{flag} takes a value"))?;
        let number = || value.parse::<u64>().map_err(|_| format!("{flag} {value}"));
        match flag.as_str() {
            "--field" => args.field = value.clone(),
            "--engine" => args.engine = value.clone(),
            "--n" => args.n = number()? as usize,
            "--seed" => args.seed = number()?,
            "--workers" => args.workers = number()?.max(1) as usize,
            "--wall-s" => args.wall = Duration::from_secs(number()?),
            "--reducer" => {
                args.reducer = Some(
                    ReducerSelection::ALL
                        .into_iter()
                        .find(|r| format!("{r:?}") == *value)
                        .ok_or(format!("--reducer {value}"))?,
                )
            }
            _ => return Err(format!("unknown flag {flag}")),
        }
    }
    if !["f4", "sigf4", "input"].contains(&args.engine.as_str()) {
        return Err("--engine f4|sigf4|input".into());
    }
    Ok(args)
}

fn size(n: usize) -> Json {
    Json::size(n)
}

fn conventional<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    args: &Args,
) -> (Result<Vec<MultivariatePolynomial<N, F>>, String>, Json) {
    let options = (F4Options::conventional()).configured(|options| {
        options.limits = F4Limits {
            max_wall_time: Some(args.wall),
            ..F4Limits::default()
        };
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
        if let Some(reducer) = args.reducer {
            options.reduction.reducer_selection = reducer;
        }
        options.diagnostics = F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        };
    });
    let mut observer = Matrices::default();
    let (result, s) = f4_observed_reported(system, ORDER, &options, &mut observer);
    let batches = batches_json(&observer);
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
                ("peak_live_nonzeros", size(d.peak_live_nonzeros)),
                ("new_basis_elements", size(d.new_basis_elements)),
                ("max_column_degree", Json::int(d.max_column_degree)),
            ])
        })
        .collect();
    let statistics = Json::object([
        ("batches", batches),
        ("degrees", Json::Array(degrees)),
        (
            "totals",
            Json::object([
                ("batches", size(s.common.batches)),
                ("pairs_inserted", size(s.pair_update.pairs_inserted)),
                ("pairs_considered", size(s.pairs_considered)),
                ("pairs_reduced", size(s.pairs_reduced)),
                ("rejected_product", size(s.criteria.product)),
                ("rejected_chain", size(s.criteria.chain)),
                ("rejected_gebauer_moller", size(s.criteria.gebauer_moller)),
                ("zero_rows", size(s.zero_rows)),
                ("reducer_rows", size(s.reducer_rows)),
                ("elements_added", size(s.common.elements_added)),
                ("max_matrix_rows", size(s.common.max_matrix_rows)),
                ("max_matrix_columns", size(s.common.max_matrix_columns)),
                ("max_pair_degree", Json::int(s.max_pair_degree)),
                ("initial_nonzeros", size(s.total_initial_nonzeros)),
            ]),
        ),
    ]);
    (result.map_err(|e| e.to_string()), statistics)
}

fn signature<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    args: &Args,
) -> (Result<Vec<MultivariatePolynomial<N, F>>, String>, Json) {
    let options = (SigF4Options::default()).configured(|options| {
        options.max_wall_time = Some(args.wall);
        options.workers = args.workers;
        options.measure_stages = true;
    });
    let (result, s) = sig_f4_reported(system, ORDER, &options);
    let batches = s
        .batch_series
        .iter()
        .map(|b| {
            Json::object([
                ("degree", Json::int(b.degree)),
                ("entries", size(b.entries)),
                ("selected", size(b.selected)),
                ("rows", size(b.rows)),
                ("columns", size(b.columns)),
                ("reducer_rows", size(b.reducer_rows)),
                ("nonzeros", Json::int(b.matrix_entries)),
                ("rejected_product", size(b.rejected_product)),
                ("rejected_koszul", size(b.rejected_koszul)),
                ("rejected_zero_row", size(b.rejected_zero_row)),
                ("rejected_rewrite", size(b.rejected_rewrite)),
                ("rejected_duplicate", size(b.rejected_duplicate)),
                ("zero_rows", size(b.zero_rows)),
                ("pending", size(b.pending)),
                ("completed", Json::Bool(b.completed)),
            ])
        })
        .collect();
    let statistics = Json::object([
        ("batches", Json::Array(batches)),
        (
            "totals",
            Json::object([
                ("batches", size(s.common.batches)),
                ("pairs_created", size(s.pairs_created)),
                ("pairs_singular", size(s.pairs_singular)),
                ("rejected_product", size(s.rejected_product)),
                ("rejected_koszul", size(s.rejected_koszul)),
                ("rejected_zero_row", size(s.rejected_zero_row)),
                ("rejected_rewrite", size(s.rejected_rewrite)),
                ("rejected_duplicate", size(s.rejected_duplicate)),
                ("targets", size(s.targets)),
                ("reducer_rows", size(s.reducer_rows)),
                ("reductions_to_zero", size(s.reductions_to_zero)),
                ("zero_rows", size(s.zero_rows)),
                ("matrix_entries", Json::int(s.matrix_entries)),
                ("elements_added", size(s.common.elements_added)),
                ("max_matrix_rows", size(s.common.max_matrix_rows)),
                ("max_matrix_columns", size(s.common.max_matrix_columns)),
                ("signature_basis_elements", size(s.signature_basis_elements)),
                ("reduced_basis_elements", size(s.reduced_basis_elements)),
                ("syzygy_signatures", size(s.syzygy_signatures)),
                ("interreduction_columns", size(s.interreduction_columns)),
                ("interreduction_rows", size(s.interreduction_rows)),
            ]),
        ),
    ]);
    (result.map_err(|e| e.to_string()), statistics)
}

fn run<const N: usize, F: FiniteField>(args: &Args, modulus: u64) -> Json {
    let instance = homogeneous_mq::instance::<N, F>(args.seed, modulus, ORDER);
    if args.engine == "input" {
        let strings = |v: &[String]| Json::Array(v.iter().map(Json::string).collect());
        return Json::object([
            ("field", Json::string(&args.field)),
            ("modulus", Json::string(modulus.to_string())),
            ("name", Json::string(&instance.name)),
            ("digest", Json::string(instance.digest())),
            ("variables", strings(&instance.variables)),
            ("generators", strings(&instance.system)),
        ]);
    }
    let system = homogeneous_mq::homogeneous_mq::<N, F>(args.seed);
    let started = Instant::now();
    let (result, statistics) = match args.engine.as_str() {
        "f4" => conventional(&system, args),
        _ => signature(&system, args),
    };
    let call = started.elapsed();
    let mut fields = vec![
        ("schema", Json::string("homogeneous-mq-counts-v1")),
        ("field", Json::string(&args.field)),
        ("modulus", Json::string(modulus.to_string())),
        ("n", size(N)),
        ("seed", Json::int(args.seed)),
        ("name", Json::string(&instance.name)),
        ("digest", Json::string(instance.digest())),
        ("engine", Json::string(&args.engine)),
        ("workers", size(args.workers)),
        ("call_ns", Json::nanos(call)),
        ("statistics", statistics),
    ];
    match &result {
        Err(error) => fields.push(("status", Json::string(format!("stopped: {error}")))),
        Ok(basis) => {
            let leads: Vec<_> = basis.iter().map(|p| p.leading_monomial(ORDER)).collect();
            let series = HilbertSeries::of_monomial_ideal(&leads).ok();
            let hilbert = series
                .as_ref()
                .and_then(|s| s.values(N as u64 + 2).ok())
                .map_or(Json::Null, |v| {
                    Json::Array(v.into_iter().map(Json::int).collect())
                });
            let dimension = series
                .as_ref()
                .and_then(|s| s.quotient_dimension(&leads).ok().flatten());
            fields.extend([
                ("status", Json::string("complete")),
                (
                    "basis_m33",
                    Json::string(basis_digest::basis_digest(basis, modulus.into())),
                ),
                ("basis_elements", size(basis.len())),
                (
                    "regular_sequence",
                    is_regular(basis, ORDER).map_or(Json::Null, Json::Bool),
                ),
                (
                    "quotient_dimension",
                    dimension.map_or(Json::Null, Json::int),
                ),
                ("hilbert", hilbert),
                (
                    "leads",
                    Json::Array(
                        leads
                            .iter()
                            .map(|m| {
                                Json::Array(m.exponents().iter().map(|&e| Json::int(e)).collect())
                            })
                            .collect(),
                    ),
                ),
            ]);
        }
    }
    Json::object(fields)
}

fn main() {
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let args = parse_args(&raw).unwrap_or_else(|e| panic!("{e}"));
    macro_rules! dispatch {
        ($($field:literal => ($f:ty, $p:expr)),*) => {
            match (args.field.as_str(), args.n) {
                $(
                    ($field, 4) => run::<4, $f>(&args, $p),
                    ($field, 5) => run::<5, $f>(&args, $p),
                    ($field, 6) => run::<6, $f>(&args, $p),
                    ($field, 7) => run::<7, $f>(&args, $p),
                    ($field, 8) => run::<8, $f>(&args, $p),
                    ($field, 9) => run::<9, $f>(&args, $p),
                    ($field, 10) => run::<10, $f>(&args, $p),
                    ($field, 11) => run::<11, $f>(&args, $p),
                    ($field, 12) => run::<12, $f>(&args, $p),
                    ($field, 13) => run::<13, $f>(&args, $p),
                    ($field, 14) => run::<14, $f>(&args, $p),
                )*
                (field, n) => panic!("no instantiation for {field} with {n} variables"),
            }
        };
    }
    let report = dispatch!(
        "gf31" => (Zp31, 31),
        "m31" => (Zp2147483647, 2147483647),
        "goldilocks" => (Goldilocks, 18446744069414584321)
    );
    println!("{}", report.to_json().replace('\n', ""));
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(engine: &str) -> Args {
        Args {
            field: "gf31".into(),
            n: 6,
            seed: 0,
            engine: engine.into(),
            workers: 1,
            wall: Duration::from_secs(60),
            reducer: None,
        }
    }

    fn text(json: &Json, key: &str) -> String {
        json.get(key).and_then(Json::as_str).unwrap().to_string()
    }

    /// Both arms solve the corpus row `sig_f4_study --generate` names, to one basis, and each
    /// reports per-degree matrices.
    #[test]
    fn both_arms_report_one_basis_and_their_matrices() {
        let f4 = run::<6, Zp31>(&args("f4"), 31);
        let sig = run::<6, Zp31>(&args("sigf4"), 31);
        // Pinned in `sig_f4_study`'s `generate_builds_the_homogeneous_mq_rows`.
        let digest = "38ac0911bcb83ca8c71f26b2346434fece5f89d9be08344b02f5ca3084bf6df9";
        for report in [&f4, &sig] {
            assert_eq!(text(report, "digest"), digest);
            assert_eq!(text(report, "status"), "complete");
            assert_eq!(report.get("regular_sequence"), Some(&Json::Bool(true)));
            assert_eq!(report.get("quotient_dimension"), Some(&Json::int(64)));
            let batches = report.get("statistics").and_then(|s| s.get("batches"));
            assert!(batches.is_some_and(|b| !b.items().is_empty()));
        }
        assert_eq!(text(&f4, "basis_m33"), text(&sig, "basis_m33"));
        assert_eq!(f4.get("leads"), sig.get("leads"));
        // (1 + z)^6, then zero.
        let hilbert: Vec<Json> = [1, 6, 15, 20, 15, 6, 1, 0, 0].map(Json::int).into();
        assert_eq!(f4.get("hilbert"), Some(&Json::Array(hilbert)));
    }

    #[test]
    fn arguments_are_validated() {
        let list = |v: &[&str]| v.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert!(parse_args(&list(&["--engine", "f4", "--n", "6"])).is_ok());
        assert!(parse_args(&list(&["--engine", "buchberger"])).is_err());
        assert!(parse_args(&list(&["--n"])).is_err());
        // #2511: a reducer policy is named as its `ReducerSelection` variant.
        let named = parse_args(&list(&["--engine", "f4", "--reducer", "FewestTerms"]));
        assert_eq!(named.unwrap().reducer, Some(ReducerSelection::FewestTerms));
        assert!(parse_args(&list(&["--engine", "f4", "--reducer", "fewest"])).is_err());
    }
}
