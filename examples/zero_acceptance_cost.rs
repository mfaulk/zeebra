//! #955 RQ2: what an exact final check costs a randomized zero-skipping F4, against what it skips.
//!
//! cargo run --release --features research-work --example zero_acceptance_cost -- \
//!     --target eco12-wide64 [--seed 1] [--certify-budget-s 120]
//!
//! One worker throughout, so the thread-local work census sees every product. Four arms, one JSON
//! line each:
//!
//! - `exact`: shipping conventional F4. Its census splits products into rows that end zero and the
//!   rest; the zero-row products are what a perfect randomized screen could skip.
//! - `monte-carlo`: #1184's `f4_monte_carlo`, which is the randomized route actually skipping them.
//!   Its total is the census of the elimination it leaves plus its own screening products.
//! - `batched-check`: F4 run again with the returned basis `G` as its input. F4 with the product,
//!   chain and Gebauer–Möller criteria computes a Gröbner basis of `<G>`, and the chain criterion
//!   is sound here because its history is this run's own. So `G` is a Gröbner basis exactly when
//!   that run returns `G` itself, and every pair row it reduces is a zero reduction the check pays.
//!   Input membership (`F ⊆ <G>`) is priced beside it as normal forms of the generators.
//! - `naive-check`: `certify_f4_output`, the shipping certificate (product and Gebauer–Möller
//!   only, serial normal forms), under its own wall budget, for the S-polynomial count.
//!
//! Products are deterministic and machine-independent; walls are unpinned development figures.
use std::time::{Duration, Instant};
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647, Zp32003},
    grobner::{
        certify_f4_output_within, external::corpus, f4_monte_carlo, f4_reported, F4Options,
        F4Parallel, F4Statistics, F4Verification, MonteCarloZeros, ParallelForward,
        ParallelSymbolic,
    },
    linalg::work::{measure, measure_discovery, WorkReport},
    util::{sha256_hex, Json},
    FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial,
};

type Wide = PrimeFieldElement64<18446744073709551263>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");

struct Args {
    target: String,
    seed: u64,
    certify_budget: Duration,
}

fn parse_args() -> Args {
    let mut args = Args {
        target: String::new(),
        seed: 1,
        certify_budget: Duration::from_secs(120),
    };
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let mut it = raw.iter();
    while let Some(flag) = it.next() {
        let mut value = || it.next().expect("flag needs a value").clone();
        match flag.as_str() {
            "--target" => args.target = value(),
            "--seed" => args.seed = value().parse().unwrap(),
            "--certify-budget-s" => {
                args.certify_budget = Duration::from_secs_f64(value().parse().unwrap())
            }
            other => panic!("unexpected argument {other}"),
        }
    }
    args
}

fn input(source: &str, field: &str, name: &str) -> (Vec<String>, Vec<String>) {
    if source == "ladder" {
        let instance = corpus::instance(name, field.parse().unwrap(), ORDER).expect("ladder");
        return (instance.variables.clone(), instance.system.clone());
    }
    let cases = Json::parse(WIDE_CATALOG).unwrap();
    let case = cases
        .items()
        .iter()
        .find(|c| {
            c.get("field").and_then(Json::as_str) == Some(field)
                && c.get("name").and_then(Json::as_str) == Some(name)
        })
        .expect("frozen wide row");
    let text = |key| case.get(key).and_then(Json::as_str).unwrap().to_string();
    assert_eq!(sha256_hex(text("canonical").as_bytes()), text("digest"));
    let strings = |key| -> Vec<String> {
        case.get(key)
            .unwrap()
            .items()
            .iter()
            .map(|s| s.as_str().unwrap().to_string())
            .collect()
    };
    (strings("variables"), strings("generators"))
}

fn serial() -> F4Options {
    (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    })
}

/// The batched final check: F4 on `basis` itself. Accepts exactly when F4 returns `basis` back,
/// which for a reduced `basis` means no pair row of the check found a new leading monomial.
fn batched_check<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> (bool, F4Statistics) {
    let (result, statistics) = f4_reported(basis, order, &serial());
    let returned = result.expect("the check's F4 run completes");
    (same_set(&returned, basis), statistics)
}

/// Input membership, `F ⊆ <G>`: every generator's normal form modulo `basis` is zero. Also returns
/// the tail terms merged, one coefficient product each.
fn members<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    basis: &[MultivariatePolynomial<N, F>],
) -> (bool, usize) {
    let (mut all, mut products) = (true, 0);
    for f in system {
        let (remainder, counts) = f.normal_form_counted(basis, ORDER);
        all &= remainder.is_zero();
        products += counts.tail_terms_merged;
    }
    (all, products)
}

fn same_set<const N: usize, F: FiniteField>(
    a: &[MultivariatePolynomial<N, F>],
    b: &[MultivariatePolynomial<N, F>],
) -> bool {
    a.len() == b.len() && a.iter().all(|p| b.contains(p))
}

/// Census totals: all products, and the products spent on rows that ended zero.
fn products(report: &WorkReport) -> (usize, usize, usize) {
    let mut total = report.outside_batch.forward.coefficient_products
        + report.outside_batch.backward.coefficient_products;
    let (mut zero_rows, mut zero_products) = (0, 0);
    for b in &report.batches {
        total += b.forward.coefficient_products + b.backward.coefficient_products;
        for r in b
            .discovery
            .iter()
            .filter(|r| r.completed && r.pivot_column.is_none())
        {
            zero_rows += 1;
            zero_products += r.inherited_products + r.discovered_products;
        }
    }
    (total, zero_rows, zero_products)
}

fn statistics_json(s: &F4Statistics) -> Json {
    Json::object([
        ("batches", Json::size(s.batches)),
        ("pairs_considered", Json::size(s.pairs_considered)),
        ("pairs_reduced", Json::size(s.pairs_reduced)),
        ("criteria_product", Json::size(s.criteria.product)),
        ("criteria_chain", Json::size(s.criteria.chain)),
        (
            "criteria_gebauer_moller",
            Json::size(s.criteria.gebauer_moller),
        ),
        ("zero_rows", Json::size(s.zero_rows)),
        ("elements_added", Json::size(s.elements_added)),
        ("max_matrix_rows", Json::size(s.max_matrix_rows)),
        ("max_matrix_columns", Json::size(s.max_matrix_columns)),
        (
            "total_initial_nonzeros",
            Json::size(s.total_initial_nonzeros),
        ),
        ("row_operations", Json::size(s.row_operations)),
    ])
}

fn emit(target: &str, arm: &str, wall: Duration, fields: Vec<(&str, Json)>) {
    let mut all = vec![
        ("target", Json::string(target)),
        ("arm", Json::string(arm)),
        ("wall_s", Json::string(format!("{:.3}", wall.as_secs_f64()))),
    ];
    all.extend(fields);
    println!("{}", Json::object(all).to_json().replace('\n', ""));
}

fn run<const N: usize, F: KnownOrder>(variables: &[String], generators: &[String], args: &Args) {
    let names: [&str; N] = std::array::from_fn(|i| variables[i].as_str());
    let system: Vec<MultivariatePolynomial<N, F>> = generators
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect();
    let target = args.target.as_str();

    let started = Instant::now();
    let ((basis, exact), work) = measure_discovery(|| f4_reported(&system, ORDER, &serial()));
    let wall = started.elapsed();
    let basis = basis.expect("exact route completes");
    let (total, zero_rows, zero_products) = products(&work);
    emit(
        target,
        "exact",
        wall,
        vec![
            ("basis_elements", Json::size(basis.len())),
            ("products", Json::size(total)),
            ("zero_row_census", Json::size(zero_rows)),
            ("zero_row_products", Json::size(zero_products)),
            ("statistics", statistics_json(&exact)),
        ],
    );

    let options = (serial()).configured(|options| {
        options.verification = F4Verification {
            monte_carlo: Some(MonteCarloZeros::new(args.seed)),
            ..serial().verification
        };
    });
    let started = Instant::now();
    let (result, work) = measure(|| f4_monte_carlo(&system, ORDER, &options));
    let wall = started.elapsed();
    let result = result.expect("Monte Carlo completes");
    let (elimination, _, _) = products(&work);
    let m = result.statistics.monte_carlo;
    emit(
        target,
        "monte-carlo",
        wall,
        vec![
            ("seed", Json::string(args.seed.to_string())),
            ("equals_exact", Json::Bool(result.basis == basis)),
            ("elimination_products", Json::size(elimination)),
            ("screening_products", Json::size(m.products)),
            ("products", Json::size(elimination + m.products)),
            ("rows_ruled_zero", Json::size(m.rows_ruled_zero)),
            ("zero_combinations", Json::size(m.zero_combinations)),
            ("blocks", Json::size(m.blocks)),
            ("statistics", statistics_json(&result.statistics)),
        ],
    );

    let started = Instant::now();
    let ((accepted, check), work) = measure_discovery(|| batched_check(&basis, ORDER));
    let check_wall = started.elapsed();
    let (check_total, check_zero_rows, check_zero_products) = products(&work);
    let started = Instant::now();

    let (members, membership_products) = members(&system, &basis);
    let membership_wall = started.elapsed();
    emit(
        target,
        "batched-check",
        check_wall,
        vec![
            ("accepted", Json::Bool(accepted)),
            ("products", Json::size(check_total)),
            ("zero_row_census", Json::size(check_zero_rows)),
            ("zero_row_products", Json::size(check_zero_products)),
            ("statistics", statistics_json(&check)),
            ("generators_in_basis", Json::Bool(members)),
            (
                "membership_wall_s",
                Json::string(format!("{:.3}", membership_wall.as_secs_f64())),
            ),
            ("membership_tail_products", Json::size(membership_products)),
        ],
    );

    let started = Instant::now();
    let naive = certify_f4_output_within(&system, &basis, ORDER, 1, args.certify_budget);
    let wall = started.elapsed();
    let fields = match naive {
        Ok(r) => vec![
            ("complete", Json::Bool(true)),
            ("passed", Json::Bool(r.checks_passed())),
            ("s_polynomials", Json::size(r.s_polynomials_checked)),
            ("s_polynomials_checked", Json::size(r.s_polynomials_checked)),
            (
                "s_polynomials_discarded",
                Json::size(r.s_polynomials_discarded),
            ),
        ],
        Err(stop) => vec![
            ("complete", Json::Bool(false)),
            ("stage", Json::string(format!("{:?}", stop.stage))),
            ("s_polynomials", Json::size(stop.s_polynomials)),
            (
                "s_polynomials_checked",
                Json::size(stop.s_polynomials_checked),
            ),
            (
                "s_polynomials_discarded",
                Json::size(stop.s_polynomials_discarded),
            ),
        ],
    };
    emit(target, "naive-check", wall, fields);
}

fn main() {
    let args = parse_args();
    let (source, field, name) = match args.target.as_str() {
        "mq10-32003" => ("ladder", "32003", "mq-random-10"),
        "mq10-m31" => ("ladder", "2147483647", "mq-random-10"),
        "katsura11-m31" => ("ladder", "2147483647", "katsura-11"),
        "eco12-wide64" => ("wide", "wide64", "eco-12"),
        other => panic!("unknown target {other}"),
    };
    let (variables, generators) = input(source, field, name);
    match args.target.as_str() {
        "mq10-32003" => run::<10, Zp32003>(&variables, &generators, &args),
        "mq10-m31" => run::<10, Zp2147483647>(&variables, &generators, &args),
        "katsura11-m31" => run::<11, Zp2147483647>(&variables, &generators, &args),
        "eco12-wide64" => run::<12, Wide>(&variables, &generators, &args),
        _ => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::grobner::{benchmark_systems::katsura, f4_with_options};

    #[test]
    fn batched_check_accepts_a_groebner_basis_and_rejects_a_missing_pivot() {
        let system = katsura::<5, Zp32003>();
        let (basis, _) = f4_with_options(&system, ORDER, &serial()).unwrap();
        let (accepted, statistics) = batched_check(&basis, ORDER);
        assert!(accepted);
        assert_eq!(statistics.zero_rows, statistics.pairs_reduced);

        assert!(members(&system, &basis).0);

        // A randomized wrong discard loses a pivot. The two checks together must refuse every
        // reduced basis with one element missing: either the rest is no Gröbner basis, or it is
        // one of a smaller ideal and some generator is not in it.
        let mut refused_by_criterion = 0;
        for missing in 0..basis.len() {
            let mut incomplete = basis.clone();
            incomplete.remove(missing);
            let (gb, _) = batched_check(&incomplete, ORDER);
            refused_by_criterion += usize::from(!gb);
            let (member, _) = members(&system, &incomplete);
            assert!(
                !(gb && member),
                "accepted the basis without element {missing}"
            );
        }
        assert!(refused_by_criterion > 0);
    }
}
