use rand::{rngs::StdRng, SeedableRng};
use std::time::{Duration, Instant};
use zeebra::{
    fields::Zp2147483647 as F31,
    grobner::{
        benchmark_systems::{eco, katsura},
        external::corpus,
        f4::certify_f4_output_within,
        sigf4::{sig_f4_columns_reported, SigF4Options},
    },
    util::Json,
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

fn run<const N: usize>(name: &str, system: Vec<MultivariatePolynomial<N, F31>>) {
    let mut options = SigF4Options::default();
    options.measure_stages = true;
    options.tuning.band = false;
    let (basis, s) = sig_f4_columns_reported(&system, ORDER, &options);
    let basis = basis.unwrap();
    assert!(s.interreduction_in_columns);
    assert_eq!(s.band_rows, 0);
    assert_eq!(s.trace_elements.len(), s.signature_basis_elements);
    assert_eq!(s.targets, s.trace_elements.len() + s.rows_adding_no_rank);
    assert_eq!(
        s.trace_elements.iter().map(|v| v.1).sum::<u64>()
            + s.products_on_zero_rows
            + s.products_on_singular_rows,
        s.coefficient_products
    );
    let start = Instant::now();
    let output = (0..basis.len())
        .map(|i| basis.polynomial(i))
        .collect::<Vec<_>>();
    let copy = start.elapsed();
    let check = certify_f4_output_within(&system, &output, ORDER, 1, Duration::from_secs(5));
    let cost = start.elapsed();
    if let Ok(report) = &check {
        assert!(report.checks_passed());
    }
    let random_start = Instant::now();
    let random = zeebra::grobner::randomized_output_check(&system, &output, ORDER, 1993, 2);
    let random_cost = copy + random_start.elapsed();
    assert!(random.accepted);
    let ns = |d: Duration| Json::int(d.as_nanos() as i128);
    let j = Json::size;
    let r = s.remainder;
    println!(
        "{}",
        Json::object([
            ("row", Json::string(name.to_owned())),
            ("call", ns(s.total)),
            ("symbolic", ns(s.symbolic)),
            ("elimination", ns(s.elimination)),
            ("setup", ns(s.elimination_setup)),
            ("settle", ns(s.elimination_settle)),
            ("no_rank", Json::int(s.trace_no_rank_ns)),
            ("discard", Json::int(s.trace_discard.0)),
            ("interreduce", ns(s.interreduction)),
            ("criteria", ns(r.criteria)),
            ("pairs", ns(r.pairs)),
            ("selection", ns(r.selection)),
            ("check", ns(cost)),
            ("random_check", ns(random_cost)),
            ("checked", Json::Bool(check.is_ok())),
            ("batches", j(s.batches)),
            ("columns", j(s.trace_columns)),
            ("targets", j(s.targets)),
            ("promotions", j(s.promoted_reducers)),
            ("reducers", j(s.reducer_rows)),
            ("pivots", Json::int(s.trace_pivots)),
            ("products", Json::int(s.coefficient_products)),
            ("zero_products", Json::int(s.products_on_zero_rows)),
            ("singular_products", Json::int(s.products_on_singular_rows)),
            ("discard_products", Json::int(s.trace_discard.1)),
            ("elements", j(s.signature_basis_elements)),
            ("kept", j(basis.len())),
            ("visited", Json::int(s.pair_work.visited)),
        ])
        .to_json()
        .replace('\n', "")
    );
}

fn main() {
    run("Katsura-12", katsura::<12, F31>());
    run("Eco-13", eco::<13, F31>());
    run("dense MQ-12", full_mq::<12, F31>(0));
    let i = corpus::dense_mq_instance(18, 18, 2147483647, ORDER, true);
    let names: [&str; 18] = std::array::from_fn(|k| i.variables[k].as_str());
    run(
        "planted MQ-18",
        i.system
            .iter()
            .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
            .collect(),
    );
}
