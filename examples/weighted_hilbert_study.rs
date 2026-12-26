//! #2427: weighted-homogeneous complete intersections under grevlex and under their weighted
//! order, with the weighted Hilbert series as the expected invariant.
//!
//! cargo run --release --example weighted_hilbert_study > runs.jsonl
//!
//! One JSON line per instance. A row is `N` generic forms of weighted degrees `d_i` under
//! `deg x_j = w_j` (`homogeneous`), or the same with every monomial of lower weighted degree
//! added (`affine`); both have quotient dimension `Π d_i / Π w_j` when the forms are a regular
//! sequence, which each line reports and does not assume. Every figure is a count.

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    fields::Zp2147483647 as F,
    grobner::{
        buchberger, differential::polynomial_to_string, f4_signature, f4_with_options,
        fglm_to_lex_with_options, F4Diagnostics, F4Options, F4Statistics, FglmOptions,
        WeightedHilbertSeries,
    },
    util::Json,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial, WeightedTieBreak, Zero,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const SEEDS: u64 = 3;
/// Buchberger is run as a third engine up to this quotient dimension.
const BUCHBERGER_LIMIT: u64 = 150;

fn weighted_degree<const N: usize>(m: &Monomial<N>, weights: &[u32; N]) -> u64 {
    m.exponents()
        .iter()
        .zip(weights)
        .map(|(e, w)| *e as u64 * *w as u64)
        .sum()
}

/// Every monomial of weighted degree exactly `degree`.
fn monomials_at<const N: usize>(weights: &[u32; N], degree: u32) -> Vec<Monomial<N>> {
    fn walk<const N: usize>(
        at: usize,
        left: u32,
        weights: &[u32; N],
        current: &mut [u32; N],
        out: &mut Vec<Monomial<N>>,
    ) {
        if at == N {
            if left == 0 {
                out.push(Monomial::new(&current[..]));
            }
            return;
        }
        for e in 0..=left / weights[at] {
            current[at] = e;
            walk(at + 1, left - e * weights[at], weights, current, out);
        }
        current[at] = 0;
    }
    let mut out = Vec::new();
    walk(0, degree, weights, &mut [0; N], &mut out);
    out
}

fn system<const N: usize>(
    weights: &[u32; N],
    degrees: &[u32; N],
    affine: bool,
    seed: u64,
) -> Vec<MultivariatePolynomial<N, F>> {
    let tag = weights.iter().chain(degrees).fold(0u64, |h, v| {
        h.wrapping_mul(1_000_003).wrapping_add(*v as u64)
    });
    let mut rng = StdRng::seed_from_u64(0x2427_0000_0000 ^ tag ^ (seed << 48) ^ affine as u64);
    let mut coefficient = || loop {
        let c = F::random(&mut rng);
        if !c.is_zero() {
            break c;
        }
    };
    degrees
        .iter()
        .map(|d| {
            let lowest = if affine { 0 } else { *d };
            let terms: Vec<(F, Monomial<N>)> = (lowest..=*d)
                .flat_map(|k| monomials_at(weights, k))
                .map(|m| (coefficient(), m))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn options() -> F4Options {
    F4Options::conventional().configured(|options| {
        options.diagnostics = F4Diagnostics {
            profile_degrees: true,
            ..F4Diagnostics::default()
        };
    })
}

fn ints<T: Copy + Into<i128>>(values: &[T]) -> Json {
    Json::Array(values.iter().map(|v| Json::int(*v)).collect())
}

/// The minimal generators of the leading-term ideal, sorted.
fn leads<const N: usize>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Vec<Monomial<N>> {
    let all: Vec<Monomial<N>> = basis.iter().map(|p| p.leading_monomial(order)).collect();
    let divides = |a: &Monomial<N>, b: &Monomial<N>| {
        a.exponents()
            .iter()
            .zip(b.exponents())
            .all(|(x, y)| x <= y)
    };
    let mut minimal: Vec<Monomial<N>> = all
        .iter()
        .filter(|m| !all.iter().any(|other| other != *m && divides(other, m)))
        .copied()
        .collect();
    minimal.sort();
    minimal.dedup();
    minimal
}

struct Arm<const N: usize> {
    record: Json,
    lex: Vec<MultivariatePolynomial<N, F>>,
    basis: Vec<MultivariatePolynomial<N, F>>,
}

fn arm<const N: usize>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    weights: &[u32; N],
    names: &[&str],
) -> Arm<N> {
    let (basis, statistics): (_, F4Statistics) =
        f4_with_options(generators, order, &options()).expect("F4");
    let minimal = leads(&basis, order);
    let series = WeightedHilbertSeries::of_monomial_ideal(&minimal, weights).expect("series");
    let dimension = series.quotient_dimension(&minimal).expect("dimension");
    let (lex, fglm) =
        fglm_to_lex_with_options(&basis, order, &FglmOptions::default()).expect("FGLM");

    let top = minimal
        .iter()
        .map(|m| weighted_degree(m, weights))
        .max()
        .unwrap_or(0);
    let mut by_weighted_degree = vec![0u64; top as usize + 1];
    for m in &minimal {
        by_weighted_degree[weighted_degree(m, weights) as usize] += 1;
    }

    let degrees: Vec<Json> = statistics
        .degrees
        .iter()
        .map(|d| {
            Json::object([
                ("degree", Json::int(d.degree)),
                ("pairs_considered", Json::size(d.pairs_considered)),
                ("pairs_rejected", Json::size(d.pairs_rejected_by_criteria)),
                ("pairs_reduced", Json::size(d.pairs_reduced)),
                ("batches", Json::size(d.batches)),
                ("max_rows", Json::size(d.max_matrix_rows)),
                ("max_columns", Json::size(d.max_matrix_columns)),
                ("candidate_rows", Json::size(d.candidate_rows)),
                ("rank", Json::size(d.candidate_rank_contribution)),
                ("zero_rows", Json::size(d.dependent_candidate_rows)),
                ("new_basis_elements", Json::size(d.new_basis_elements)),
            ])
        })
        .collect();

    let record = Json::object([
        ("basis_size", Json::size(basis.len())),
        ("numerator", ints(series.numerator())),
        (
            "quotient_dimension",
            dimension.map_or(Json::Null, Json::int),
        ),
        ("fglm_dimension", Json::size(fglm.quotient_dimension)),
        ("lex_size", Json::size(lex.len())),
        ("batches", Json::size(statistics.batches)),
        ("max_pair_degree", Json::int(statistics.max_pair_degree)),
        ("max_rows", Json::size(statistics.max_matrix_rows)),
        ("max_columns", Json::size(statistics.max_matrix_columns)),
        ("pairs_reduced", Json::size(statistics.pairs_reduced)),
        (
            "zero_rows",
            Json::size(
                statistics
                    .degrees
                    .iter()
                    .map(|d| d.dependent_candidate_rows)
                    .sum(),
            ),
        ),
        ("leads_by_weighted_degree", ints(&by_weighted_degree)),
        ("degrees", Json::Array(degrees)),
        (
            "basis",
            Json::Array(
                basis
                    .iter()
                    .map(|p| Json::string(polynomial_to_string(p, names, order)))
                    .collect(),
            ),
        ),
    ]);
    Arm { record, lex, basis }
}

fn row<const N: usize>(weights: [u32; N], degrees: [u32; N], affine: bool, seed: u64) {
    let names: Vec<String> = (1..=N).map(|i| format!("x{i}")).collect();
    let names: Vec<&str> = names.iter().map(String::as_str).collect();
    let weighted =
        MonomialOrder::weighted(&weights, WeightedTieBreak::ReverseLexicographic).expect("order");
    let generators = system(&weights, &degrees, affine, seed);

    let product = |values: &[u32]| values.iter().map(|v| *v as u64).product::<u64>();
    let expected = product(&degrees) / product(&weights);
    let wide: Vec<u64> = degrees.iter().map(|d| *d as u64).collect();
    let regular = WeightedHilbertSeries::of_regular_sequence(&weights, &wide).expect("series");

    let grevlex_arm = arm(&generators, GREVLEX, &weights, &names);
    let weighted_arm = arm(&generators, weighted, &weights, &names);

    // The reduced lex basis is a property of the ideal, so this is ideal equality across orders.
    let same_ideal = grevlex_arm.lex == weighted_arm.lex;

    // Each engine's answer to the weighted order.
    let buchberger_agrees = (expected <= BUCHBERGER_LIMIT).then(|| {
        leads(&buchberger(&generators, weighted), weighted) == leads(&weighted_arm.basis, weighted)
    });
    let signature = match f4_signature(&generators, weighted, &F4Options::recommended()) {
        Ok(_) => "accepted".to_string(),
        Err(error) => format!("{error:?}"),
    };
    let adaptive = f4_with_options(&generators, weighted, &F4Options::recommended())
        .map(|(basis, statistics)| {
            (
                leads(&basis, weighted) == leads(&weighted_arm.basis, weighted),
                format!("{:?}", statistics.graded_route),
            )
        })
        .expect("adaptive F4");

    let name = format!(
        "wci-n{N}-w{}-d{}-{}-s{seed}",
        weights.map(|w| w.to_string()).join("."),
        degrees.map(|d| d.to_string()).join("."),
        if affine { "affine" } else { "homogeneous" },
    );
    let record = Json::object([
        ("name", Json::string(name)),
        ("variables", Json::size(N)),
        ("prime", Json::int(2_147_483_647i128)),
        ("weights", ints(&weights)),
        ("generator_degrees", ints(&degrees)),
        ("affine", Json::Bool(affine)),
        ("seed", Json::int(seed)),
        ("expected_dimension", Json::int(expected)),
        ("regular_numerator", ints(regular.numerator())),
        (
            "generators",
            Json::Array(
                generators
                    .iter()
                    .map(|p| Json::string(polynomial_to_string(p, &names, GREVLEX)))
                    .collect(),
            ),
        ),
        ("same_ideal_across_orders", Json::Bool(same_ideal)),
        (
            "buchberger_agrees",
            buchberger_agrees.map_or(Json::Null, Json::Bool),
        ),
        ("signature_engine", Json::string(signature)),
        ("adaptive_agrees", Json::Bool(adaptive.0)),
        ("adaptive_route", Json::string(adaptive.1)),
        ("grevlex", grevlex_arm.record),
        ("weighted", weighted_arm.record),
    ]);
    println!("{}", record.to_json());
}

fn main() {
    macro_rules! rows {
        ($(($weights:expr, $degrees:expr)),* $(,)?) => {
            $(for affine in [false, true] {
                for seed in 0..SEEDS {
                    row($weights, $degrees, affine, seed);
                }
            })*
        };
    }
    rows!(
        ([1, 1, 2], [2, 4, 4]),
        ([1, 2, 3], [6, 6, 6]),
        ([2, 3, 5], [30, 30, 30]),
        ([1, 1, 1, 2], [2, 2, 4, 4]),
        ([1, 1, 2, 2], [4, 4, 4, 4]),
        ([1, 2, 3, 4], [12, 12, 12, 12]),
        ([1, 1, 2, 2, 2], [4, 4, 4, 4, 4]),
        ([1, 1, 1, 2, 3], [6, 6, 6, 6, 6]),
        ([1, 1, 1, 1, 1, 2], [2, 2, 2, 2, 2, 4]),
        ([1, 1, 1, 1, 2, 2], [4, 4, 4, 4, 4, 4]),
    );
}
