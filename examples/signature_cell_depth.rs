//! #1817's count: the products each cell of the signature engine's field reducer takes before it
//! is read, over a 4-limb prime field, and so how many reductions a delayed-reduction lane keeps.
//!
//! ```text
//! cargo run --release --features research-cell-depth --example signature_cell_depth -- \
//!     <system> <field> [--workers 1]
//!     system: katsura-9 | katsura-10 | katsura-11 | katsura-12 | eco-10 | eco-11 | eco-12
//!             | mq-dense-10 | mq-dense-12            field: bn254 | bls12-381
//! ```
//!
//! Runs the default graded route (`F4Options::recommended()`, on `--workers` threads), refuses a
//! system that route does not send to the signature engine, and prints one JSON line: the tally
//! of `zeebra::grobner::sigf4::cell_depth` for batch elimination, for the final interreduction
//! and for both. The accounting is #1801's (`docs/research/bn254-reduction-count.md` §1): a lane
//! reduces once per cell read (`R`) and once per pivot application (`A`), against once per
//! product (`P`) today, so it keeps one reduction in `P / (R + A)`.
//!
//! Counts only. Nothing here is timed.

use zeebra::{
    fields::{Bls12_381Fr, Bn254Fr},
    grobner::{
        benchmark_systems::{eco, katsura},
        f4_reported,
        sigf4::{
            cell_depth::{self, CellDepths},
            dispatch::SignatureRoute,
        },
        F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    util::Json,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The issue's rule: build only if a lane keeps at most one reduction in this many.
const GO_ONE_IN: u64 = 5;

/// Depth bands of the report, as inclusive ranges of products per cell.
const BANDS: [(usize, usize); 8] = [
    (0, 0),
    (1, 1),
    (2, 4),
    (5, 16),
    (17, 27),
    (28, 64),
    (65, 256),
    (257, usize::MAX),
];

struct Mix(u64);

impl Mix {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn element<F: FiniteField>(&mut self) -> F {
        loop {
            let mut x = F::new(self.next());
            for _ in 0..4 {
                x = x * F::new(self.next()) + F::new(self.next());
            }
            if !x.is_zero() {
                return x;
            }
        }
    }
}

/// `wide_reduction_count`'s dense MQ row (#1801), generator and seed unchanged: `2N` quadratics
/// in `N` variables carrying every monomial of degree at most two, with a planted common root.
fn dense_mq<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let mut mix = Mix(seed);
    let point: Vec<F> = (0..N).map(|_| mix.element()).collect();
    let mut monomials: Vec<([u32; N], F)> = Vec::new();
    for i in 0..N {
        for j in i..N {
            let mut exponents = [0; N];
            exponents[i] += 1;
            exponents[j] += 1;
            monomials.push((exponents, point[i] * point[j]));
        }
    }
    for i in 0..N {
        let mut exponents = [0; N];
        exponents[i] = 1;
        monomials.push((exponents, point[i]));
    }
    (0..2 * N)
        .map(|_| {
            let mut sum = F::zero();
            let mut terms: Vec<(Monomial<N>, F)> = monomials
                .iter()
                .map(|(exponents, value)| {
                    let coefficient: F = mix.element();
                    sum += coefficient * *value;
                    (Monomial::new(exponents), coefficient)
                })
                .collect();
            terms.push((Monomial::one(), F::zero() - sum));
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

fn options(workers: usize) -> F4Options {
    F4Options::recommended().configured(|options| {
        options.parallel = if workers == 1 {
            F4Parallel {
                forward: ParallelForward::Serial,
                symbolic: ParallelSymbolic::Serial,
            }
        } else {
            F4Parallel {
                forward: ParallelForward::Auto {
                    max_workers: workers,
                },
                symbolic: ParallelSymbolic::Auto {
                    max_workers: workers,
                },
            }
        };
    })
}

/// `P / (R + A)` to two places, rounded down, as a string: the crate's `Json` has no float.
fn one_in(count: &CellDepths) -> String {
    match count.kept() {
        0 => "none".to_string(),
        kept => {
            let hundredths = u128::from(count.products) * 100 / u128::from(kept);
            format!("{}.{:02}", hundredths / 100, hundredths % 100)
        }
    }
}

/// Whether a lane keeps at most one reduction in [`GO_ONE_IN`]: `P >= 5 (R + A)`.
fn go(count: &CellDepths) -> bool {
    count.products >= GO_ONE_IN * count.kept()
}

fn sum(a: &CellDepths, b: &CellDepths) -> CellDepths {
    let mut cells = vec![0; a.cells.len().max(b.cells.len())];
    for part in [a, b] {
        for (total, cell) in cells.iter_mut().zip(&part.cells) {
            *total += cell;
        }
    }
    CellDepths {
        rows: a.rows + b.rows,
        loaded: a.loaded + b.loaded,
        applications: a.applications + b.applications,
        products: a.products + b.products,
        cells,
    }
}

fn ints(values: impl IntoIterator<Item = u64>) -> Json {
    Json::Array(values.into_iter().map(Json::int).collect())
}

fn section(count: &CellDepths) -> Json {
    let bands = BANDS.map(|(from, to)| count.between(from, to));
    Json::object([
        ("rows", Json::int(count.rows)),
        ("loaded_entries", Json::int(count.loaded)),
        ("applications", Json::int(count.applications)),
        ("products", Json::int(count.products)),
        ("reads", Json::int(count.reads())),
        ("lane_reductions", Json::int(count.kept())),
        ("keeps_one_reduction_in", Json::string(one_in(count))),
        ("go", Json::Bool(go(count))),
        ("most_products_in_a_cell", Json::size(count.deepest())),
        ("reads_by_band", ints(bands.map(|band| band.0))),
        ("products_by_band", ints(bands.map(|band| band.1))),
    ])
}

fn run<const N: usize, F: FiniteField>(
    name: &str,
    field: &str,
    system: Vec<MultivariatePolynomial<N, F>>,
    workers: usize,
) -> Result<Json, String> {
    cell_depth::take();
    let (basis, stats) = f4_reported(&system, ORDER, &options(workers));
    let [batches, interreduction] = cell_depth::take();
    let basis = basis.map_err(|error| format!("{name}: {error:?}"))?;
    let dispatch = stats
        .graded_route
        .as_ref()
        .ok_or_else(|| format!("{name}: no graded route"))?;
    if dispatch.route != SignatureRoute::Signature {
        return Err(format!("{name}: the default route is {:?}", dispatch.route));
    }
    let both = sum(&batches, &interreduction);
    Ok(Json::object([
        ("system", Json::string(name)),
        ("field", Json::string(field)),
        ("workers_asked", Json::size(workers)),
        ("workers", Json::size(dispatch.workers)),
        ("cascade", Json::string(format!("{:?}", dispatch.cascade))),
        ("basis_elements", Json::size(basis.len())),
        ("batches_run", Json::size(stats.batches)),
        ("band_lower_edges", ints(BANDS.map(|(from, _)| from as u64))),
        ("go_one_in", Json::int(GO_ONE_IN)),
        ("batch_elimination", section(&batches)),
        ("interreduction", section(&interreduction)),
        ("field_reducer", section(&both)),
    ]))
}

fn dispatch<F: FiniteField>(system: &str, field: &str, workers: usize) -> Result<Json, String> {
    match system {
        "katsura-5" => run(system, field, katsura::<6, F>(), workers),
        "katsura-9" => run(system, field, katsura::<10, F>(), workers),
        "katsura-10" => run(system, field, katsura::<11, F>(), workers),
        "katsura-11" => run(system, field, katsura::<12, F>(), workers),
        "katsura-12" => run(system, field, katsura::<13, F>(), workers),
        "eco-10" => run(system, field, eco::<10, F>(), workers),
        "eco-11" => run(system, field, eco::<11, F>(), workers),
        "eco-12" => run(system, field, eco::<12, F>(), workers),
        "mq-dense-6" => run(system, field, dense_mq::<6, F>(6), workers),
        "mq-dense-10" => run(system, field, dense_mq::<10, F>(10), workers),
        "mq-dense-12" => run(system, field, dense_mq::<12, F>(12), workers),
        _ => Err(format!("unknown system {system}")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let workers = match args.get(2..4) {
        Some([flag, n]) if flag == "--workers" => n.parse().ok().filter(|&n| n > 0),
        None | Some([]) => Some(1),
        _ => None,
    };
    let report = match (args.first(), args.get(1).map(String::as_str), workers) {
        (Some(system), Some("bn254"), Some(workers)) => {
            dispatch::<Bn254Fr>(system, "bn254", workers)
        }
        (Some(system), Some("bls12-381"), Some(workers)) => {
            dispatch::<Bls12_381Fr>(system, "bls12-381", workers)
        }
        _ => {
            Err("usage: signature_cell_depth <system> <bn254|bls12-381> [--workers 1]".to_string())
        }
    };
    match report {
        Ok(report) => println!("{}", report.to_json().replace('\n', "")),
        Err(message) => {
            eprintln!("{message}");
            std::process::exit(64);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn count(applications: u64, cells: &[u64]) -> CellDepths {
        CellDepths {
            rows: 1,
            loaded: cells[0],
            applications,
            products: cells
                .iter()
                .enumerate()
                .map(|(depth, cells)| depth as u64 * cells)
                .sum(),
            cells: cells.to_vec(),
        }
    }

    #[test]
    fn test_the_go_rule_is_one_reduction_in_five() {
        // Ten cells of ten products and no loaded cell: 100 products, 10 reads, 10 multipliers.
        let mut cells = [0; 11];
        cells[10] = 10;
        let at_five = count(10, &cells);
        assert_eq!((at_five.products, at_five.kept()), (100, 20));
        assert_eq!(one_in(&at_five), "5.00");
        assert!(go(&at_five));
        // One more multiplier and the lane keeps more than one in five.
        let under = count(11, &cells);
        assert_eq!(one_in(&under), "4.76");
        assert!(!go(&under));
        assert_eq!(one_in(&CellDepths::default()), "none");
    }

    #[test]
    fn test_sections_sum_cell_by_cell() {
        let total = sum(&count(1, &[2, 3]), &count(4, &[1, 0, 0, 5]));
        assert_eq!(total.cells, vec![3, 3, 0, 5]);
        assert_eq!((total.applications, total.products), (5, 18));
        assert_eq!(total.reads(), 11);
    }

    /// The only test that runs the engine, since the tally is process-wide.
    #[test]
    fn test_a_run_reports_every_product_in_a_band() {
        let report = dispatch::<Bn254Fr>("katsura-5", "bn254", 1).expect("the signature route");
        let text = report.to_json().replace('\n', "");
        let report = Json::parse(&text).expect("the report parses");
        for name in ["batch_elimination", "interreduction", "field_reducer"] {
            let section = report.get(name).expect("a section");
            let int = |key: &str| section.get(key).and_then(Json::as_int).expect("an integer");
            let band_sum = |key: &str| -> i128 {
                let bands = section.get(key).expect("bands").items();
                assert_eq!(bands.len(), BANDS.len());
                bands.iter().map(|n| n.as_int().expect("a count")).sum()
            };
            assert_eq!(band_sum("products_by_band"), int("products"), "{name}");
            assert_eq!(band_sum("reads_by_band"), int("reads"), "{name}");
            assert_eq!(
                int("lane_reductions"),
                int("reads") + int("applications"),
                "{name}"
            );
        }
        let products = |name: &str| {
            report
                .get(name)
                .and_then(|s| s.get("products"))
                .and_then(Json::as_int)
        };
        assert!(products("batch_elimination") > Some(0));
        assert_eq!(
            products("field_reducer"),
            Some(products("batch_elimination").unwrap() + products("interreduction").unwrap())
        );
    }
}
