//! #1184: exact F4 against Monte Carlo zero skipping on one frozen target, one worker.
//!
//! cargo run --release --example monte_carlo_zeros -- --target mq11-goldilocks \
//!     [--seeds 1,2,3] [--bound-bits 32 | --tests N] [--block N|sqrt] [--check N] [--reps 1]
//!     [--certify] [--stages]
//! cargo run --release --example monte_carlo_zeros -- --target mq11-goldilocks --census
//!
//! `--census` (#1322) runs the exact route once and replays every batch matrix under each screening
//! variant, printing one JSON line of coefficient-product counts per variant. The counts are
//! deterministic and independent of the machine; no wall is taken.
//!
//! Prints one JSON line per run: wall, basis digest, whether the basis equals the exact one, the
//! exact route's zero rows and row operations, and the Monte Carlo screening counts. Walls are
//! unpinned development figures unless taken under the bench host's protocol.
use rand::{rngs::StdRng, SeedableRng};
use std::time::Instant;
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647, Zp32003},
    grobner::{
        differential::polynomial_to_string,
        external::corpus,
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, symbolic::RowKind},
        f4_monte_carlo, f4_observed, f4_reported,
        pairs::CriticalPair,
        BatchObserver, BlockPolicy, F4Diagnostics, F4Options, F4Parallel, F4Statistics,
        F4Verification, MonteCarloZeros, ParallelForward, ParallelSymbolic, ZeroTestPolicy,
    },
    util::{sha256_hex, Json},
    FiniteField, KnownOrder, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
type Wide = PrimeFieldElement64<18446744073709551263>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");

struct Args {
    target: String,
    seeds: Vec<u64>,
    tests: Option<u32>,
    bound_bits: u32,
    check: u32,
    block: Option<String>,
    reps: usize,
    certify: bool,
    census: bool,
    stages: bool,
}

fn parse_args() -> Args {
    let mut args = Args {
        target: String::new(),
        seeds: vec![1, 2, 3],
        tests: None,
        bound_bits: 32,
        check: 0,
        block: None,
        reps: 1,
        certify: false,
        census: false,
        stages: false,
    };
    let raw: Vec<String> = std::env::args().skip(1).collect();
    let mut it = raw.iter();
    while let Some(flag) = it.next() {
        let mut value = || it.next().expect("flag needs a value").clone();
        match flag.as_str() {
            "--target" => args.target = value(),
            "--seeds" => args.seeds = value().split(',').map(|s| s.parse().unwrap()).collect(),
            "--tests" => args.tests = Some(value().parse().unwrap()),
            "--bound-bits" => args.bound_bits = value().parse().unwrap(),
            "--check" => args.check = value().parse().unwrap(),
            "--block" => args.block = Some(value()),
            "--reps" => args.reps = value().parse().unwrap(),
            "--certify" => args.certify = true,
            "--census" => args.census = true,
            "--stages" => args.stages = true,
            other => panic!("unexpected argument {other}"),
        }
    }
    args
}

/// Variables and generators of a published ladder entry or a frozen #738 wide row.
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

fn counts(s: &F4Statistics) -> Json {
    let m = s.monte_carlo;
    let seconds = |d: std::time::Duration| Json::string(format!("{:.3}", d.as_secs_f64()));
    Json::object([
        ("symbolic_s", seconds(s.stages.symbolic)),
        ("construction_s", seconds(s.stages.construction)),
        ("elimination_s", seconds(s.stages.elimination)),
        ("extraction_s", seconds(s.stages.extraction)),
        ("interreduction_s", seconds(s.stages.interreduction)),
        ("total_s", seconds(s.total)),
        ("batches", Json::size(s.batches)),
        ("zero_rows", Json::size(s.zero_rows)),
        ("row_operations", Json::size(s.row_operations)),
        ("mc_promoted_rows", Json::size(m.promoted_rows)),
        ("mc_screened_rows", Json::size(m.screened_rows)),
        ("mc_unscreened_rows", Json::size(m.unscreened_rows)),
        ("mc_blocks", Json::size(m.blocks)),
        ("mc_discarded_blocks", Json::size(m.discarded_blocks)),
        ("mc_exhausted_blocks", Json::size(m.exhausted_blocks)),
        ("mc_combinations", Json::size(m.combinations)),
        ("mc_zero_combinations", Json::size(m.zero_combinations)),
        ("mc_rows_ruled_zero", Json::size(m.rows_ruled_zero)),
        ("mc_pivots", Json::size(m.pivots)),
        ("mc_products", Json::size(m.products)),
    ])
}

fn run<const N: usize, F: KnownOrder>(variables: &[String], generators: &[String], args: &Args) {
    let names: [&str; N] = std::array::from_fn(|i| variables[i].as_str());
    let system: Vec<MultivariatePolynomial<N, F>> = generators
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect();
    let exact_options = (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
        options.verification = F4Verification {
            certify: args.certify,
            ..F4Verification::default()
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: args.stages,
            ..F4Diagnostics::default()
        };
    });
    if args.census {
        return census(&system, &exact_options, args);
    }
    let digest = |basis: &[MultivariatePolynomial<N, F>]| {
        let mut text: Vec<_> = basis
            .iter()
            .map(|p| polynomial_to_string(p, &names, ORDER))
            .collect();
        text.sort();
        sha256_hex(text.join("\n").as_bytes())
    };
    let emit = |route: &str, seed: Option<u64>, wall: f64, basis: &str, equal: bool, json| {
        let line = Json::object([
            ("target", Json::string(&args.target)),
            ("route", Json::string(route)),
            (
                "seed",
                seed.map_or(Json::Null, |s| Json::string(s.to_string())),
            ),
            ("wall_s", Json::string(format!("{wall:.3}"))),
            ("basis_sha256", Json::string(basis)),
            ("equals_exact", Json::Bool(equal)),
            ("counts", json),
        ]);
        println!("{}", line.to_json().replace('\n', ""));
    };
    let mut exact = None;
    for _ in 0..args.reps {
        let started = Instant::now();
        let (basis, statistics) = f4_reported(&system, ORDER, &exact_options);
        let wall = started.elapsed().as_secs_f64();
        let basis = basis.expect("exact route completes");
        emit(
            "exact",
            None,
            wall,
            &digest(&basis),
            true,
            counts(&statistics),
        );
        exact = Some(basis);
    }
    let exact = exact.expect("--reps is at least one");
    for &seed in &args.seeds {
        let options = (exact_options.clone()).configured(|options| {
            options.verification = F4Verification {
                monte_carlo: Some(MonteCarloZeros {
                    policy: match args.tests {
                        Some(zero_tests) => ZeroTestPolicy::Fixed { zero_tests },
                        None => ZeroTestPolicy::FailureIndexed {
                            bound_bits: args.bound_bits,
                        },
                    },
                    blocks: match args.block.as_deref() {
                        None => BlockPolicy::Doubling,
                        Some("sqrt") => BlockPolicy::Sqrt,
                        Some(rows) => BlockPolicy::Fixed(rows.parse().unwrap()),
                    },
                    output_check: args.check,
                    ..MonteCarloZeros::new(seed)
                }),
                ..exact_options.verification
            };
        });
        for _ in 0..args.reps {
            let started = Instant::now();
            let result = f4_monte_carlo(&system, ORDER, &options).expect("Monte Carlo completes");
            let wall = started.elapsed().as_secs_f64();
            let equal = result.basis == exact;
            emit(
                "monte-carlo",
                Some(seed),
                wall,
                &digest(&result.basis),
                equal,
                counts(&result.statistics),
            );
            eprintln!(
                "seed {seed}: bound {:.3e}, {} failed blocks, check {:?}",
                result.guarantee.wrong_output_bound(),
                result.guarantee.failures,
                result.guarantee.output_check
            );
        }
    }
}

/// How a census variant cuts a batch's pair rows into blocks.
#[derive(Clone, Copy, Debug)]
enum Blocks {
    /// `ceil(sqrt(rows))`, the shipped default.
    Sqrt,
    /// `ceil(sqrt(3 rows))`.
    Sqrt3,
    /// 64 rows, doubling after each block that makes no pivot.
    Doubling,
    /// One block for the whole batch.
    All,
}

/// One screening variant: where combinations are formed, how rows are blocked, and the stop rule.
#[derive(Clone, Copy, Debug)]
struct Variant {
    /// Reduce every pair row against the reducer block first, and combine the reduced rows.
    prereduce: bool,
    /// Make the first pair row at each uncovered lead a pivot, unreduced, before screening.
    promote: bool,
    blocks: Blocks,
    zero_tests: u32,
}

/// Coefficient products of one variant over a run, by where they are spent.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    rows: u64,
    /// Reducing single rows against the reducer block.
    reducer_products: u64,
    /// Building combinations.
    build_products: u64,
    /// Reducing combinations (or, for the exact reference, rows) against anything else.
    reduce_products: u64,
    combinations: u64,
    zero_combinations: u64,
    pivots: u64,
}

impl Tally {
    fn total(&self) -> u64 {
        self.reducer_products + self.build_products + self.reduce_products
    }
}

const NONE: usize = usize::MAX;

/// Reduce `cells` from `lowest` up against the rows `pivot` names, returning the products spent.
fn reduce<F: FiniteField>(
    cells: &mut [F],
    lowest: usize,
    pivot: &[usize],
    rows: &[Vec<(usize, F)>],
) -> u64 {
    let mut products = 0;
    for column in lowest..cells.len() {
        let factor = cells[column];
        if factor.is_zero() || pivot[column] == NONE {
            continue;
        }
        let row = &rows[pivot[column]];
        products += row.len() as u64;
        for &(c, value) in row {
            cells[c] -= factor * value;
        }
    }
    products
}

/// The nonzero entries of `cells`, scaled monic, with `cells` cleared.
fn take<F: FiniteField>(cells: &mut [F]) -> Vec<(usize, F)> {
    let mut row: Vec<(usize, F)> = Vec::new();
    for (column, cell) in cells.iter_mut().enumerate() {
        if !cell.is_zero() {
            row.push((column, *cell));
        }
        *cell = F::ZERO;
    }
    if let Some(&(_, lead)) = row.first() {
        let inverse = lead.inverse();
        for (_, value) in &mut row {
            *value *= inverse;
        }
    }
    row
}

/// The reducer pivots and pair rows of `matrix`, split as the shipped screen splits them.
#[allow(clippy::type_complexity)]
fn split<const N: usize, F: FiniteField>(
    matrix: &MacaulayMatrix<N, F>,
    promote: bool,
) -> (Vec<usize>, Vec<Vec<(usize, F)>>, Vec<Vec<(usize, F)>>) {
    let mut pivot = vec![NONE; matrix.num_columns()];
    let mut reducers: Vec<Vec<(usize, F)>> = Vec::new();
    let mut pairs: Vec<Vec<(usize, F)>> = Vec::new();
    for (index, origin) in matrix.row_origins().iter().enumerate() {
        let row = matrix.matrix().row(index);
        let Some(lead) = row.leading_column() else {
            continue;
        };
        match origin.kind {
            RowKind::PairComponent { .. } => pairs.push(row.entries().to_vec()),
            RowKind::Reducer
                if pivot[lead] == NONE && row.leading_coefficient() == Some(F::ONE) =>
            {
                pivot[lead] = reducers.len();
                reducers.push(row.entries().to_vec());
            }
            RowKind::Reducer => {}
        }
    }
    if promote {
        // The first monic pair row at a lead no reducer holds is a pivot as it stands.
        pairs.retain(|row| {
            let (lead, coefficient) = row[0];
            if pivot[lead] != NONE || coefficient != F::ONE {
                return true;
            }
            pivot[lead] = reducers.len();
            reducers.push(row.clone());
            false
        });
    }
    (pivot, reducers, pairs)
}

/// The exact reference: every pair row reduced against the reducers, then against the pivots the
/// earlier rows made.
fn exact_tally<const N: usize, F: FiniteField>(
    matrix: &MacaulayMatrix<N, F>,
    promote: bool,
    tally: &mut Tally,
) {
    let (reducer_pivot, reducers, pairs) = split(matrix, promote);
    let columns = matrix.num_columns();
    let mut fresh_pivot = vec![NONE; columns];
    let mut fresh: Vec<Vec<(usize, F)>> = Vec::new();
    let mut cells = vec![F::ZERO; columns];
    for row in &pairs {
        tally.rows += 1;
        for &(c, v) in row {
            cells[c] = v;
        }
        tally.reducer_products += reduce(&mut cells, row[0].0, &reducer_pivot, &reducers);
        tally.reduce_products += reduce(&mut cells, row[0].0, &fresh_pivot, &fresh);
        let residual = take(&mut cells);
        if let Some(&(lead, _)) = residual.first() {
            fresh_pivot[lead] = fresh.len();
            fresh.push(residual);
            tally.pivots += 1;
            DIAG[2].fetch_add(
                u64::from(lead == row[0].0),
                std::sync::atomic::Ordering::Relaxed,
            );
        }
        DIAG[1].fetch_add(
            u64::from(reducer_pivot[row[0].0] != NONE),
            std::sync::atomic::Ordering::Relaxed,
        );
    }
    DIAG[0].fetch_add(reducers.len() as u64, std::sync::atomic::Ordering::Relaxed);
    DIAG[3].fetch_add(
        reducers.iter().map(|r| r.len() as u64).sum::<u64>(),
        std::sync::atomic::Ordering::Relaxed,
    );
    DIAG[4].fetch_add(
        pairs.iter().map(|r| r.len() as u64).sum::<u64>(),
        std::sync::atomic::Ordering::Relaxed,
    );
}

static DIAG: [std::sync::atomic::AtomicU64; 5] =
    [const { std::sync::atomic::AtomicU64::new(0) }; 5];

/// One variant on one matrix.
fn variant_tally<const N: usize, F: FiniteField>(
    matrix: &MacaulayMatrix<N, F>,
    variant: Variant,
    rng: &mut StdRng,
    tally: &mut Tally,
) {
    let (reducer_pivot, reducers, mut pairs) = split(matrix, variant.promote);
    let columns = matrix.num_columns();
    let mut cells = vec![F::ZERO; columns];
    tally.rows += pairs.len() as u64;
    if variant.prereduce {
        for row in &mut pairs {
            for &(c, v) in row.iter() {
                cells[c] = v;
            }
            tally.reducer_products += reduce(&mut cells, row[0].0, &reducer_pivot, &reducers);
            *row = take(&mut cells);
        }
        pairs.retain(|row| !row.is_empty());
    }
    let mut fresh_pivot = vec![NONE; columns];
    let mut fresh: Vec<Vec<(usize, F)>> = Vec::new();
    let mut size = match variant.blocks {
        Blocks::Sqrt => (pairs.len() as f64).sqrt().ceil() as usize,
        Blocks::Sqrt3 => (3.0 * pairs.len() as f64).sqrt().ceil() as usize,
        Blocks::Doubling => 64,
        Blocks::All => pairs.len(),
    }
    .max(1);
    let mut start = 0;
    while start < pairs.len() {
        let block = &pairs[start..(start + size).min(pairs.len())];
        start += block.len();
        let (mut zeros, mut found) = (0, 0);
        while zeros < variant.zero_tests && found < block.len() {
            tally.combinations += 1;
            let mut lowest = columns;
            for row in block {
                let lambda = F::random(rng);
                if lambda.is_zero() {
                    continue;
                }
                tally.build_products += row.len() as u64;
                for &(c, v) in row {
                    cells[c] += lambda * v;
                }
                lowest = lowest.min(row[0].0);
            }
            if lowest == columns {
                zeros += 1;
                tally.zero_combinations += 1;
                continue;
            }
            if !variant.prereduce {
                tally.reduce_products += reduce(&mut cells, lowest, &reducer_pivot, &reducers);
            }
            tally.reduce_products += reduce(&mut cells, lowest, &fresh_pivot, &fresh);
            let residual = take(&mut cells);
            match residual.first() {
                Some(&(lead, _)) => {
                    fresh_pivot[lead] = fresh.len();
                    fresh.push(residual);
                    found += 1;
                    tally.pivots += 1;
                }
                None => {
                    zeros += 1;
                    tally.zero_combinations += 1;
                }
            }
        }
        if matches!(variant.blocks, Blocks::Doubling) && found == 0 {
            size *= 2;
        }
    }
}

/// Replays every matrix of the exact run under each variant.
struct Census {
    variants: Vec<(Variant, StdRng, Tally)>,
    exact: Tally,
    exact_promoted: Tally,
    batches: u64,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        self.batches += 1;
        exact_tally(matrix, false, &mut self.exact);
        exact_tally(matrix, true, &mut self.exact_promoted);
        for (variant, rng, tally) in &mut self.variants {
            variant_tally(matrix, *variant, rng, tally);
        }
    }
}

fn census<const N: usize, F: KnownOrder>(
    system: &[MultivariatePolynomial<N, F>],
    options: &F4Options,
    args: &Args,
) {
    let mut variants = Vec::new();
    // The block policies are compared where they matter, on promoted raw rows. The other three
    // arrangements are read at the default policy only: each costs about one exact reduction.
    for (prereduce, promote) in [(false, false), (true, false), (false, true), (true, true)] {
        let policies: &[Blocks] = if promote && !prereduce {
            &[Blocks::Sqrt, Blocks::Sqrt3, Blocks::Doubling, Blocks::All]
        } else {
            &[Blocks::Sqrt]
        };
        for &blocks in policies {
            for zero_tests in [1, 2] {
                let variant = Variant {
                    prereduce,
                    promote,
                    blocks,
                    zero_tests,
                };
                variants.push((
                    variant,
                    StdRng::seed_from_u64(args.seeds[0]),
                    Tally::default(),
                ));
            }
        }
    }
    let mut census = Census {
        variants,
        exact: Tally::default(),
        exact_promoted: Tally::default(),
        batches: 0,
    };
    f4_observed(system, ORDER, options, &mut census).expect("exact F4 completes");
    let line = |name: String, t: &Tally, exact: &Tally| {
        let fields = [
            ("target", Json::string(&args.target)),
            ("variant", Json::string(&name)),
            ("rows", Json::int(t.rows)),
            ("pivots", Json::int(t.pivots)),
            ("combinations", Json::int(t.combinations)),
            ("zero_combinations", Json::int(t.zero_combinations)),
            ("reducer_products", Json::int(t.reducer_products)),
            ("build_products", Json::int(t.build_products)),
            ("reduce_products", Json::int(t.reduce_products)),
            ("total_products", Json::int(t.total())),
            (
                "of_exact",
                Json::string(format!("{:.3}", t.total() as f64 / exact.total() as f64)),
            ),
        ];
        println!("{}", Json::object(fields).to_json().replace('\n', ""));
    };
    let exact = census.exact;
    line("exact".to_string(), &exact, &exact);
    line("exact-promoted".to_string(), &census.exact_promoted, &exact);
    for (variant, _, tally) in &census.variants {
        let expected = if variant.promote {
            census.exact_promoted.pivots
        } else {
            exact.pivots
        };
        assert_eq!(tally.pivots, expected, "{variant:?} lost a pivot");
        let name = format!(
            "{}{}-{:?}-t{}",
            if variant.prereduce { "reduced" } else { "raw" },
            if variant.promote { "-promoted" } else { "" },
            variant.blocks,
            variant.zero_tests
        );
        line(name.to_lowercase(), tally, &exact);
    }
    let d: Vec<u64> = DIAG
        .iter()
        .map(|a| a.load(std::sync::atomic::Ordering::Relaxed))
        .collect();
    eprintln!(
        "{} batches; reducers {} (nnz {}), pair rows {} (nnz {}), pair rows led at a reducer column {}, pivots at the row's own lead {}",
        census.batches, d[0], d[3], exact.rows, d[4], d[1], d[2]
    );
}

fn main() {
    let args = parse_args();
    let (source, field, name) = match args.target.as_str() {
        "mq10-32003" => ("ladder", "32003", "mq-random-10"),
        "mq10-m31" => ("ladder", "2147483647", "mq-random-10"),
        "katsura9-m31" => ("ladder", "2147483647", "katsura-9"),
        "katsura11-m31" => ("ladder", "2147483647", "katsura-11"),
        "cyclic7-m31" => ("ladder", "2147483647", "cyclic-7"),
        "mq11-goldilocks" => ("wide", "goldilocks", "mq-random-11"),
        "eco12-wide64" => ("wide", "wide64", "eco-12"),
        other => panic!("unknown target {other}"),
    };
    let (variables, generators) = input(source, field, name);
    match args.target.as_str() {
        "mq10-32003" => run::<10, Zp32003>(&variables, &generators, &args),
        "mq10-m31" => run::<10, Zp2147483647>(&variables, &generators, &args),
        "katsura9-m31" => run::<9, Zp2147483647>(&variables, &generators, &args),
        "katsura11-m31" => run::<11, Zp2147483647>(&variables, &generators, &args),
        "cyclic7-m31" => run::<7, Zp2147483647>(&variables, &generators, &args),
        "mq11-goldilocks" => run::<11, Goldilocks>(&variables, &generators, &args),
        "eco12-wide64" => run::<12, Wide>(&variables, &generators, &args),
        _ => unreachable!(),
    }
}
