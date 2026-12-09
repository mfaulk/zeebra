//! #1423: what the exact structured pass does with a pair row whose lead no reducer has, counted.
//!
//! cargo run --release --example exact_promotion_census -- --target mq10-m31
//!
//! Runs exact conventional F4 once (default options, one worker) and replays every batch matrix
//! from the observer hook four ways, counting coefficient products (one multiplication each):
//!
//! - **shipped**: the default `Structured` + `BatchOrder::Forward` elimination as it runs: reducers
//!   first, each pair row head-reduced in arrival order until its lead is free, then every candidate
//!   cleared of pivot columns in increasing lead order (`candidate::finish`). A pair row whose lead
//!   is free on arrival is a pivot after zero subtractions: it is *promoted*, tail unreduced.
//! - **reduced**: the same, except that such a row's tail is swept against every pivot present
//!   before it becomes one (the census's exact reference, #1322). Later rows then meet a reduced
//!   pivot. Its net against *shipped* is what promotion is worth in the exact route.
//! - **first**: *shipped* with the pair rows reordered so that the first pair row at each lead no
//!   reducer holds comes before the rest: the Monte Carlo screen's promotion (#1322) applied to the
//!   exact pass.
//! - **fl-sweep**: the opt-in `BatchOrder::FaugereLachartre` sweep of every pair row against the
//!   whole reducer block, with the share spent on promotable rows.
//!
//! The shipped replay's row operations and candidate products are checked against the run's own
//! counters, and every arm's candidates must agree entry for entry: they are the reduced echelon
//! form of one row space on the candidate columns. Counts are deterministic and independent of the
//! machine. The run is then repeated with the library's `F4Reduction::promote_first`, which must
//! return the same basis in the *first* arm's row operations. `--reps N` adds N alternating timed
//! runs of each, which are unpinned development walls.
use std::{collections::HashSet, time::Instant};
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647},
    grobner::{
        benchmark_systems::{eco, katsura},
        external::corpus,
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, symbolic::RowKind},
        f4_observed, f4_reported,
        pairs::CriticalPair,
        BatchObserver, F4Options, F4Parallel, F4Reduction, ParallelForward, ParallelSymbolic,
    },
    util::{sha256_hex, Json},
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");
const NONE: usize = usize::MAX;

type Row<F> = Vec<(usize, F)>;

/// Where a pivot came from, for attributing the products spent against it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Reducer,
    /// A pair row that was a pivot on arrival.
    Promoted,
    /// A pair row that became a pivot after at least one subtraction.
    Made,
}

/// Products by phase and by the kind of pivot they were spent against.
#[derive(Clone, Copy, Default)]
struct Products {
    /// `[reducer, promoted, made]`.
    forward: [u64; 3],
    finish: [u64; 3],
    /// The *reduced* arm only: sweeping promotable rows' tails before they become pivots.
    promotion_sweep: u64,
    /// Row subtractions in the forward and finishing passes.
    operations: u64,
}

impl Products {
    fn total(&self) -> u64 {
        self.forward.iter().sum::<u64>() + self.finish.iter().sum::<u64>() + self.promotion_sweep
    }

    fn add(&mut self, other: &Self) {
        for k in 0..3 {
            self.forward[k] += other.forward[k];
            self.finish[k] += other.finish[k];
        }
        self.promotion_sweep += other.promotion_sweep;
        self.operations += other.operations;
    }

    fn json(&self) -> Json {
        let three = |a: &[u64; 3]| {
            Json::object([
                ("reducer", Json::int(a[0])),
                ("promoted", Json::int(a[1])),
                ("made", Json::int(a[2])),
            ])
        };
        Json::object([
            ("forward", three(&self.forward)),
            ("finish", three(&self.finish)),
            ("promotion_sweep", Json::int(self.promotion_sweep)),
            ("operations", Json::int(self.operations)),
            ("total", Json::int(self.total())),
        ])
    }
}

fn index(kind: Kind) -> usize {
    match kind {
        Kind::Reducer => 0,
        Kind::Promoted => 1,
        Kind::Made => 2,
    }
}

/// Subtract `factor` times `row` from `cells`.
fn subtract<F: FiniteField>(cells: &mut [F], row: &Row<F>, factor: F) {
    for &(c, v) in row {
        cells[c] -= factor * v;
    }
}

/// The nonzero entries of `cells` from `from` on, scaled monic, with `cells` cleared.
fn take<F: FiniteField>(cells: &mut [F], from: usize) -> Row<F> {
    let mut row: Row<F> = Vec::new();
    for (column, cell) in cells.iter_mut().enumerate().skip(from) {
        if !cell.is_zero() {
            row.push((column, *cell));
            *cell = F::ZERO;
        }
    }
    if let Some(&(_, lead)) = row.first() {
        if lead != F::ONE {
            let inverse = lead.inverse();
            row.iter_mut().for_each(|(_, v)| *v *= inverse);
        }
    }
    row
}

/// One arm of the replay on one batch: the products and the finished candidates.
fn replay<F: FiniteField>(
    reducers: &[Row<F>],
    pairs: &[Row<F>],
    original_leads: &HashSet<usize>,
    columns: usize,
    reduce_promoted: bool,
) -> (Products, Vec<Row<F>>, usize, usize) {
    let mut products = Products::default();
    let mut rows: Vec<Row<F>> = reducers.to_vec();
    let mut kinds: Vec<Kind> = vec![Kind::Reducer; reducers.len()];
    let mut pivot = vec![NONE; columns];
    for (i, row) in reducers.iter().enumerate() {
        pivot[row[0].0] = i;
    }
    let mut cells = vec![F::ZERO; columns];
    let (mut promoted, mut made) = (0, 0);

    // Forward: head-reduce each pair row until its lead is free (accumulator `eliminate_from`).
    for row in pairs {
        for &(c, v) in row {
            cells[c] = v;
        }
        let mut lead = row[0].0;
        let mut subtractions = 0;
        loop {
            while lead < columns && cells[lead].is_zero() {
                lead += 1;
            }
            if lead == columns {
                break;
            }
            match pivot[lead] {
                NONE => break,
                source => {
                    let factor = cells[lead];
                    products.forward[index(kinds[source])] += rows[source].len() as u64;
                    subtract(&mut cells, &rows[source], factor);
                    subtractions += 1;
                    products.operations += 1;
                }
            }
        }
        if lead == columns {
            continue;
        }
        let kind = if subtractions == 0 {
            promoted += 1;
            if reduce_promoted {
                // Sweep the tail against every pivot present, as the census's exact reference does.
                for column in lead + 1..columns {
                    let factor = cells[column];
                    if factor.is_zero() || pivot[column] == NONE {
                        continue;
                    }
                    let source = pivot[column];
                    products.promotion_sweep += rows[source].len() as u64;
                    subtract(&mut cells, &rows[source], factor);
                }
            }
            Kind::Promoted
        } else {
            made += 1;
            Kind::Made
        };
        let finished = take(&mut cells, lead);
        pivot[lead] = rows.len();
        rows.push(finished);
        kinds.push(kind);
    }

    // Finish: clear pivot columns from each candidate, in increasing lead, reading pivots as the
    // forward pass left them (`candidate::finish`).
    let mut candidates: Vec<(usize, Row<F>)> = Vec::new();
    for lead in 0..columns {
        let target = pivot[lead];
        if target == NONE || original_leads.contains(&lead) {
            continue;
        }
        for &(c, v) in &rows[target] {
            cells[c] = v;
        }
        for column in lead + 1..columns {
            let factor = cells[column];
            if factor.is_zero() || pivot[column] == NONE {
                continue;
            }
            let source = pivot[column];
            products.finish[index(kinds[source])] += rows[source].len() as u64;
            products.operations += 1;
            subtract(&mut cells, &rows[source], factor);
        }
        candidates.push((target, take(&mut cells, lead)));
    }
    // Write back only after every target has read, as `finish` reads unfinished pivots only.
    let finished = candidates.into_iter().map(|(_, row)| row).collect();
    (products, finished, promoted, made)
}

/// The opt-in Faugère–Lachartre sweep: every pair row against the whole reducer block.
/// Returns (all pair rows, promotable pair rows) products.
fn fl_sweep<F: FiniteField>(reducers: &[Row<F>], pairs: &[Row<F>], columns: usize) -> (u64, u64) {
    let mut pivot = vec![NONE; columns];
    for (i, row) in reducers.iter().enumerate() {
        pivot[row[0].0] = i;
    }
    let mut seen = vec![false; columns];
    let mut cells = vec![F::ZERO; columns];
    let (mut all, mut promotable) = (0, 0);
    for row in pairs {
        let lead = row[0].0;
        let first = pivot[lead] == NONE && !seen[lead];
        seen[lead] = true;
        for &(c, v) in row {
            cells[c] = v;
        }
        let mut spent = 0;
        for column in lead..columns {
            let factor = cells[column];
            if factor.is_zero() || pivot[column] == NONE {
                continue;
            }
            let source = &reducers[pivot[column]];
            spent += source.len() as u64;
            subtract(&mut cells, source, factor);
        }
        cells[lead..].iter_mut().for_each(|c| *c = F::ZERO);
        all += spent;
        if first {
            promotable += spent;
        }
    }
    (all, promotable)
}

#[derive(Default)]
struct Census {
    batches: u64,
    pair_rows: u64,
    reducer_rows: u64,
    promoted: u64,
    made: u64,
    max_promoted: u64,
    shipped: Products,
    reduced: Products,
    /// Pair rows at a lead no reducer holds, first at that lead: what the screen promotes.
    promotable: u64,
    promoted_first: u64,
    made_first: u64,
    first: Products,
    fl_all: u64,
    fl_promotable: u64,
    /// Per batch: (pair rows, promoted, shipped total, reduced total, promotion-first total).
    per_batch: Vec<(u64, u64, u64, u64, u64)>,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let columns = matrix.num_columns();
        let mut reducers: Vec<Row<F>> = Vec::new();
        let mut pairs: Vec<Row<F>> = Vec::new();
        let mut original_leads = HashSet::new();
        for (i, origin) in matrix.row_origins().iter().enumerate() {
            let row = matrix.matrix().row(i);
            let Some(lead) = row.leading_column() else {
                continue;
            };
            original_leads.insert(lead);
            match origin.kind {
                RowKind::Reducer => reducers.push(row.entries().to_vec()),
                RowKind::PairComponent { .. } => pairs.push(row.entries().to_vec()),
            }
        }
        // `partition_reducers_first`: reducers ascending by lead, pair rows in arrival order.
        reducers.sort_by_key(|row| row[0].0);
        let (shipped, a, promoted, made) =
            replay(&reducers, &pairs, &original_leads, columns, false);
        let (reduced, b, promoted_b, _) = replay(&reducers, &pairs, &original_leads, columns, true);
        assert_eq!(promoted, promoted_b);
        assert!(a == b, "the two arms' candidates differ");
        // Promotion first: the first pair row at each lead no reducer holds moves ahead of the
        // rest, as the Monte Carlo screen's promotion takes it (#1322).
        let mut taken = vec![false; columns];
        for row in &reducers {
            taken[row[0].0] = true;
        }
        let (mut front, mut back): (Vec<Row<F>>, Vec<Row<F>>) = (Vec::new(), Vec::new());
        for row in &pairs {
            if taken[row[0].0] {
                back.push(row.clone());
            } else {
                taken[row[0].0] = true;
                front.push(row.clone());
            }
        }
        let promotable = front.len();
        front.extend(back);
        let (first, c, promoted_first, made_first) =
            replay(&reducers, &front, &original_leads, columns, false);
        assert!(a == c, "promotion-first candidates differ");
        assert!(promoted_first >= promotable);
        let (fl_all, fl_promotable) = fl_sweep(&reducers, &pairs, columns);
        self.batches += 1;
        self.pair_rows += pairs.len() as u64;
        self.reducer_rows += reducers.len() as u64;
        self.promoted += promoted as u64;
        self.made += made as u64;
        self.max_promoted = self.max_promoted.max(promoted as u64);
        self.shipped.add(&shipped);
        self.reduced.add(&reduced);
        self.promotable += promotable as u64;
        self.promoted_first += promoted_first as u64;
        self.made_first += made_first as u64;
        self.first.add(&first);
        self.fl_all += fl_all;
        self.fl_promotable += fl_promotable;
        self.per_batch.push((
            pairs.len() as u64,
            promoted as u64,
            shipped.total(),
            reduced.total(),
            first.total(),
        ));
    }
}

fn wide(field: &str, name: &str) -> (Vec<String>, Vec<String>) {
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

fn parse<const N: usize, F: FiniteField>(
    variables: &[String],
    generators: &[String],
) -> Vec<MultivariatePolynomial<N, F>> {
    let names: [&str; N] = std::array::from_fn(|i| variables[i].as_str());
    generators
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect()
}

fn run<const N: usize, F: FiniteField>(target: &str, system: &[MultivariatePolynomial<N, F>]) {
    let options = (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    });
    let mut census = Census::default();
    let (basis, statistics) = f4_observed(system, ORDER, &options, &mut census).expect("exact F4");
    // The library's own `promote_first` must be the *first* arm: same basis, same row operations.
    let promoted_options = (options.clone()).configured(|options| {
        options.reduction = F4Reduction {
            promote_first: true,
            ..options.reduction
        };
    });
    let (promoted_basis, promoted_statistics) = f4_reported(system, ORDER, &promoted_options);
    assert!(
        promoted_basis.expect("exact F4") == basis,
        "promote_first changed the basis"
    );
    assert_eq!(
        census.first.operations, promoted_statistics.row_operations as u64,
        "the library's promote_first is not the counted arm"
    );
    // Development walls only: alternating, unpinned, beside whatever else the machine runs.
    let reps: usize = std::env::args()
        .skip_while(|a| a != "--reps")
        .nth(1)
        .map_or(0, |r| r.parse().unwrap());
    let mut walls = [Vec::new(), Vec::new()];
    for _ in 0..reps {
        for (arm, chosen) in [&options, &promoted_options].into_iter().enumerate() {
            let started = Instant::now();
            let (result, _) = f4_reported(system, ORDER, chosen);
            walls[arm].push(format!("{:.3}", started.elapsed().as_secs_f64()));
            assert!(result.expect("exact F4") == basis);
        }
    }
    assert_eq!(
        census.shipped.finish.iter().sum::<u64>(),
        statistics.candidate_reduction.coefficient_products as u64,
        "the shipped replay's candidate products differ from the run's"
    );
    assert_eq!(
        census.shipped.operations, statistics.row_operations as u64,
        "the shipped replay's row operations differ from the run's"
    );
    let (shipped, reduced) = (census.shipped.total(), census.reduced.total());
    let first_total = census.first.total();
    let promoted_share = |b: &(u64, u64, u64, u64, u64)| b.1 as f64 / b.0.max(1) as f64;
    let largest = census
        .per_batch
        .iter()
        .max_by_key(|b| b.2)
        .copied()
        .unwrap_or_default();
    let line = Json::object([
        ("target", Json::string(target)),
        ("batches", Json::int(census.batches)),
        ("reducer_rows", Json::int(census.reducer_rows)),
        ("pair_rows", Json::int(census.pair_rows)),
        ("promoted_rows", Json::int(census.promoted)),
        ("made_pivots", Json::int(census.made)),
        (
            "promoted_per_batch_mean",
            Json::string(format!(
                "{:.1}",
                census.promoted as f64 / census.batches.max(1) as f64
            )),
        ),
        ("promoted_per_batch_max", Json::int(census.max_promoted)),
        (
            "largest_batch",
            Json::object([
                ("pair_rows", Json::int(largest.0)),
                ("promoted", Json::int(largest.1)),
                (
                    "promoted_share",
                    Json::string(format!("{:.3}", promoted_share(&largest))),
                ),
                ("shipped_products", Json::int(largest.2)),
                ("reduced_products", Json::int(largest.3)),
                ("first_products", Json::int(largest.4)),
            ]),
        ),
        ("shipped", census.shipped.json()),
        ("reduced", census.reduced.json()),
        (
            "reduced_minus_shipped",
            Json::string(format!("{}", reduced as i64 - shipped as i64)),
        ),
        (
            "reduced_over_shipped",
            Json::string(format!("{:.4}", reduced as f64 / shipped as f64)),
        ),
        ("promotable_rows", Json::int(census.promotable)),
        ("first_promoted_rows", Json::int(census.promoted_first)),
        ("first_made_pivots", Json::int(census.made_first)),
        ("first", census.first.json()),
        (
            "first_over_shipped",
            Json::string(format!("{:.4}", first_total as f64 / shipped as f64)),
        ),
        ("fl_sweep_products", Json::int(census.fl_all)),
        (
            "fl_sweep_promotable_products",
            Json::int(census.fl_promotable),
        ),
        (
            "run_candidate_products",
            Json::size(statistics.candidate_reduction.coefficient_products),
        ),
        ("run_row_operations", Json::size(statistics.row_operations)),
        ("wall_shipped_s", Json::string(walls[0].join(","))),
        ("wall_promote_first_s", Json::string(walls[1].join(","))),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

fn main() {
    let target = std::env::args()
        .skip_while(|a| a != "--target")
        .nth(1)
        .expect("--target mq10-m31 | mq11-goldilocks | katsura12-m31 | eco12-m31");
    match target.as_str() {
        "mq10-m31" => {
            let i = corpus::instance("mq-random-10", 2147483647, ORDER).expect("ladder");
            run::<10, Zp2147483647>(&target, &parse(&i.variables, &i.system));
        }
        "mq11-goldilocks" => {
            let (v, g) = wide("goldilocks", "mq-random-11");
            run::<11, Goldilocks>(&target, &parse(&v, &g));
        }
        "katsura12-m31" => run::<12, Zp2147483647>(&target, &katsura::<12, Zp2147483647>()),
        "eco12-m31" => run::<12, Zp2147483647>(&target, &eco::<12, Zp2147483647>()),
        "katsura9-m31" => run::<9, Zp2147483647>(&target, &katsura::<9, Zp2147483647>()),
        other => panic!("unknown target {other}"),
    }
}
