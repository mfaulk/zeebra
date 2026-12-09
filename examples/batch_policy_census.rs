//! #1420: grobx's two batch-size rules (its `MANUAL.md`, *Pairs*), counted on conventional F4.
//!
//! cargo run --release --example batch_policy_census -- --target katsura12-m31
//!
//! The example drives the library's batch reduction (`reduce_batch_observed_in`, default options,
//! one worker) from a pair loop of its own, which reproduces the library's: Gebauer–Möller at
//! insertion, the product and chain criteria at selection, every pair of the least degree per
//! batch, ties by lcm then index. The plain arm must match `f4_observed` batch for batch (pairs,
//! rows, reducer rows, row operations, products) and give the same reduced basis; the example
//! asserts both. The arms then change selection only:
//!
//! - **split**: where the least degree holds more than 2,048 live pairs, the batch takes the 512
//!   whose lcms are least in the run's order and leaves the rest pending, once per degree.
//! - **defer**: a pair one of whose elements *fell* (its leading degree is below the degree of the
//!   batch that made it) is selected one degree past its lcm's, until the first update that begins
//!   with more than 128 live pairs. **defer-always** keeps the step for the whole run.
//! - **both**: split and defer together.
//! - **cap512**: the library's `F4Pairs::max_pairs_per_batch = Some(512)`, for comparison.
//! - **rows:R** (#1458): each batch takes the longest prefix of its degree's pairs, in queue order,
//!   whose symbolic matrix has at most `R` rows, found by bisection with the library's own
//!   `symbolic_preprocessing_seeded`; at least one pair. **fill:E** does the same with the symbolic
//!   matrix's nonzeros (its rows' term counts) at most `E`. **cap:P** is the same loop with a pair
//!   count, the first `P` pairs of the degree.
//!
//! A product is one coefficient multiplication, counted by replaying every batch matrix from the
//! observer hook in the shipped order (reducers first, pair rows head-reduced in arrival order, then
//! `candidate::finish`), as `examples/exact_promotion_census.rs` does; the replay's row operations
//! and candidate products are asserted equal to the run's. Every arm's reduced basis must equal the
//! library's. Counts are deterministic and independent of the machine.
use std::collections::{BTreeMap, BTreeSet, HashSet};
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647},
    grobner::{
        benchmark_systems::{eco, katsura},
        f4::{macaulay::MacaulayMatrix, reduce_batch_observed_in, symbolic::RowKind},
        f4::{symbolic_preprocessing_seeded, MonicBasis, PreprocessedRow, ReducerCache},
        f4_observed, interreduce_for_benchmark,
        pairs::{are_relatively_prime, divides, CriticalPair},
        BatchObserver, F4Options, F4Pairs, F4Parallel, F4Reduction, ParallelForward,
        ParallelSymbolic,
    },
    util::{sha256_hex, Json},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const M34_CATALOG: &str = include_str!("../research/m34-public-corpus/catalog.json");
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");
const NONE: usize = usize::MAX;

/// grobx's `SPLIT_LEAST`, `SPLIT_TAKE` and `DEFER_LIVE`.
const SPLIT_LEAST: usize = 2048;
const SPLIT_TAKE: usize = 512;
const DEFER_LIVE: usize = 128;

type Row<F> = Vec<(usize, F)>;

/// The shipped pass's products on one batch: (forward, finish, row operations).
fn replay<F: FiniteField>(
    reducers: &[Row<F>],
    pairs: &[Row<F>],
    original_leads: &HashSet<usize>,
    columns: usize,
) -> (u64, u64, u64) {
    let (mut forward, mut finish, mut operations) = (0u64, 0u64, 0u64);
    let mut rows: Vec<Row<F>> = reducers.to_vec();
    let mut pivot = vec![NONE; columns];
    for (i, row) in reducers.iter().enumerate() {
        pivot[row[0].0] = i;
    }
    let mut cells = vec![F::ZERO; columns];
    let take = |cells: &mut [F], from: usize| -> Row<F> {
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
    };
    for row in pairs {
        for &(c, v) in row {
            cells[c] = v;
        }
        let mut lead = row[0].0;
        loop {
            while lead < columns && cells[lead].is_zero() {
                lead += 1;
            }
            if lead == columns || pivot[lead] == NONE {
                break;
            }
            let source = &rows[pivot[lead]];
            let factor = cells[lead];
            forward += source.len() as u64;
            operations += 1;
            for &(c, v) in source {
                cells[c] -= factor * v;
            }
        }
        if lead == columns {
            continue;
        }
        let finished = take(&mut cells, lead);
        pivot[lead] = rows.len();
        rows.push(finished);
    }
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
            let source = &rows[pivot[column]];
            finish += source.len() as u64;
            operations += 1;
            for &(c, v) in source {
                cells[c] -= factor * v;
            }
        }
        cells[lead..].iter_mut().for_each(|c| *c = F::ZERO);
    }
    (forward, finish, operations)
}

/// Per-batch matrix counts, from the observer hook.
#[derive(Default)]
struct Census {
    /// Per batch: (pair rows, reducer rows, forward products, finish products, row operations).
    batches: Vec<(u64, u64, u64, u64, u64)>,
    /// Per matrix: (rows, nonzeros) as built, before elimination.
    shapes: Vec<(u64, u64)>,
}

impl Census {
    fn sum(&self, k: usize) -> u64 {
        self.batches
            .iter()
            .map(|b| [b.0, b.1, b.2, b.3, b.4][k])
            .sum()
    }
    fn products(&self) -> u64 {
        self.sum(2) + self.sum(3)
    }
    fn max_shape(&self) -> (u64, u64) {
        let rows = self.shapes.iter().map(|s| s.0).max().unwrap_or(0);
        let nonzeros = self.shapes.iter().map(|s| s.1).max().unwrap_or(0);
        (rows, nonzeros)
    }
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let columns = matrix.num_columns();
        self.shapes
            .push((matrix.num_rows() as u64, matrix.nonzeros() as u64));
        let (mut reducers, mut pairs): (Vec<Row<F>>, Vec<Row<F>>) = (Vec::new(), Vec::new());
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
        reducers.sort_by_key(|row| row[0].0);
        if promote_first() {
            // `MacaulayMatrix::promote_first`: the first pair row at each lead no reducer holds goes
            // ahead of the rest, each group in arrival order.
            let mut taken = vec![false; columns];
            for row in &reducers {
                taken[row[0].0] = true;
            }
            let (mut front, mut back) = (Vec::new(), Vec::new());
            for row in pairs {
                if taken[row[0].0] {
                    back.push(row);
                } else {
                    taken[row[0].0] = true;
                    front.push(row);
                }
            }
            front.extend(back);
            pairs = front;
        }
        let (forward, finish, operations) = replay(&reducers, &pairs, &original_leads, columns);
        self.batches.push((
            pairs.len() as u64,
            reducers.len() as u64,
            forward,
            finish,
            operations,
        ));
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Defer {
    Off,
    /// Until the first update that begins with more than `DEFER_LIVE` live pairs.
    Bounded,
    Always,
}

/// A bound on one batch's matrix, applied to a prefix of the least degree's pairs (#1458).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Limit {
    None,
    /// Symbolic rows, pair rows and reducer rows together.
    Rows(usize),
    /// Symbolic nonzeros: the term counts of every row, before elimination.
    Fill(usize),
    /// Pairs, the first in queue order: `max_pairs_per_batch` replayed in this loop.
    Pairs(usize),
}

struct Policy {
    name: String,
    split: bool,
    defer: Defer,
    limit: Limit,
}

/// The longest prefix of `pairs` whose symbolic matrix stays within `limit`, by bisection, and at
/// least one pair. The closure grows as pairs are added, except where a later pair's lcm replaces
/// a reducer row, so bisection finds the boundary or a prefix next to it.
fn limited_prefix<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    pairs: &[CriticalPair<N>],
    limit: Limit,
    options: &F4Options,
    probes: &mut u64,
) -> usize {
    let bound = match limit {
        Limit::None => return pairs.len(),
        Limit::Pairs(p) => return pairs.len().min(p),
        Limit::Rows(r) => r,
        // Every row has a term, so a fill bound is also a row bound.
        Limit::Fill(e) => e,
    };
    let mut fits = |k: usize| -> bool {
        *probes += 1;
        let symbolic = symbolic_preprocessing_seeded(
            basis,
            &pairs[..k],
            bound,
            options.reduction.reducer_selection,
            &mut ReducerCache::disabled(),
            options.pairs.pair_multiples,
        );
        match (symbolic, limit) {
            (Err(_), _) => false,
            (Ok(p), Limit::Fill(e)) => fill(basis, &p.rows) <= e,
            (Ok(_), _) => true,
        }
    };
    if fits(pairs.len()) {
        return pairs.len();
    }
    // `lo` is taken whether it fits or not; `hi` does not fit.
    let (mut lo, mut hi) = (1, pairs.len());
    while hi - lo > 1 {
        let mid = lo + (hi - lo) / 2;
        if fits(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    lo
}

/// The symbolic matrix's nonzeros: each row is a shifted basis element, all of its terms.
fn fill<const N: usize, F: FiniteField>(
    basis: &MonicBasis<N, F>,
    rows: &[PreprocessedRow<N>],
) -> usize {
    rows.iter()
        .map(|row| basis.element(row.basis_index).terms.len())
        .sum()
}

/// Where a pending pair came from, for attributing what the criteria later did to it.
#[derive(Clone, Copy, Default)]
struct Tag {
    /// Selected one degree past its lcm's.
    bumped: bool,
    /// Left in the set by a split.
    left: bool,
}

/// What the pair loop saw.
#[derive(Default)]
struct Counts {
    gm_pending: u64,
    gm_new: u64,
    product: u64,
    chain: u64,
    /// Pairs taken into batches, before and after the selection criteria.
    selected: u64,
    reduced: u64,
    elements_added: u64,
    fallen: u64,
    /// Pairs formed (after Gebauer–Möller) with a fallen element.
    fallen_pairs: u64,
    bumped: u64,
    bumped_dropped_gm: u64,
    bumped_dropped_selection: u64,
    bumped_reduced: u64,
    /// The batch at which the bounded step ended (live pairs past 128), or none.
    defer_ended_at_batch: Option<u64>,
    splits: u64,
    split_degrees: Vec<(u64, u64)>,
    left: u64,
    left_dropped_gm: u64,
    left_dropped_selection: u64,
    left_reduced: u64,
    /// Batches whose pairs span more than one lcm degree.
    mixed_batches: u64,
    max_pairs_per_batch: u64,
    /// The most live pairs any selection degree held when it was selected.
    max_at_degree: u64,
    /// Batches a row, fill or pair limit cut short of their degree, and the symbolic probes spent.
    cut: u64,
    probes: u64,
    /// Limited batches whose built matrix differs from the symbolic estimate's rows or fill.
    estimate_mismatch: u64,
}

type Key<const N: usize> = (u64, CriticalPair<N>);

struct Pairs<const N: usize> {
    pending: BTreeMap<Key<N>, Tag>,
    handled: HashSet<(usize, usize)>,
}

impl<const N: usize> Pairs<N> {
    /// `PairQueue::push_pairs_from_leads` under `PairCriteria::ALL`, with the deferral tag.
    fn update(
        &mut self,
        leads: &[Monomial<N>],
        added: usize,
        fallen: &[bool],
        defer_on: bool,
        counts: &mut Counts,
    ) {
        let h = leads[added];
        let condition = |pair: &CriticalPair<N>| {
            divides(&h, &pair.lcm)
                && Monomial::lcm(&leads[pair.left], &h) != pair.lcm
                && Monomial::lcm(&h, &leads[pair.right]) != pair.lcm
        };
        let stale: Vec<Key<N>> = self
            .pending
            .keys()
            .filter(|(_, pair)| condition(pair))
            .cloned()
            .collect();
        for key in stale {
            let tag = self.pending.remove(&key).expect("present");
            counts.gm_pending += 1;
            counts.bumped_dropped_gm += tag.bumped as u64;
            counts.left_dropped_gm += tag.left as u64;
        }
        let mut accepted: Vec<usize> = Vec::new();
        for existing in 0..added {
            if are_relatively_prime(&h, &leads[existing]) {
                accepted.push(existing);
                continue;
            }
            let lcm = Monomial::lcm(&h, &leads[existing]);
            let blocked = ((existing + 1)..added)
                .chain(accepted.iter().copied())
                .any(|other| divides(&Monomial::lcm(&h, &leads[other]), &lcm));
            if blocked {
                counts.gm_new += 1;
            } else {
                accepted.push(existing);
            }
        }
        for existing in accepted {
            if are_relatively_prime(&h, &leads[existing]) {
                counts.gm_new += 1;
                continue;
            }
            let pair = CriticalPair::from_leads(leads, existing, added);
            let involves_fallen = fallen[existing] || fallen[added];
            counts.fallen_pairs += involves_fallen as u64;
            let bumped = defer_on && involves_fallen;
            counts.bumped += bumped as u64;
            let effective = pair.degree + bumped as u64;
            self.pending.insert(
                (effective, pair),
                Tag {
                    bumped,
                    left: false,
                },
            );
        }
    }

    fn handled(&self, a: usize, b: usize, in_batch: &HashSet<(usize, usize)>) -> bool {
        let key = (a.min(b), a.max(b));
        self.handled.contains(&key) && !in_batch.contains(&key)
    }
}

struct Outcome<const N: usize, F: FiniteField> {
    basis: Vec<MultivariatePolynomial<N, F>>,
    census: Census,
    counts: Counts,
    /// Per batch: (pairs reduced, rows, reducer rows, row operations, candidate products).
    statistics: Vec<(usize, usize, usize, usize, usize)>,
}

/// `--promote-first` runs every arm, the library's included, with #1423's `promote_first`.
fn promote_first() -> bool {
    std::env::args().any(|a| a == "--promote-first")
}

fn options() -> F4Options {
    (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
        options.reduction = F4Reduction {
            promote_first: promote_first(),
            ..F4Reduction::conventional()
        };
    })
}

fn run_policy<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    policy: &Policy,
) -> Outcome<N, F> {
    let options = options();
    let mut basis: Vec<MultivariatePolynomial<N, F>> = Vec::new();
    for p in system.iter().filter(|p| !p.is_zero()) {
        let monic = p.scale(&p.leading_coefficient(ORDER).inverse());
        if !basis.contains(&monic) {
            basis.push(monic);
        }
    }
    let mut monic = MonicBasis::new(&basis, ORDER);
    let mut leads: Vec<Monomial<N>> = monic.leading_monomials().collect();
    let mut fallen = vec![false; basis.len()];
    let mut counts = Counts::default();
    let mut pairs = Pairs {
        pending: BTreeMap::new(),
        handled: HashSet::new(),
    };
    let mut defer_on = policy.defer != Defer::Off;
    let mut split_done: BTreeSet<u64> = BTreeSet::new();
    let mut cache = ReducerCache::new(options.reduction.reducer_cache);
    let mut census = Census::default();
    let mut statistics = Vec::new();

    // The update for element `added`, with the bounded step's end checked as it begins.
    macro_rules! update {
        ($added:expr) => {{
            if policy.defer == Defer::Bounded && defer_on && pairs.pending.len() > DEFER_LIVE {
                defer_on = false;
                counts.defer_ended_at_batch = Some(statistics.len() as u64);
            }
            pairs.update(&leads, $added, &fallen, defer_on, &mut counts);
        }};
    }
    for right in 0..leads.len() {
        update!(right);
    }

    while let Some(((degree, _), _)) = pairs.pending.first_key_value() {
        let degree = *degree;
        let at_degree: Vec<Key<N>> = pairs
            .pending
            .keys()
            .take_while(|(d, _)| *d == degree)
            .cloned()
            .collect();
        counts.max_at_degree = counts.max_at_degree.max(at_degree.len() as u64);
        let chosen: Vec<Key<N>> =
            if policy.split && at_degree.len() > SPLIT_LEAST && split_done.insert(degree) {
                let mut least = at_degree.clone();
                least.sort_by(|a, b| {
                    ORDER
                        .cmp(&a.1.lcm, &b.1.lcm)
                        .then(a.1.left.cmp(&b.1.left))
                        .then(a.1.right.cmp(&b.1.right))
                });
                least.truncate(SPLIT_TAKE);
                least.sort();
                counts.splits += 1;
                counts.split_degrees.push((degree, at_degree.len() as u64));
                let taken: BTreeSet<&Key<N>> = least.iter().collect();
                for key in &at_degree {
                    if !taken.contains(key) {
                        let tag = pairs.pending.get_mut(key).expect("pending");
                        if !tag.left {
                            tag.left = true;
                            counts.left += 1;
                        }
                    }
                }
                least
            } else if policy.limit != Limit::None {
                let candidates: Vec<CriticalPair<N>> =
                    at_degree.iter().map(|k| k.1.clone()).collect();
                let take = limited_prefix(
                    &monic,
                    &candidates,
                    policy.limit,
                    &options,
                    &mut counts.probes,
                );
                if take < at_degree.len() {
                    counts.cut += 1;
                }
                at_degree[..take].to_vec()
            } else {
                at_degree
            };
        let mut selected: Vec<(CriticalPair<N>, Tag)> = Vec::with_capacity(chosen.len());
        for key in chosen {
            let tag = pairs.pending.remove(&key).expect("pending");
            pairs.handled.insert((key.1.left, key.1.right));
            selected.push((key.1, tag));
        }
        counts.selected += selected.len() as u64;
        let in_batch: HashSet<(usize, usize)> =
            selected.iter().map(|(p, _)| (p.left, p.right)).collect();
        let mut batch: Vec<CriticalPair<N>> = Vec::new();
        for (pair, tag) in selected {
            let dropped = if are_relatively_prime(&leads[pair.left], &leads[pair.right]) {
                counts.product += 1;
                true
            } else if (0..leads.len()).any(|k| {
                k != pair.left
                    && k != pair.right
                    && divides(&leads[k], &pair.lcm)
                    && pairs.handled(pair.left, k, &in_batch)
                    && pairs.handled(pair.right, k, &in_batch)
            }) {
                counts.chain += 1;
                true
            } else {
                false
            };
            if dropped {
                counts.bumped_dropped_selection += tag.bumped as u64;
                counts.left_dropped_selection += tag.left as u64;
            } else {
                counts.bumped_reduced += tag.bumped as u64;
                counts.left_reduced += tag.left as u64;
                batch.push(pair);
            }
        }
        if batch.is_empty() {
            continue;
        }
        counts.reduced += batch.len() as u64;
        counts.max_pairs_per_batch = counts.max_pairs_per_batch.max(batch.len() as u64);
        if batch.iter().any(|p| p.degree != batch[0].degree) {
            counts.mixed_batches += 1;
        }
        let estimate = matches!(policy.limit, Limit::Rows(_) | Limit::Fill(_)).then(|| {
            let p = symbolic_preprocessing_seeded(
                &monic,
                &batch,
                usize::MAX,
                options.reduction.reducer_selection,
                &mut ReducerCache::disabled(),
                options.pairs.pair_multiples,
            )
            .expect("unbounded");
            (p.rows.len() as u64, fill(&monic, &p.rows) as u64)
        });
        let outcome =
            reduce_batch_observed_in(&monic, &batch, ORDER, &options, &mut cache, &mut census)
                .expect("batch reduces");
        if let Some(estimate) = estimate {
            counts.estimate_mismatch += (census.shapes.last() != Some(&estimate)) as u64;
        }
        let s = &outcome.statistics;
        statistics.push((
            s.pairs,
            s.rows,
            s.reducer_rows,
            s.elimination.row_operations,
            s.candidate_reduction.coefficient_products,
        ));
        for candidate in outcome.candidates {
            let added = basis.len();
            monic.push(&candidate, ORDER);
            leads.push(monic.element(added).leading_monomial);
            let fell = leads[added].degree() < degree;
            fallen.push(fell);
            counts.fallen += fell as u64;
            counts.elements_added += 1;
            basis.push(candidate);
            update!(added);
        }
    }
    Outcome {
        basis,
        census,
        counts,
        statistics,
    }
}

/// The reduced basis, sorted, as one digest.
fn digest<const N: usize, F: FiniteField>(basis: &[MultivariatePolynomial<N, F>]) -> String {
    let mut text: Vec<String> = basis.iter().map(|p| format!("{p:?}")).collect();
    text.sort();
    sha256_hex(text.join("\n").as_bytes())
}

fn json_counts(c: &Counts) -> Json {
    Json::object([
        ("gm_pending", Json::int(c.gm_pending)),
        ("gm_new", Json::int(c.gm_new)),
        ("product", Json::int(c.product)),
        ("chain", Json::int(c.chain)),
        ("selected", Json::int(c.selected)),
        ("reduced", Json::int(c.reduced)),
        ("max_pairs_per_batch", Json::int(c.max_pairs_per_batch)),
        ("max_at_degree", Json::int(c.max_at_degree)),
        ("elements_added", Json::int(c.elements_added)),
        ("fallen", Json::int(c.fallen)),
        ("fallen_pairs_formed", Json::int(c.fallen_pairs)),
        ("bumped", Json::int(c.bumped)),
        ("bumped_dropped_gm", Json::int(c.bumped_dropped_gm)),
        (
            "bumped_dropped_selection",
            Json::int(c.bumped_dropped_selection),
        ),
        ("bumped_reduced", Json::int(c.bumped_reduced)),
        (
            "defer_ended_at_batch",
            c.defer_ended_at_batch.map_or(Json::Null, Json::int),
        ),
        ("splits", Json::int(c.splits)),
        (
            "split_degrees",
            Json::string(
                c.split_degrees
                    .iter()
                    .map(|(d, n)| format!("{d}:{n}"))
                    .collect::<Vec<_>>()
                    .join(","),
            ),
        ),
        ("left", Json::int(c.left)),
        ("left_dropped_gm", Json::int(c.left_dropped_gm)),
        (
            "left_dropped_selection",
            Json::int(c.left_dropped_selection),
        ),
        ("left_reduced", Json::int(c.left_reduced)),
        ("mixed_batches", Json::int(c.mixed_batches)),
        ("cut", Json::int(c.cut)),
        ("probes", Json::int(c.probes)),
        ("estimate_mismatch", Json::int(c.estimate_mismatch)),
    ])
}

fn arm_line(target: &str, arm: &str, census: &Census, extra: Json, reference: u64) -> String {
    let products = census.products();
    Json::object([
        ("target", Json::string(target)),
        ("arm", Json::string(arm)),
        ("promote_first", Json::Bool(promote_first())),
        ("batches", Json::int(census.batches.len() as u64)),
        ("pair_rows", Json::int(census.sum(0))),
        ("reducer_rows", Json::int(census.sum(1))),
        ("forward_products", Json::int(census.sum(2))),
        ("finish_products", Json::int(census.sum(3))),
        ("products", Json::int(products)),
        ("row_operations", Json::int(census.sum(4))),
        ("max_rows", Json::int(census.max_shape().0)),
        ("max_nonzeros", Json::int(census.max_shape().1)),
        (
            "products_over_plain",
            Json::string(format!("{:.4}", products as f64 / reference as f64)),
        ),
        ("pairs", extra),
    ])
    .to_json()
    .replace('\n', "")
}

fn run<const N: usize, F: FiniteField>(target: &str, system: &[MultivariatePolynomial<N, F>]) {
    let arms: Vec<String> = std::env::args()
        .skip_while(|a| a != "--arms")
        .nth(1)
        .unwrap_or("plain,split,defer,defer-always,both,cap512".into())
        .split(',')
        .map(str::to_string)
        .collect();
    // The library's run, which the plain arm must reproduce.
    let mut library = Census::default();
    let (basis, statistics) = f4_observed(system, ORDER, &options(), &mut library).expect("F4");
    let reference = digest(&basis);
    assert_eq!(library.sum(4), statistics.row_operations as u64);
    assert_eq!(
        library.sum(3),
        statistics.candidate_reduction.coefficient_products as u64
    );
    let plain_products = library.products();
    println!(
        "{}",
        Json::object([
            ("target", Json::string(target)),
            ("arm", Json::string("library")),
            ("basis_elements", Json::size(basis.len())),
            ("basis_digest", Json::string(&reference)),
            ("batches", Json::size(statistics.batches)),
            ("products", Json::int(plain_products)),
            ("max_rows", Json::int(library.max_shape().0)),
            ("max_nonzeros", Json::int(library.max_shape().1)),
            (
                "shapes",
                Json::string(
                    library
                        .shapes
                        .iter()
                        .map(|(r, e)| format!("{r}:{e}"))
                        .collect::<Vec<_>>()
                        .join(","),
                ),
            ),
        ])
        .to_json()
        .replace('\n', "")
    );
    for arm in &arms {
        if arm == "cap512" {
            let options = (options()).configured(|options| {
                options.pairs = F4Pairs {
                    max_pairs_per_batch: Some(SPLIT_TAKE),
                    ..options.pairs
                };
            });
            let mut census = Census::default();
            let (capped, s) = f4_observed(system, ORDER, &options, &mut census).expect("F4");
            assert_eq!(digest(&capped), reference, "cap512 changed the basis");
            let extra = Json::object([
                ("reduced", Json::size(s.pairs_reduced)),
                ("max_pairs_per_batch", Json::size(s.max_pairs_per_batch)),
                ("criteria_total", Json::size(s.criteria.total())),
            ]);
            println!("{}", arm_line(target, arm, &census, extra, plain_products));
            continue;
        }
        let bound = |prefix: &str| -> Option<usize> {
            arm.strip_prefix(prefix)
                .map(|n| n.parse().expect("a numeric bound"))
        };
        let limit = if let Some(r) = bound("rows:") {
            Limit::Rows(r)
        } else if let Some(e) = bound("fill:") {
            Limit::Fill(e)
        } else if let Some(p) = bound("cap:") {
            Limit::Pairs(p)
        } else {
            Limit::None
        };
        let (split, defer) = match arm.as_str() {
            "plain" => (false, Defer::Off),
            "split" => (true, Defer::Off),
            "defer" => (false, Defer::Bounded),
            "defer-always" => (false, Defer::Always),
            "both" => (true, Defer::Bounded),
            _ if limit != Limit::None => (false, Defer::Off),
            other => panic!("unknown arm {other}"),
        };
        let policy = Policy {
            name: arm.clone(),
            split,
            defer,
            limit,
        };
        let outcome = run_policy(system, &policy);
        let reduced = interreduce_for_benchmark(outcome.basis, ORDER);
        assert_eq!(
            digest(&reduced),
            reference,
            "{} changed the basis",
            policy.name
        );
        if policy.name == "plain" {
            // The loop is the library's: the same batches, matrix for matrix.
            assert_eq!(outcome.census.batches, library.batches, "plain arm differs");
            assert_eq!(outcome.statistics.len(), statistics.batches);
            let ops: usize = outcome.statistics.iter().map(|s| s.3).sum();
            assert_eq!(ops, statistics.row_operations);
            assert_eq!(outcome.counts.reduced as usize, statistics.pairs_reduced);
        }
        println!(
            "{}",
            arm_line(
                target,
                &policy.name,
                &outcome.census,
                json_counts(&outcome.counts),
                plain_products
            )
        );
    }
}

/// Dense MQ with every coefficient of degree at most 2 nonzero: `examples/m33_qualify.rs`'s
/// `full_mq`, so seed 0 is the M36 panel's `mq-full-N-s0` and the frozen wide-corpus `mq-random-N`.
fn full_mq<const N: usize, F: FiniteField>(seed: u64) -> Vec<MultivariatePolynomial<N, F>> {
    use rand::{rngs::StdRng, SeedableRng};
    let names: Vec<_> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: [&str; N] = std::array::from_fn(|i| names[i].as_str());
    let mut rng = StdRng::seed_from_u64(0x73800000 + N as u64 + (seed << 32));
    let mut coefficient = || loop {
        let c = F::random(&mut rng);
        if !c.is_zero() {
            break c;
        }
    };
    (0..N)
        .map(|_| {
            let mut terms = vec![coefficient().to_string()];
            for i in 0..N {
                terms.push(format!("{}*x{}", coefficient(), i + 1));
                for j in i..N {
                    terms.push(format!("{}*x{}*x{}", coefficient(), i + 1, j + 1));
                }
            }
            MultivariatePolynomial::parse(&terms.join("+"), refs).expect("dense polynomial")
        })
        .collect()
}

/// A prime-field record of M34's public catalog, by id.
fn catalog<const N: usize, F: FiniteField>(id: &str) -> Vec<MultivariatePolynomial<N, F>> {
    let records = Json::parse(M34_CATALOG).expect("catalog");
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .expect("catalog record");
    record
        .get("equations")
        .unwrap()
        .items()
        .iter()
        .map(|equation| {
            let terms: Vec<(F, Monomial<N>)> = equation
                .items()
                .iter()
                .map(|term| {
                    let c = term.get("coefficient").unwrap().items()[0]
                        .as_str()
                        .unwrap()
                        .parse::<u64>()
                        .unwrap();
                    let e: Vec<u32> = term
                        .get("exponents")
                        .unwrap()
                        .items()
                        .iter()
                        .map(|e| e.as_int().unwrap() as u32)
                        .collect();
                    (F::new(c), Monomial::new(&e))
                })
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// The frozen wide-corpus row, checked against its digest.
fn wide<const N: usize, F: FiniteField>(
    field: &str,
    name: &str,
) -> Vec<MultivariatePolynomial<N, F>> {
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
    let variables = strings("variables");
    let names: [&str; N] = std::array::from_fn(|i| variables[i].as_str());
    strings("generators")
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect()
}

fn main() {
    let target = std::env::args()
        .skip_while(|a| a != "--target")
        .nth(1)
        .expect("--target mq11-m31 | eco12-m31 | katsura12-m31 | chandra11-m31 | mq11-goldilocks");
    match target.as_str() {
        "mq11-m31" => run::<11, Zp2147483647>(&target, &full_mq::<11, Zp2147483647>(0)),
        "mq11-goldilocks" => {
            // The same construction at Goldilocks is the frozen wide row, polynomial for polynomial.
            let frozen = wide::<11, Goldilocks>("goldilocks", "mq-random-11");
            let built = full_mq::<11, Goldilocks>(0);
            assert!(frozen == built, "full_mq seed 0 is not the frozen row");
            run::<11, Goldilocks>(&target, &built)
        }
        "eco12-m31" => run::<12, Zp2147483647>(&target, &eco::<12, Zp2147483647>()),
        "katsura12-m31" => run::<12, Zp2147483647>(&target, &katsura::<12, Zp2147483647>()),
        "chandra11-m31" => run::<11, Zp2147483647>(
            &target,
            &catalog::<11, Zp2147483647>("gen-chandrasekhar-h-11@p31"),
        ),
        "katsura8-m31" => run::<8, Zp2147483647>(&target, &katsura::<8, Zp2147483647>()),
        other => panic!("unknown target {other}"),
    }
}
