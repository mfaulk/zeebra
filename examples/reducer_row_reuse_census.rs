//! #1419: how many of conventional F4's reducer rows the batch before had already built.
//!
//! cargo run --release --example reducer_row_reuse_census -- --catalog FILE --id ID
//!     [--model] [--batches]
//!
//! `FILE` is a `corpus-instance-v1` catalog such as the M36 panel's (`research/1333-m36-panel`).
//! Runs exact conventional F4 once (default options, one worker, serial closure,
//! `CacheMode::Count`) and keys every matrix row by `(element, multiplier)`, read from the batch
//! observer's matrix before elimination. Per batch it counts the reducer rows whose key was a row
//! of the batch immediately before (grobx's reuse, `MANUAL.md` *Rows from the basis alone*), was a
//! reducer row there, or was a reducer row in any earlier batch (what `CacheMode::Count` counts,
//! checked against the run's own `reducer_rows_reused`). Each count carries the rows' terms, which
//! is what building them costs: the closure is per-term work (#859). The basis is append-only, which
//! the observer asserts, so a repeated key is the same polynomial.
//!
//! `--model` also replays every batch's row building twice, on the observer's side, over the same
//! rows in the same order: as the shipping path does it (shift each term, intern it in a batch-local
//! table), and as a run-persistent table would (rows the batch before built under the same key read
//! back from a flat buffer of run-wide ids; the rest shifted and interned in the run-wide table;
//! columns marked in a bitmap). The two orders alternate batch by batch. Its times are unpinned
//! development figures and model only the term loop, not the divisor search or the queue.
//!
//! Counts are deterministic and independent of the machine. One JSON line per run; `--batches`
//! adds one per batch before it.
use std::{
    collections::{HashMap, HashSet},
    hint::black_box,
    time::{Duration, Instant},
};
use zeebra::{
    fields::{PrimeFieldElement64, Zp18446744073709551557, Zp2147483647},
    grobner::{
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, symbolic::RowKind},
        f4_observed,
        pairs::CriticalPair,
        BatchObserver, CacheMode, F4Diagnostics, F4Options, F4Parallel, F4Reduction,
        ParallelForward, ParallelSymbolic,
    },
    util::{sha256_hex, Json},
    BuildMonomialHasher, FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

type Key<const N: usize> = (usize, Monomial<N>);
type KeySet<const N: usize> = HashSet<Key<N>, BuildMonomialHasher>;

/// Rows and the terms they carry.
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    rows: u64,
    terms: u64,
}

impl Tally {
    fn add(&mut self, terms: usize) {
        self.rows += 1;
        self.terms += terms as u64;
    }

    fn merge(&mut self, other: &Self) {
        self.rows += other.rows;
        self.terms += other.terms;
    }

    fn json(&self) -> Json {
        Json::object([
            ("rows", Json::int(self.rows)),
            ("terms", Json::int(self.terms)),
        ])
    }
}

/// One batch of the census.
#[derive(Clone, Debug, Default)]
struct Batch {
    degree: u64,
    pairs: usize,
    columns: usize,
    /// Columns that were columns of the batch before.
    columns_adjacent: usize,
    pair_rows: Tally,
    reducers: Tally,
    /// Reducer rows whose key was any row of the batch before.
    adjacent: Tally,
    /// Of those, keys that were reducer rows there.
    adjacent_reducer: Tally,
    /// Reducer rows whose key was a reducer row in any earlier batch (`CacheMode::Count`).
    earlier_reducer: Tally,
    /// Reducer rows whose key was any row in any earlier batch.
    earlier_any: Tally,
    /// Pair rows whose key was any row of the batch before.
    pair_adjacent: Tally,
    /// Run-wide ids a one-batch buffer holds entering this batch: every row of the batch before.
    buffer_entries: u64,
    /// Monomials in the run-wide table after this batch, under `--model`.
    table_monomials: usize,
    build: Duration,
    reuse: Duration,
}

impl Batch {
    fn json(&self, index: usize) -> Json {
        Json::object([
            ("batch", Json::size(index)),
            ("degree", Json::int(self.degree)),
            ("pairs", Json::size(self.pairs)),
            ("columns", Json::size(self.columns)),
            ("columns_adjacent", Json::size(self.columns_adjacent)),
            ("pair_rows", self.pair_rows.json()),
            ("reducers", self.reducers.json()),
            ("adjacent", self.adjacent.json()),
            ("adjacent_reducer", self.adjacent_reducer.json()),
            ("earlier_reducer", self.earlier_reducer.json()),
            ("earlier_any", self.earlier_any.json()),
            ("pair_adjacent", self.pair_adjacent.json()),
            ("buffer_entries", Json::int(self.buffer_entries)),
            ("model_build_ns", Json::nanos(self.build)),
            ("model_reuse_ns", Json::nanos(self.reuse)),
        ])
    }
}

/// The two term loops `--model` times, and the state the persistent one keeps between batches.
#[derive(Default)]
struct Model<const N: usize> {
    /// Shipping: a batch-local interner, cleared per batch.
    local: HashMap<Monomial<N>, u32, BuildMonomialHasher>,
    handles: Vec<u32>,
    /// Persistent: the run-wide table, a column bitmap over its ids, and the batch's columns.
    table: HashMap<Monomial<N>, u32, BuildMonomialHasher>,
    marked: Vec<bool>,
    columns: Vec<u32>,
    /// The flat buffer: each row of the batch before, by key, as a range of `arena`.
    previous: HashMap<Key<N>, (u32, u32), BuildMonomialHasher>,
    arena: Vec<u32>,
    next: HashMap<Key<N>, (u32, u32), BuildMonomialHasher>,
    next_arena: Vec<u32>,
}

impl<const N: usize> Model<N> {
    fn build(&mut self, rows: &[(Key<N>, &[Monomial<N>])]) -> Duration {
        let started = Instant::now();
        self.local.clear();
        self.handles.clear();
        for ((_, multiplier), terms) in rows {
            for term in *terms {
                let fresh = self.local.len() as u32;
                let handle = *self.local.entry(term * multiplier).or_insert(fresh);
                self.handles.push(handle);
            }
        }
        black_box(&self.handles);
        started.elapsed()
    }

    fn reuse(&mut self, rows: &[(Key<N>, &[Monomial<N>])]) -> Duration {
        let started = Instant::now();
        self.next.clear();
        self.next_arena.clear();
        self.columns.clear();
        for (key, terms) in rows {
            let start = self.next_arena.len() as u32;
            if let Some(&(from, length)) = self.previous.get(key) {
                for &id in &self.arena[from as usize..(from + length) as usize] {
                    if !self.marked[id as usize] {
                        self.marked[id as usize] = true;
                        self.columns.push(id);
                    }
                    self.next_arena.push(id);
                }
            } else {
                for term in *terms {
                    let fresh = self.table.len() as u32;
                    let id = *self.table.entry(term * key.1).or_insert(fresh);
                    if id as usize == self.marked.len() {
                        self.marked.push(false);
                    }
                    if !self.marked[id as usize] {
                        self.marked[id as usize] = true;
                        self.columns.push(id);
                    }
                    self.next_arena.push(id);
                }
            }
            let length = self.next_arena.len() as u32 - start;
            self.next.insert(*key, (start, length));
        }
        for &id in &self.columns {
            self.marked[id as usize] = false;
        }
        std::mem::swap(&mut self.previous, &mut self.next);
        std::mem::swap(&mut self.arena, &mut self.next_arena);
        black_box(&self.columns);
        started.elapsed()
    }
}

#[derive(Default)]
struct Census<const N: usize> {
    model: Option<Model<N>>,
    /// Each element's term monomials, as first seen; the basis only grows.
    elements: Vec<(Monomial<N>, Vec<Monomial<N>>)>,
    degree: u64,
    pairs: usize,
    previous_rows: KeySet<N>,
    previous_reducers: KeySet<N>,
    previous_columns: HashSet<Monomial<N>, BuildMonomialHasher>,
    earlier_rows: KeySet<N>,
    earlier_reducers: KeySet<N>,
    batches: Vec<Batch>,
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census<N> {
    fn batch(&mut self, basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        for (index, (lead, terms)) in self.elements.iter().enumerate() {
            let element = basis.element(index);
            assert!(
                element.leading_monomial == *lead && element.terms.len() == terms.len(),
                "basis element {index} changed between batches"
            );
        }
        for index in self.elements.len()..basis.len() {
            let element = basis.element(index);
            let terms = element.terms.iter().map(|(m, _)| *m).collect();
            self.elements.push((element.leading_monomial, terms));
        }
        self.degree = pairs.iter().map(|p| p.degree).max().unwrap_or(0);
        self.pairs = pairs.len();
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let mut batch = Batch {
            degree: self.degree,
            pairs: self.pairs,
            columns: matrix.num_columns(),
            buffer_entries: self
                .previous_rows
                .iter()
                .map(|(e, _)| self.elements[*e].1.len() as u64)
                .sum(),
            ..Batch::default()
        };
        batch.columns_adjacent = matrix
            .columns()
            .iter()
            .filter(|m| self.previous_columns.contains(m))
            .count();
        let mut rows: KeySet<N> = HashSet::default();
        let mut reducers: KeySet<N> = HashSet::default();
        let mut ordered: Vec<(Key<N>, &[Monomial<N>])> = Vec::new();
        for (i, origin) in matrix.row_origins().iter().enumerate() {
            let key = (origin.basis_index, origin.multiplier);
            let terms = &self.elements[origin.basis_index].1;
            assert_eq!(matrix.matrix().row(i).entries().len(), terms.len());
            match origin.kind {
                RowKind::Reducer => {
                    batch.reducers.add(terms.len());
                    if self.previous_rows.contains(&key) {
                        batch.adjacent.add(terms.len());
                    }
                    if self.previous_reducers.contains(&key) {
                        batch.adjacent_reducer.add(terms.len());
                    }
                    if self.earlier_reducers.contains(&key) {
                        batch.earlier_reducer.add(terms.len());
                    }
                    if self.earlier_rows.contains(&key) {
                        batch.earlier_any.add(terms.len());
                    }
                    assert!(reducers.insert(key), "a reducer key repeats within a batch");
                }
                RowKind::PairComponent { .. } => {
                    batch.pair_rows.add(terms.len());
                    if self.previous_rows.contains(&key) {
                        batch.pair_adjacent.add(terms.len());
                    }
                }
            }
            rows.insert(key);
            ordered.push((key, terms));
        }
        if let Some(model) = self.model.as_mut() {
            // Alternate which loop runs first, so neither always finds the terms in cache.
            if self.batches.len().is_multiple_of(2) {
                batch.build = model.build(&ordered);
                batch.reuse = model.reuse(&ordered);
            } else {
                batch.reuse = model.reuse(&ordered);
                batch.build = model.build(&ordered);
            }
            batch.table_monomials = model.table.len();
        }
        self.earlier_rows.extend(rows.iter().copied());
        self.earlier_reducers.extend(reducers.iter().copied());
        self.previous_rows = rows;
        self.previous_reducers = reducers;
        self.previous_columns = matrix.columns().iter().copied().collect();
        self.batches.push(batch);
    }
}

struct Record {
    id: String,
    digest: String,
    characteristic: String,
    variables: Vec<String>,
    equations: Vec<Vec<(String, Vec<u32>)>>,
}

/// The element of `F` congruent to the non-negative decimal `digits`.
fn from_decimal<F: FiniteField>(digits: &str) -> F {
    let mut value = F::zero();
    for chunk in digits.as_bytes().chunks(18) {
        let text = std::str::from_utf8(chunk).expect("ASCII digits");
        let shift = (0..chunk.len()).fold(F::one(), |s, _| s * F::new(10));
        value = value * shift + F::new(text.parse().expect("at most 18 digits"));
    }
    value
}

fn find_record(catalog: &str, id: &str) -> Record {
    let records = Json::parse(catalog).expect("catalog is JSON");
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .unwrap_or_else(|| panic!("no record {id}"));
    let text = |j: Option<&Json>| j.and_then(Json::as_str).unwrap().to_string();
    assert_eq!(text(record.get("schema")), "corpus-instance-v1");
    assert_eq!(text(record.get("order")), "grevlex");
    let field = record.get("field").unwrap();
    assert_eq!(
        field.get("extension_degree").and_then(Json::as_int),
        Some(1)
    );
    let variables: Vec<String> = record
        .get("variables")
        .unwrap()
        .items()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    let equations = record
        .get("equations")
        .unwrap()
        .items()
        .iter()
        .map(|equation| {
            equation
                .items()
                .iter()
                .map(|term| {
                    let coefficient = match term.get("coefficient").map(Json::items) {
                        Some([c]) => text(Some(c)),
                        _ => panic!("{id}: a prime-field coefficient is one integer"),
                    };
                    let exponents: Vec<u32> = term
                        .get("exponents")
                        .unwrap()
                        .items()
                        .iter()
                        .map(|e| u32::try_from(e.as_int().unwrap()).unwrap())
                        .collect();
                    assert_eq!(exponents.len(), variables.len());
                    (coefficient, exponents)
                })
                .collect()
        })
        .collect();
    Record {
        id: id.to_string(),
        digest: text(record.get("normalized_input_digest")),
        characteristic: text(field.get("characteristic")),
        variables,
        equations,
    }
}

fn polynomials<const N: usize, F: FiniteField>(
    record: &Record,
) -> Vec<MultivariatePolynomial<N, F>> {
    record
        .equations
        .iter()
        .map(|terms| {
            let terms: Vec<(F, Monomial<N>)> = terms
                .iter()
                .map(|(c, e)| (from_decimal(c), Monomial::new(e)))
                .collect();
            MultivariatePolynomial::new(&terms)
        })
        .collect()
}

/// A share as a three-decimal string, zero over zero being zero.
fn share(part: u64, whole: u64) -> Json {
    Json::string(format!("{:.3}", part as f64 / whole.max(1) as f64))
}

/// The median of the per-batch shares of `part` in `whole`, over batches with a nonzero whole.
fn median_share(batches: &[Batch], part: fn(&Batch) -> u64, whole: fn(&Batch) -> u64) -> Json {
    let mut shares: Vec<f64> = batches
        .iter()
        .filter(|b| whole(b) > 0)
        .map(|b| part(b) as f64 / whole(b) as f64)
        .collect();
    shares.sort_by(f64::total_cmp);
    match shares.len() {
        0 => Json::Null,
        n => Json::string(format!("{:.3}", shares[n / 2])),
    }
}

fn run<const N: usize, F: FiniteField>(record: &Record, model: bool, per_batch: bool) {
    let system: Vec<MultivariatePolynomial<N, F>> = polynomials(record);
    let options = (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
        options.reduction = F4Reduction {
            reducer_cache: CacheMode::Count,
            ..F4Reduction::conventional()
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::default()
        };
    });
    let mut census = Census::<N> {
        model: model.then(Model::default),
        ..Census::default()
    };
    let started = Instant::now();
    let (basis, statistics) = f4_observed(&system, ORDER, &options, &mut census).expect("exact F4");
    let wall = started.elapsed();
    let mut total = Batch::default();
    for (i, b) in census.batches.iter().enumerate() {
        if per_batch {
            println!("{}", b.json(i).to_json().replace('\n', ""));
        }
        total.pairs += b.pairs;
        total.columns += b.columns;
        total.columns_adjacent += b.columns_adjacent;
        total.pair_rows.merge(&b.pair_rows);
        total.reducers.merge(&b.reducers);
        total.adjacent.merge(&b.adjacent);
        total.adjacent_reducer.merge(&b.adjacent_reducer);
        total.earlier_reducer.merge(&b.earlier_reducer);
        total.earlier_any.merge(&b.earlier_any);
        total.pair_adjacent.merge(&b.pair_adjacent);
        total.build += b.build;
        total.reuse += b.reuse;
    }
    // The census keys rows exactly as the run's own counter does.
    assert_eq!(total.reducers.rows, statistics.reducer_rows as u64);
    assert_eq!(
        total.earlier_reducer.rows,
        statistics.reducer_rows_reused as u64
    );
    let peak_buffer = census.batches.iter().map(|b| b.buffer_entries).max();
    let table = census.batches.last().map_or(0, |b| b.table_monomials);
    let all_terms = total.reducers.terms + total.pair_rows.terms;
    let reused_terms = total.adjacent.terms;
    // Batches holding at least 100 reducer rows, which carry the cost.
    let large: Vec<Batch> = census
        .batches
        .iter()
        .filter(|b| b.reducers.rows >= 100)
        .cloned()
        .collect();
    let large_reducers: u64 = large.iter().map(|b| b.reducers.rows).sum();
    let large_adjacent: u64 = large.iter().map(|b| b.adjacent.rows).sum();
    let mut elements: Vec<String> = basis.iter().map(|p| format!("{p:?}")).collect();
    elements.sort();
    let symbolic = statistics.stages.symbolic;
    let saved = total.build.saturating_sub(total.reuse);
    let line = Json::object([
        ("id", Json::string(&record.id)),
        ("input_digest", Json::string(&record.digest)),
        ("basis_elements", Json::size(basis.len())),
        (
            "basis_debug_sha256",
            Json::string(sha256_hex(elements.join("\n").as_bytes())),
        ),
        ("batches", Json::size(census.batches.len())),
        ("pairs", Json::size(total.pairs)),
        ("columns", Json::size(total.columns)),
        ("columns_adjacent", Json::size(total.columns_adjacent)),
        ("pair_rows", total.pair_rows.json()),
        ("reducers", total.reducers.json()),
        ("adjacent", total.adjacent.json()),
        ("adjacent_reducer", total.adjacent_reducer.json()),
        ("earlier_reducer", total.earlier_reducer.json()),
        ("earlier_any", total.earlier_any.json()),
        ("pair_adjacent", total.pair_adjacent.json()),
        (
            "adjacent_row_share",
            share(total.adjacent.rows, total.reducers.rows),
        ),
        (
            "adjacent_term_share_of_reducers",
            share(total.adjacent.terms, total.reducers.terms),
        ),
        (
            "adjacent_term_share_of_all_rows",
            share(reused_terms, all_terms),
        ),
        (
            "earlier_reducer_row_share",
            share(total.earlier_reducer.rows, total.reducers.rows),
        ),
        (
            "median_batch_adjacent_row_share",
            median_share(&census.batches, |b| b.adjacent.rows, |b| b.reducers.rows),
        ),
        ("large_batches", Json::size(large.len())),
        (
            "large_batch_adjacent_row_share",
            share(large_adjacent, large_reducers),
        ),
        (
            "median_large_batch_adjacent_row_share",
            median_share(&large, |b| b.adjacent.rows, |b| b.reducers.rows),
        ),
        (
            "peak_buffer_entries",
            peak_buffer.map_or(Json::Null, Json::int),
        ),
        (
            "max_live_nonzeros",
            Json::size(statistics.max_live_nonzeros),
        ),
        ("bytes_per_entry", Json::size(statistics.bytes_per_entry)),
        ("model_table_monomials", Json::size(table)),
        ("model_build_ns", Json::nanos(total.build)),
        ("model_reuse_ns", Json::nanos(total.reuse)),
        ("symbolic_ns", Json::nanos(symbolic)),
        (
            "construction_ns",
            Json::nanos(statistics.stages.construction),
        ),
        ("elimination_ns", Json::nanos(statistics.stages.elimination)),
        ("f4_total_ns", Json::nanos(statistics.total)),
        ("wall_ns", Json::nanos(wall)),
        (
            "model_saving_share_of_symbolic",
            Json::string(format!(
                "{:.3}",
                saved.as_secs_f64() / symbolic.as_secs_f64().max(1e-9)
            )),
        ),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| {
        args.iter()
            .skip_while(|a| *a != flag)
            .nth(1)
            .unwrap_or_else(|| panic!("{flag} is required"))
            .clone()
    };
    let model = args.iter().any(|a| a == "--model");
    let per_batch = args.iter().any(|a| a == "--batches");
    let catalog = std::fs::read_to_string(value("--catalog")).expect("readable catalog");
    let record = find_record(&catalog, &value("--id"));
    match (record.characteristic.as_str(), record.variables.len()) {
        ("2147483647", 11) => run::<11, Zp2147483647>(&record, model, per_batch),
        ("2147483647", 12) => run::<12, Zp2147483647>(&record, model, per_batch),
        ("18446744069414584321", 11) => run::<11, Goldilocks>(&record, model, per_batch),
        ("18446744069414584321", 12) => run::<12, Goldilocks>(&record, model, per_batch),
        ("18446744073709551557", 11) => {
            run::<11, Zp18446744073709551557>(&record, model, per_batch)
        }
        ("18446744073709551557", 12) => {
            run::<12, Zp18446744073709551557>(&record, model, per_batch)
        }
        (p, n) => panic!("no instantiation for p = {p} with {n} variables"),
    }
}
