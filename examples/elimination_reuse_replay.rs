//! #2149 and #2150: what a batch's elimination repeats, and what removing it would cost.
//!
//! cargo run --release --example elimination_reuse_replay -- \
//!     (--catalog FILE --id ID | --mq N | --mq-sig N | --mq-full N [--sig] | --bilinear XxY) [--plain]
//!     [--field m31|goldilocks] [--max-batches K] [--batches]
//!
//! `--catalog` reads a Goldilocks `corpus-instance-v1` record (the frozen permutation catalog of
//! `research/1442-campaign/catalog/`) and runs conventional F4 as #2146's `pivot_dependency_map` does; `--mq N` is planted
//! dense MQ-N with 2N equations at Goldilocks (`dense_mq_instance`, seed N), also conventional;
//! `--bilinear XxY` is the seeded affine bilinear system of #1034 (seed 1, X + Y equations) at
//! BabyBear, and `--mq-sig N` planted dense MQ-N at 2^31 - 1, under the signature engine at one
//! worker, every claim kernel captured as #1952 does. `--plain` runs the same engine and options
//! with no observer, for the call's own clocks. `--field` swaps the field of `--mq` (to m31) or of
//! `--mq-sig` (to goldilocks, which the capture does not support: use it with `--plain`), at 14 and
//! 16 variables, so both engines can be timed on one field. `--mq-full N` is M43's frontier dense
//! MQ family, `mq-full-N-s0` (N equations in N variables, full support), under conventional F4 at
//! Goldilocks or, with `--sig`, under the signature engine at 2^31 - 1.
//!
//! Each batch is split into the reducer block `[A B]` (rows with distinct monic leads, `A` on the
//! reducer-led columns) and the lower rows `[C D]`. Every arm below must reproduce the reference
//! rows exactly before anything is printed, and the counts are deterministic:
//!
//! - **forward** (conventional only): the shipped head reduction in row order, then the reduction
//!   of every lower pivot row's tail (`canonical`, as #2146);
//! - **sweep**: every lower row cleared of every admissible reducer-led column independently
//!   (#2146's Faugère–Lachartre sweep; under signatures only reducers of smaller signature apply),
//!   then, conventional only, the swept rows' echelon and canonical tails, asserted equal to the
//!   forward arm's;
//! - **blocked** (#2149, conventional only): `X = C A⁻¹` by a triangular solve on the reducer-led
//!   columns, then `S = D − X B`, asserted equal to the sweep row by row; fill, tile occupancy and
//!   the column-panel rank profile of `S`;
//! - **interreduced ≥ k** (#2150, delayed reduction inside the batch): reducers applied at least
//!   `k` times are tail-reduced first (under signatures only by reducers of smaller signature), the
//!   sweep is repeated and asserted equal, and the tail reduction is charged as upkeep;
//! - **store** (#2150, reuse across batches): every applied reducer is kept tail-reduced under a
//!   run-wide key, once; a later batch serves a hit only if, after re-reducing against the current
//!   block, it equals that batch's own tail-reduced row. A stored row with a monomial outside the
//!   batch, or that re-reduces to a different row, is an invalidation: its rework is discarded and
//!   the row is replaced. The bound arm serves every hit reduced for free.
//!
//! Products are coefficient multiply-accumulates, a pivot's lead included, as #2146 counts them.
//! Times are development figures.
use std::{
    collections::{HashMap, HashSet},
    time::{Duration, Instant},
};
use zeebra::{
    fields::{BabyBear, PrimeFieldElement64, Zp2147483647},
    grobner::{
        benchmark_systems::{bilinear, BilinearSpec},
        external::corpus::dense_mq_instance,
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis},
        f4_observed,
        pairs::CriticalPair,
        sig_f4_observed,
        signature_capture::{CaptureSink, Snapshot},
        BatchObserver, F4Diagnostics, F4Limits, F4Options, F4Parallel, F4Reduction,
        ParallelForward, ParallelSymbolic, SigF4Options, SignatureBatch, SignatureBatchObserver,
    },
    linalg::sparse::SparseRow,
    util::Json,
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const NONE: usize = usize::MAX;
/// Use thresholds of the interreduced arms.
const THRESHOLDS: [u32; 4] = [1, 4, 16, 64];
/// Tile edge for the blocked arm's dense-equivalent count.
const TILE: usize = 64;
/// `--plain`: run the signature engine with the same options and no capture, for its stage clocks.
static PLAIN: std::sync::OnceLock<bool> = std::sync::OnceLock::new();

/// What a set of row reductions cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Count {
    products: u64,
    /// Reducer applications.
    hits: u64,
    /// Applications at a column the row held before any reduction.
    primary_hits: u64,
    /// Products of applications at a column only fill reached: what tail chains cost.
    secondary_products: u64,
    /// Nonzeros at a reducer-led column whose reducer the row may not use (signatures only).
    blocked: u64,
}

impl Count {
    fn add(&mut self, other: Count) {
        self.products += other.products;
        self.hits += other.hits;
        self.primary_hits += other.primary_hits;
        self.secondary_products += other.secondary_products;
        self.blocked += other.blocked;
    }
}

/// One batch, reducers first. `rank` orders signatures (reducers, then lower rows); a reducer
/// applies to a row only at a smaller rank. Conventional batches have no ranks.
struct Batch<F: FiniteField> {
    columns: usize,
    reducers: Vec<SparseRow<F>>,
    lower: Vec<SparseRow<F>>,
    reducer_rank: Option<Vec<u64>>,
    lower_rank: Option<Vec<u64>>,
    /// Run-wide id of each reducer's origin.
    keys: Vec<u32>,
    /// Run-wide id of each column's monomial.
    column_ids: Vec<u32>,
}

impl<F: FiniteField> Batch<F> {
    fn owner(&self) -> Vec<usize> {
        let mut owner = vec![NONE; self.columns];
        for (index, row) in self.reducers.iter().enumerate() {
            let lead = row.leading_column().expect("a reducer is nonzero");
            assert_eq!(owner[lead], NONE, "two reducers lead {lead}");
            assert!(row.leading_coefficient().unwrap() == F::one(), "monic");
            owner[lead] = index;
        }
        owner
    }
}

/// Scratch for one dense working row.
struct Cells<F: FiniteField> {
    value: Vec<F>,
    original: Vec<bool>,
}

impl<F: FiniteField> Cells<F> {
    fn new(columns: usize) -> Self {
        Self {
            value: vec![F::zero(); columns],
            original: vec![false; columns],
        }
    }
}

/// `row` with every column from `from` on that an admissible reducer leads cleared, in column
/// order. `admit(r)` says whether reducer `r` may apply; `uses[r]` counts its applications.
#[allow(clippy::too_many_arguments, clippy::needless_range_loop)]
fn sweep_row<F: FiniteField>(
    row: &SparseRow<F>,
    from: usize,
    reducers: &[SparseRow<F>],
    owner: &[usize],
    admit: &dyn Fn(usize) -> bool,
    cells: &mut Cells<F>,
    count: &mut Count,
    mut uses: Option<&mut [u32]>,
) -> SparseRow<F> {
    let columns = owner.len();
    let mut head: Vec<(usize, F)> = Vec::new();
    for &(column, value) in row.entries() {
        if column < from {
            head.push((column, value));
        } else {
            cells.value[column] = value;
            cells.original[column] = true;
        }
    }
    for column in from..columns {
        let factor = cells.value[column];
        if factor.is_zero() {
            continue;
        }
        let pivot = owner[column];
        if pivot == NONE {
            continue;
        }
        if !admit(pivot) {
            count.blocked += 1;
            continue;
        }
        let products = reducers[pivot].nonzeros() as u64;
        for &(c, v) in reducers[pivot].entries() {
            cells.value[c] -= factor * v;
        }
        count.products += products;
        count.hits += 1;
        if cells.original[column] {
            count.primary_hits += 1;
        } else {
            count.secondary_products += products;
        }
        if let Some(uses) = uses.as_deref_mut() {
            uses[pivot] += 1;
        }
    }
    let first = row.leading_column().unwrap_or(columns).max(from);
    for column in first..columns {
        cells.original[column] = false;
        let cell = &mut cells.value[column];
        if !cell.is_zero() {
            head.push((column, *cell));
            *cell = F::zero();
        }
    }
    SparseRow::new(&head)
}

/// Every lower row swept against `reducers` (the batch's, or a tail-reduced copy).
fn sweep_all<F: FiniteField>(
    batch: &Batch<F>,
    reducers: &[SparseRow<F>],
    owner: &[usize],
    uses: Option<&mut [u32]>,
) -> (Vec<SparseRow<F>>, Count, Duration) {
    let mut cells = Cells::new(batch.columns);
    let mut count = Count::default();
    let mut uses = uses;
    let clock = Instant::now();
    let rows = batch
        .lower
        .iter()
        .enumerate()
        .map(|(index, row)| {
            let rank = batch.lower_rank.as_ref().map(|r| r[index]);
            let admit = |r: usize| match (rank, &batch.reducer_rank) {
                (Some(t), Some(ranks)) => ranks[r] < t,
                _ => true,
            };
            let from = row.leading_column().unwrap_or(batch.columns);
            sweep_row(
                row,
                from,
                reducers,
                owner,
                &admit,
                &mut cells,
                &mut count,
                uses.as_deref_mut(),
            )
        })
        .collect();
    (rows, count, clock.elapsed())
}

/// The reducers with `chosen` ones tail-reduced, rightmost lead first, each only by reducers of
/// smaller rank under signatures. Returns the block, the upkeep and each row's own upkeep.
fn tail_reduce<F: FiniteField>(
    batch: &Batch<F>,
    owner: &[usize],
    chosen: &[bool],
) -> (Vec<SparseRow<F>>, Count, Vec<u64>) {
    let mut reduced = batch.reducers.clone();
    let mut order: Vec<usize> = (0..reduced.len()).filter(|&r| chosen[r]).collect();
    order.sort_by_key(|&r| std::cmp::Reverse(reduced[r].leading_column()));
    let mut cells = Cells::new(batch.columns);
    let mut upkeep = Count::default();
    let mut cost = vec![0; reduced.len()];
    for r in order {
        let row = std::mem::take(&mut reduced[r]);
        let lead = row.leading_column().unwrap();
        let own = batch.reducer_rank.as_ref().map(|ranks| ranks[r]);
        let admit = |p: usize| match (own, &batch.reducer_rank) {
            (Some(mine), Some(ranks)) => ranks[p] < mine,
            _ => true,
        };
        let mut count = Count::default();
        reduced[r] = sweep_row(
            &row,
            lead + 1,
            &reduced,
            owner,
            &admit,
            &mut cells,
            &mut count,
            None,
        );
        cost[r] = count.products;
        upkeep.add(count);
    }
    (reduced, upkeep, cost)
}

fn nonzeros<F: FiniteField>(rows: &[SparseRow<F>]) -> u64 {
    rows.iter().map(|r| r.nonzeros() as u64).sum()
}

/// Head reduction in row order, as `eliminate_rows` does: each row is reduced until its lead has
/// no pivot, then becomes one. Rows `[..split]` are the reducers.
fn forward<F: FiniteField>(
    rows: &mut [SparseRow<F>],
    split: usize,
    columns: usize,
) -> (u64, Vec<usize>) {
    let mut owner = vec![NONE; columns];
    for (index, row) in rows.iter().enumerate().take(split) {
        owner[row.leading_column().unwrap()] = index;
    }
    let mut cells: Vec<F> = vec![F::zero(); columns];
    let mut products = 0;
    let mut pivots = Vec::new();
    for index in split..rows.len() {
        let row = std::mem::take(&mut rows[index]);
        let Some(first) = row.leading_column() else {
            continue;
        };
        for &(c, v) in row.entries() {
            cells[c] = v;
        }
        let mut lead = None;
        for column in first..columns {
            let factor = cells[column];
            if factor.is_zero() {
                continue;
            }
            match owner[column] {
                NONE => {
                    lead = Some(column);
                    break;
                }
                pivot => {
                    for &(c, v) in rows[pivot].entries() {
                        cells[c] -= factor * v;
                    }
                    products += rows[pivot].nonzeros() as u64;
                }
            }
        }
        let mut entries = Vec::new();
        if let Some(lead) = lead {
            let inverse = cells[lead].inverse();
            for (column, cell) in cells.iter_mut().enumerate().skip(lead) {
                if !cell.is_zero() {
                    entries.push((column, *cell * inverse));
                    *cell = F::zero();
                }
            }
            owner[lead] = index;
            pivots.push(lead);
        }
        rows[index] = SparseRow::new(&entries);
    }
    (products, pivots)
}

/// The lower block's reduced rows keyed by lead (#2146's `canonical`): each lower pivot row cleared
/// of every other pivot column. Unique for the row space. Also the products it costs.
fn canonical<F: FiniteField>(
    rows: &[SparseRow<F>],
    split: usize,
    columns: usize,
) -> (Vec<SparseRow<F>>, u64) {
    let mut pivot_of: Vec<Option<usize>> = vec![None; columns];
    for (index, row) in rows.iter().enumerate() {
        if let Some(column) = row.leading_column() {
            assert!(
                pivot_of[column].replace(index).is_none(),
                "two rows lead {column}"
            );
        }
    }
    let mut reduced: Vec<SparseRow<F>> = rows.to_vec();
    let mut lower: Vec<usize> = (split..rows.len())
        .filter(|&i| !rows[i].is_zero())
        .collect();
    lower.sort_by_key(|&i| std::cmp::Reverse(rows[i].leading_column()));
    let mut cells: Vec<F> = vec![F::zero(); columns];
    let mut products = 0;
    for index in lower {
        let lead = reduced[index].leading_column().unwrap();
        let inverse = reduced[index].leading_coefficient().unwrap().inverse();
        for &(column, value) in reduced[index].entries() {
            cells[column] = value * inverse;
        }
        for column in lead + 1..columns {
            let factor = cells[column];
            if factor.is_zero() {
                continue;
            }
            if let Some(pivot) = pivot_of[column] {
                for &(c, v) in reduced[pivot].entries() {
                    cells[c] -= factor * v;
                }
                products += reduced[pivot].nonzeros() as u64;
            }
        }
        let mut entries = Vec::new();
        for (column, cell) in cells.iter_mut().enumerate().skip(lead) {
            if !cell.is_zero() {
                entries.push((column, *cell));
                *cell = F::zero();
            }
        }
        reduced[index] = SparseRow::new(&entries);
    }
    let mut out: Vec<SparseRow<F>> = reduced
        .drain(split..)
        .filter(|row| !row.is_zero())
        .collect();
    out.sort_by_key(SparseRow::leading_column);
    (out, products)
}

/// The blocked arm's counts.
#[derive(Debug, Default)]
struct Blocked {
    solve_products: u64,
    product_products: u64,
    c_nonzeros: u64,
    x_nonzeros: u64,
    d_nonzeros: u64,
    s_nonzeros: u64,
    a_nonzeros: u64,
    b_nonzeros: u64,
    /// `X B` with every occupied 64 × 64 tile of `X` and `B` stored dense.
    dense_tile_products: u64,
    x_tiles: u64,
    b_tiles: u64,
    solve_time: Duration,
    product_time: Duration,
}

/// A row's entries on the reducer-led columns, and on the rest.
type Parts<F> = (Vec<(usize, F)>, Vec<(usize, F)>);

/// `X = C A⁻¹` by a row triangular solve on the reducer-led columns, then `S = D − X B`, asserted
/// equal to `swept` row by row. Conventional batches only.
fn blocked<F: FiniteField>(batch: &Batch<F>, owner: &[usize], swept: &[SparseRow<F>]) -> Blocked {
    let columns = batch.columns;
    let led: Vec<bool> = owner.iter().map(|&o| o != NONE).collect();
    let mut position = vec![0usize; columns];
    let (mut p, mut n) = (0, 0);
    for column in 0..columns {
        if led[column] {
            position[column] = p;
            p += 1;
        } else {
            position[column] = n;
            n += 1;
        }
    }
    let split_row =
        |row: &SparseRow<F>| -> Parts<F> { row.entries().iter().partition(|&&(c, _)| led[c]) };
    let parts: Vec<Parts<F>> = batch.reducers.iter().map(split_row).collect();
    let mut out = Blocked {
        a_nonzeros: parts.iter().map(|(a, _)| a.len() as u64).sum(),
        b_nonzeros: parts.iter().map(|(_, b)| b.len() as u64).sum(),
        ..Blocked::default()
    };
    let mut b_tiles: HashMap<usize, HashSet<usize>> = HashMap::new();
    for (r, (_, b)) in parts.iter().enumerate() {
        let k = position[batch.reducers[r].leading_column().unwrap()] / TILE;
        for &(c, _) in b {
            b_tiles.entry(k).or_default().insert(position[c] / TILE);
        }
    }
    let mut x_tiles: HashMap<usize, HashSet<usize>> = HashMap::new();
    let mut cells: Vec<F> = vec![F::zero(); columns];
    let mut xs: Vec<Vec<(usize, F)>> = Vec::with_capacity(batch.lower.len());
    let clock = Instant::now();
    for (index, row) in batch.lower.iter().enumerate() {
        let (c, d) = split_row(row);
        out.c_nonzeros += c.len() as u64;
        out.d_nonzeros += d.len() as u64;
        for &(column, value) in &c {
            cells[column] = value;
        }
        let mut x = Vec::new();
        let first = c.first().map_or(columns, |&(column, _)| column);
        for column in first..columns {
            if !led[column] {
                continue;
            }
            let factor = cells[column];
            if factor.is_zero() {
                continue;
            }
            cells[column] = F::zero();
            let r = owner[column];
            for &(cc, v) in &parts[r].0[1..] {
                cells[cc] -= factor * v;
            }
            out.solve_products += parts[r].0.len() as u64;
            x.push((r, factor));
            x_tiles
                .entry(position[column] / TILE)
                .or_default()
                .insert(index / TILE);
        }
        out.x_nonzeros += x.len() as u64;
        xs.push(x);
    }
    out.solve_time = clock.elapsed();
    let clock = Instant::now();
    let mut results = Vec::with_capacity(batch.lower.len());
    for (row, x) in batch.lower.iter().zip(&xs) {
        let (_, d) = split_row(row);
        for &(column, value) in &d {
            cells[column] = value;
        }
        for &(r, factor) in x {
            for &(c, v) in &parts[r].1 {
                cells[c] -= factor * v;
            }
            out.product_products += parts[r].1.len() as u64;
        }
        let mut entries = Vec::new();
        for (column, cell) in cells.iter_mut().enumerate() {
            if !cell.is_zero() {
                entries.push((column, *cell));
                *cell = F::zero();
            }
        }
        results.push(SparseRow::new(&entries));
    }
    out.product_time = clock.elapsed();
    assert_eq!(results, swept, "the blocked Schur complement differs");
    out.s_nonzeros = nonzeros(&results);
    for (k, rows) in &x_tiles {
        let b = b_tiles.get(k).map_or(0, HashSet::len) as u64;
        out.dense_tile_products += rows.len() as u64 * b * (TILE * TILE * TILE) as u64;
    }
    out.x_tiles = x_tiles.values().map(|s| s.len() as u64).sum();
    out.b_tiles = b_tiles.values().map(|s| s.len() as u64).sum();
    out
}

/// The column-panel rank profile of `S`'s echelon: panels holding an entry, and those whose new
/// pivots fall short of both their occupied columns and the rows still unpivoted.
fn panel_profile<F: FiniteField>(
    swept: &[SparseRow<F>],
    pivots: &[usize],
    led: &[bool],
) -> (u64, u64) {
    let columns = led.len();
    let mut position = vec![0usize; columns];
    let mut n = 0;
    for column in 0..columns {
        if !led[column] {
            position[column] = n;
            n += 1;
        }
    }
    let panels = n.div_ceil(TILE);
    let mut occupied = vec![HashSet::new(); panels];
    for row in swept {
        for &(c, _) in row.entries() {
            occupied[position[c] / TILE].insert(c);
        }
    }
    let mut found = vec![0usize; panels];
    for &p in pivots {
        found[position[p] / TILE] += 1;
    }
    let mut remaining = swept.iter().filter(|r| !r.is_zero()).count();
    let (mut nonempty, mut singular) = (0, 0);
    for panel in 0..panels {
        if occupied[panel].is_empty() {
            continue;
        }
        nonempty += 1;
        if found[panel] < occupied[panel].len().min(remaining) {
            singular += 1;
        }
        remaining -= found[panel];
    }
    (nonempty, singular)
}

/// A stored tail-reduced row: run-wide monomial ids and coefficients.
type Stored<F> = Vec<(u32, F)>;

/// The never-evicting store of tail-reduced reducer rows, and its ledger.
struct Store<F: FiniteField> {
    rows: HashMap<u32, Stored<F>>,
    entries: u64,
    peak_entries: u64,
    /// Products spent tail-reducing rows when they were stored.
    upkeep: u64,
    /// Upkeep of rows that were later served.
    upkeep_served: HashSet<u32>,
    upkeep_of: HashMap<u32, u64>,
}

impl<F: FiniteField> Store<F> {
    fn new() -> Self {
        Self {
            rows: HashMap::new(),
            entries: 0,
            peak_entries: 0,
            upkeep: 0,
            upkeep_served: HashSet::new(),
            upkeep_of: HashMap::new(),
        }
    }

    fn put(&mut self, key: u32, row: Stored<F>, cost: u64) {
        self.entries += row.len() as u64;
        if let Some(old) = self.rows.insert(key, row) {
            self.entries -= old.len() as u64;
        }
        self.peak_entries = self.peak_entries.max(self.entries);
        self.upkeep += cost;
        *self.upkeep_of.entry(key).or_default() += cost;
    }
}

/// Per-batch results of the reuse arms.
#[derive(Debug, Default, Clone)]
struct Reuse {
    used: u64,
    hits: u64,
    exact: u64,
    reworked: u64,
    outside: u64,
    divergent: u64,
    rework: u64,
    discarded_rework: u64,
    served_sweep: u64,
    bound_sweep: u64,
    stored_upkeep: u64,
}

/// All arms on one batch; `analysis` accumulates them.
#[derive(Debug, Default, Clone)]
struct Analysis {
    batches: u64,
    rows: u64,
    columns: u64,
    reducers: u64,
    lower: u64,
    reducer_nonzeros: u64,
    lower_nonzeros: u64,
    forward_products: u64,
    forward_backward: u64,
    sweep: Count,
    sweep_ms: f64,
    echelon_products: u64,
    sweep_backward: u64,
    rank: u64,
    zero_rows: u64,
    solve_products: u64,
    product_products: u64,
    c_nonzeros: u64,
    x_nonzeros: u64,
    d_nonzeros: u64,
    s_nonzeros: u64,
    a_nonzeros: u64,
    b_nonzeros: u64,
    dense_tile_products: u64,
    x_tiles: u64,
    b_tiles: u64,
    solve_ms: f64,
    product_ms: f64,
    panels: u64,
    singular_panels: u64,
    /// Per threshold: sweep products after, upkeep, reducer nonzeros after, reduced rows, and the
    /// sweep's and the upkeep's clocks.
    interreduced: [(u64, u64, u64, u64, f64, f64); THRESHOLDS.len()],
    reuse: Reuse,
    /// Signature batches: the claim kernel's own products and clock.
    kernel_products: u64,
    kernel_ms: f64,
    blocked_rows: u64,
}

impl Analysis {
    fn add(&mut self, b: &Analysis) {
        macro_rules! sum {
            ($($f:ident),*) => { $( self.$f += b.$f; )* };
        }
        sum!(
            batches,
            rows,
            reducers,
            lower,
            reducer_nonzeros,
            lower_nonzeros,
            forward_products,
            forward_backward,
            sweep_ms,
            echelon_products,
            sweep_backward,
            rank,
            zero_rows,
            solve_products,
            product_products,
            c_nonzeros,
            x_nonzeros,
            d_nonzeros,
            s_nonzeros,
            a_nonzeros,
            b_nonzeros,
            dense_tile_products,
            x_tiles,
            b_tiles,
            solve_ms,
            product_ms,
            panels,
            singular_panels,
            kernel_products,
            kernel_ms,
            blocked_rows
        );
        self.columns = self.columns.max(b.columns);
        self.sweep.add(b.sweep);
        for (mine, theirs) in self.interreduced.iter_mut().zip(&b.interreduced) {
            mine.0 += theirs.0;
            mine.1 += theirs.1;
            mine.2 += theirs.2;
            mine.3 += theirs.3;
            mine.4 += theirs.4;
            mine.5 += theirs.5;
        }
        let (r, s) = (&mut self.reuse, &b.reuse);
        r.used += s.used;
        r.hits += s.hits;
        r.exact += s.exact;
        r.reworked += s.reworked;
        r.outside += s.outside;
        r.divergent += s.divergent;
        r.rework += s.rework;
        r.discarded_rework += s.discarded_rework;
        r.served_sweep += s.served_sweep;
        r.bound_sweep += s.bound_sweep;
        r.stored_upkeep += s.stored_upkeep;
    }

    fn json(&self, store: Option<&Store<impl FiniteField>>, cell: usize) -> Json {
        let u = |x: u64| Json::int(x);
        let f = |x: f64| Json::int((x * 1000.0).round() as i128);
        let interreduced = THRESHOLDS
            .iter()
            .zip(&self.interreduced)
            .map(|(&k, &(sweep, upkeep, nnz, rows, sweep_ms, upkeep_ms))| {
                Json::object([
                    ("min_uses", u(u64::from(k))),
                    ("reduced_rows", u(rows)),
                    ("sweep_products", u(sweep)),
                    ("upkeep_products", u(upkeep)),
                    ("reducer_nonzeros_after", u(nnz)),
                    ("sweep_us", f(sweep_ms)),
                    ("upkeep_us", f(upkeep_ms)),
                ])
            })
            .collect();
        let r = &self.reuse;
        let mut reuse = vec![
            ("used", u(r.used)),
            ("hits", u(r.hits)),
            ("exact", u(r.exact)),
            ("reworked", u(r.reworked)),
            ("outside", u(r.outside)),
            ("divergent", u(r.divergent)),
            ("rework_products", u(r.rework)),
            ("discarded_rework_products", u(r.discarded_rework)),
            ("served_sweep_products", u(r.served_sweep)),
            ("bound_sweep_products", u(r.bound_sweep)),
            ("stored_upkeep_products", u(r.stored_upkeep)),
        ];
        if let Some(store) = store {
            let served: u64 = store
                .upkeep_served
                .iter()
                .map(|k| store.upkeep_of.get(k).copied().unwrap_or(0))
                .sum();
            reuse.extend([
                ("store_keys", u(store.rows.len() as u64)),
                ("store_peak_entries", u(store.peak_entries)),
                (
                    "store_peak_bytes",
                    u(store.peak_entries * (4 + cell as u64)),
                ),
                ("upkeep_products", u(store.upkeep)),
                ("upkeep_of_served_products", u(served)),
            ]);
        }
        Json::object([
            ("batches", u(self.batches)),
            ("rows", u(self.rows)),
            ("max_columns", u(self.columns)),
            ("reducers", u(self.reducers)),
            ("lower", u(self.lower)),
            ("reducer_nonzeros", u(self.reducer_nonzeros)),
            ("lower_nonzeros", u(self.lower_nonzeros)),
            ("forward_products", u(self.forward_products)),
            ("forward_backward_products", u(self.forward_backward)),
            ("sweep_products", u(self.sweep.products)),
            ("sweep_hits", u(self.sweep.hits)),
            ("sweep_primary_hits", u(self.sweep.primary_hits)),
            ("sweep_secondary_products", u(self.sweep.secondary_products)),
            ("blocked_incidences", u(self.sweep.blocked)),
            ("rows_with_blocked", u(self.blocked_rows)),
            ("sweep_us", f(self.sweep_ms)),
            ("echelon_products", u(self.echelon_products)),
            ("sweep_backward_products", u(self.sweep_backward)),
            ("new_pivots", u(self.rank)),
            ("zero_rows", u(self.zero_rows)),
            (
                "blocked",
                Json::object([
                    ("solve_products", u(self.solve_products)),
                    ("product_products", u(self.product_products)),
                    ("c_nonzeros", u(self.c_nonzeros)),
                    ("x_nonzeros", u(self.x_nonzeros)),
                    ("d_nonzeros", u(self.d_nonzeros)),
                    ("s_nonzeros", u(self.s_nonzeros)),
                    ("a_nonzeros", u(self.a_nonzeros)),
                    ("b_nonzeros", u(self.b_nonzeros)),
                    ("x_bytes", u(self.x_nonzeros * (4 + cell as u64))),
                    ("dense_tile_products", u(self.dense_tile_products)),
                    ("x_tiles", u(self.x_tiles)),
                    ("b_tiles", u(self.b_tiles)),
                    ("solve_us", f(self.solve_ms)),
                    ("product_us", f(self.product_ms)),
                    ("panels", u(self.panels)),
                    ("singular_panels", u(self.singular_panels)),
                ]),
            ),
            ("interreduced", Json::Array(interreduced)),
            ("reuse", Json::object(reuse)),
            ("kernel_products", u(self.kernel_products)),
            ("kernel_us", f(self.kernel_ms)),
        ])
    }
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1000.0
}

/// The store arms on one batch, given its tail-reduced rows (every applied reducer reduced).
fn reuse<F: FiniteField>(
    batch: &Batch<F>,
    owner: &[usize],
    uses: &[u32],
    reduced: &[SparseRow<F>],
    cost: &[u64],
    store: &mut Store<F>,
    swept: &[SparseRow<F>],
) -> Reuse {
    let mut out = Reuse::default();
    let column_of: HashMap<u32, usize> = batch
        .column_ids
        .iter()
        .enumerate()
        .map(|(c, &id)| (id, c))
        .collect();
    let mut bound = batch.reducers.clone();
    let mut served = batch.reducers.clone();
    let mut cells = Cells::new(batch.columns);
    for r in 0..batch.reducers.len() {
        if uses[r] == 0 {
            continue;
        }
        out.used += 1;
        let key = batch.keys[r];
        let Some(stored) = store.rows.get(&key) else {
            continue;
        };
        out.hits += 1;
        bound[r] = reduced[r].clone();
        let mapped: Option<Vec<(usize, F)>> = stored
            .iter()
            .map(|&(id, v)| column_of.get(&id).map(|&c| (c, v)))
            .collect();
        let Some(mut mapped) = mapped else {
            out.outside += 1;
            continue;
        };
        mapped.sort_by_key(|&(c, _)| c);
        let row = SparseRow::new(&mapped);
        if row == reduced[r] {
            out.exact += 1;
            served[r] = row;
            store.upkeep_served.insert(key);
            continue;
        }
        let lead = row.leading_column().unwrap();
        let own = batch.reducer_rank.as_ref().map(|ranks| ranks[r]);
        let admit = |p: usize| match (own, &batch.reducer_rank) {
            (Some(mine), Some(ranks)) => ranks[p] < mine,
            _ => true,
        };
        let mut count = Count::default();
        let again = sweep_row(
            &row,
            lead + 1,
            &batch.reducers,
            owner,
            &admit,
            &mut cells,
            &mut count,
            None,
        );
        out.rework += count.products;
        if again == reduced[r] {
            out.reworked += 1;
            served[r] = again;
            store.upkeep_served.insert(key);
        } else {
            out.divergent += 1;
            out.discarded_rework += count.products;
        }
    }
    let (rows, count, _) = sweep_all(batch, &bound, owner, None);
    assert_eq!(rows, swept, "the bound store arm differs");
    out.bound_sweep = count.products;
    let (rows, count, _) = sweep_all(batch, &served, owner, None);
    assert_eq!(rows, swept, "the served store arm differs");
    out.served_sweep = count.products;
    // Store every applied row not served as it stands: misses and invalidations.
    for r in 0..batch.reducers.len() {
        if uses[r] == 0 {
            continue;
        }
        let key = batch.keys[r];
        let fresh = served[r] == reduced[r] && store.rows.contains_key(&key);
        if fresh {
            continue;
        }
        let row: Stored<F> = reduced[r]
            .entries()
            .iter()
            .map(|&(c, v)| (batch.column_ids[c], v))
            .collect();
        out.stored_upkeep += cost[r];
        store.put(key, row, cost[r]);
    }
    out
}

/// Every arm on one batch.
fn analyse<F: FiniteField>(batch: &Batch<F>, conventional: bool, store: &mut Store<F>) -> Analysis {
    let owner = batch.owner();
    let mut a = Analysis {
        batches: 1,
        rows: (batch.reducers.len() + batch.lower.len()) as u64,
        columns: batch.columns as u64,
        reducers: batch.reducers.len() as u64,
        lower: batch.lower.len() as u64,
        reducer_nonzeros: nonzeros(&batch.reducers),
        lower_nonzeros: nonzeros(&batch.lower),
        ..Analysis::default()
    };
    let mut uses = vec![0u32; batch.reducers.len()];
    let (swept, count, time) = sweep_all(batch, &batch.reducers, &owner, Some(&mut uses));
    a.sweep = count;
    a.sweep_ms = ms(time);
    if let Some(ranks) = &batch.lower_rank {
        // Rows with at least one reducer-led entry their signature forbids, after the sweep.
        let reducer_rank = batch.reducer_rank.as_ref().unwrap();
        a.blocked_rows = swept
            .iter()
            .zip(ranks)
            .filter(|(row, &t)| {
                row.entries()
                    .iter()
                    .any(|&(c, _)| owner[c] != NONE && reducer_rank[owner[c]] >= t)
            })
            .count() as u64;
    }
    if conventional {
        let split = batch.reducers.len();
        let mut rows: Vec<SparseRow<F>> =
            batch.reducers.iter().chain(&batch.lower).cloned().collect();
        let (products, _) = forward(&mut rows, split, batch.columns);
        a.forward_products = products;
        let (forward_reduced, backward) = canonical(&rows, split, batch.columns);
        a.forward_backward = backward;
        let mut rows: Vec<SparseRow<F>> = batch.reducers.iter().chain(&swept).cloned().collect();
        let (products, pivots) = forward(&mut rows, split, batch.columns);
        a.echelon_products = products;
        let (sweep_reduced, backward) = canonical(&rows, split, batch.columns);
        assert_eq!(
            forward_reduced, sweep_reduced,
            "the sweep's reduced rows differ"
        );
        a.sweep_backward = backward;
        a.rank = pivots.len() as u64;
        a.zero_rows = a.lower - a.rank;
        let b = blocked(batch, &owner, &swept);
        assert_eq!(
            b.solve_products + b.product_products,
            a.sweep.products,
            "the blocked arm's products are the sweep's"
        );
        a.solve_products = b.solve_products;
        a.product_products = b.product_products;
        a.c_nonzeros = b.c_nonzeros;
        a.x_nonzeros = b.x_nonzeros;
        a.d_nonzeros = b.d_nonzeros;
        a.s_nonzeros = b.s_nonzeros;
        a.a_nonzeros = b.a_nonzeros;
        a.b_nonzeros = b.b_nonzeros;
        a.dense_tile_products = b.dense_tile_products;
        a.x_tiles = b.x_tiles;
        a.b_tiles = b.b_tiles;
        a.solve_ms = ms(b.solve_time);
        a.product_ms = ms(b.product_time);
        let led: Vec<bool> = owner.iter().map(|&o| o != NONE).collect();
        let (panels, singular) = panel_profile(&swept, &pivots, &led);
        a.panels = panels;
        a.singular_panels = singular;
    }
    let mut full = None;
    for (slot, &k) in THRESHOLDS.iter().enumerate() {
        let chosen: Vec<bool> = uses.iter().map(|&n| n >= k).collect();
        let clock = Instant::now();
        let (reduced, upkeep, cost) = tail_reduce(batch, &owner, &chosen);
        let upkeep_time = clock.elapsed();
        let (rows, count, sweep_time) = sweep_all(batch, &reduced, &owner, None);
        assert_eq!(rows, swept, "interreduced arm k = {k} differs");
        a.interreduced[slot] = (
            count.products,
            upkeep.products,
            nonzeros(&reduced),
            chosen.iter().filter(|&&c| c).count() as u64,
            ms(sweep_time),
            ms(upkeep_time),
        );
        if k == 1 {
            full = Some((reduced, cost));
        }
    }
    let (reduced, cost) = full.expect("threshold 1 is measured");
    a.reuse = reuse(batch, &owner, &uses, &reduced, &cost, store, &swept);
    a
}

/// Run-wide ids for monomials and row origins.
#[derive(Default)]
struct Interner {
    ids: HashMap<Vec<u32>, u32>,
}

impl Interner {
    fn id(&mut self, key: Vec<u32>) -> u32 {
        let next = self.ids.len() as u32;
        *self.ids.entry(key).or_insert(next)
    }
}

/// The census across a run.
struct Census<F: FiniteField> {
    per_batch: bool,
    max_batches: Option<usize>,
    seen: usize,
    total: Analysis,
    store: Store<F>,
    monomials: Interner,
    keys: Interner,
}

impl<F: FiniteField> Census<F> {
    fn new(per_batch: bool, max_batches: Option<usize>) -> Self {
        Self {
            per_batch,
            max_batches,
            seen: 0,
            total: Analysis::default(),
            store: Store::new(),
            monomials: Interner::default(),
            keys: Interner::default(),
        }
    }

    fn record(&mut self, batch: &Batch<F>, conventional: bool, extra: impl FnOnce(&mut Analysis)) {
        let mut a = analyse(batch, conventional, &mut self.store);
        extra(&mut a);
        self.seen += 1;
        if self.per_batch {
            let line = Json::object([
                ("batch", Json::size(self.seen)),
                (
                    "analysis",
                    a.json(None::<&Store<F>>, std::mem::size_of::<F>()),
                ),
            ]);
            println!("{}", line.to_json().replace('\n', ""));
        }
        self.total.add(&a);
    }
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census<F> {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, source: &MacaulayMatrix<N, F>) {
        let mut owned = source.clone();
        let split = owned.partition_reducers_first();
        let rows = owned.matrix().rows();
        let column_ids = owned
            .columns()
            .iter()
            .map(|m| self.monomials.id(m.exponents().to_vec()))
            .collect();
        let keys = owned.row_origins()[..split]
            .iter()
            .map(|o| {
                let mut key = o.multiplier.exponents().to_vec();
                key.push(u32::try_from(o.basis_index).unwrap());
                self.keys.id(key)
            })
            .collect();
        let batch = Batch {
            columns: owned.num_columns(),
            reducers: rows[..split].to_vec(),
            lower: rows[split..].to_vec(),
            reducer_rank: None,
            lower_rank: None,
            keys,
            column_ids,
        };
        self.record(&batch, true, |_| {});
    }

    fn should_stop(&self) -> bool {
        self.max_batches.is_some_and(|k| self.seen >= k)
    }
}

/// Observes nothing: `--plain`'s conventional run.
struct Quiet;

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Quiet {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}
}

/// The signature side: every claim kernel, analysed as it is captured.
struct SignatureCensus<const N: usize, F: FiniteField> {
    census: Census<F>,
}

impl<const N: usize, F: FiniteField> SignatureCensus<N, F> {
    fn analyse_snapshot(&mut self, s: Snapshot) {
        let census = &mut self.census;
        let columns = s.columns.len();
        let column_ids: Vec<u32> = s
            .columns
            .iter()
            .map(|e| census.monomials.id(e.clone()))
            .collect();
        let row = |r: &zeebra::grobner::signature_capture::Row| {
            let entries: Vec<(usize, F)> = r
                .entries
                .iter()
                .map(|&(c, v)| (c as usize, F::new(u64::from(v))))
                .collect();
            SparseRow::new(&entries)
        };
        // Signatures ranked by `Signature::cmp_in`: the order, then the generator index.
        let mut signatures: Vec<(Monomial<N>, u32)> = s
            .reducers
            .iter()
            .chain(&s.targets)
            .map(|r| (Monomial::new(&r.exponents), r.index))
            .collect();
        signatures.sort_by(|a, b| ORDER.cmp(&a.0, &b.0).then(a.1.cmp(&b.1)));
        signatures.dedup();
        let rank = |r: &zeebra::grobner::signature_capture::Row| {
            let key = (Monomial::<N>::new(&r.exponents), r.index);
            signatures
                .binary_search_by(|probe| ORDER.cmp(&probe.0, &key.0).then(probe.1.cmp(&key.1)))
                .expect("every signature is ranked") as u64
        };
        let keys = s
            .reducers
            .iter()
            .map(|r| {
                let mut key = r.exponents.clone();
                key.push(r.index);
                key.extend(&s.columns[r.entries[0].0 as usize]);
                census.keys.id(key)
            })
            .collect();
        let batch = Batch {
            columns,
            reducers: s.reducers.iter().map(row).collect(),
            lower: s.targets.iter().map(row).collect(),
            reducer_rank: Some(s.reducers.iter().map(rank).collect()),
            lower_rank: Some(s.targets.iter().map(rank).collect()),
            keys,
            column_ids,
        };
        let (products, elapsed) = (s.products, s.elapsed);
        census.record(&batch, false, |a| {
            a.kernel_products = products;
            a.kernel_ms = ms(elapsed);
        });
    }
}

impl<const N: usize, F: FiniteField> CaptureSink for SignatureCensus<N, F> {
    fn select(&self, _batch: usize) -> bool {
        true
    }

    fn save(&mut self, snapshot: Snapshot) {
        self.analyse_snapshot(snapshot);
    }
}

impl<const N: usize, F: FiniteField> SignatureBatchObserver for SignatureCensus<N, F> {
    fn capture(&mut self) -> Option<&mut dyn CaptureSink> {
        if PLAIN.get().copied().unwrap_or(false) {
            return None;
        }
        Some(self)
    }

    fn should_stop(&mut self, _: &SignatureBatch) -> bool {
        self.census
            .max_batches
            .is_some_and(|k| self.census.seen >= k)
    }
}

/// The conventional route's options at one worker, with limits that refuse nothing here.
fn f4_options() -> F4Options {
    F4Options::conventional().configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
        options.reduction = F4Reduction::conventional();
        options.limits = F4Limits {
            max_matrix_rows: 100_000_000,
            max_matrix_columns: 100_000_000,
            max_live_nonzeros: usize::MAX,
            ..options.limits
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::default()
        };
    })
}

fn summary(label: &str, wall: Duration, staged: Json, totals: Json) {
    let line = Json::object([
        ("id", Json::string(label)),
        ("wall_ms", Json::int(ms(wall).round() as i128)),
        ("stages", staged),
        ("totals", totals),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

fn run_f4<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    label: &str,
    per_batch: bool,
    max_batches: Option<usize>,
) {
    let mut census = Census::<F>::new(per_batch, max_batches);
    let clock = Instant::now();
    let outcome = if PLAIN.get().copied().unwrap_or(false) {
        f4_observed(system, ORDER, &f4_options(), &mut Quiet)
    } else {
        f4_observed(system, ORDER, &f4_options(), &mut census)
    };
    let wall = clock.elapsed();
    let staged = match &outcome {
        Ok((basis, statistics)) => Json::object([
            (
                "completed",
                Json::Bool(census.max_batches.is_none_or(|k| census.seen < k)),
            ),
            ("elements", Json::size(basis.len())),
            (
                "elimination_ms",
                Json::int(ms(statistics.stages.elimination).round() as i128),
            ),
        ]),
        Err(error) => Json::string(format!("{error:?}")),
    };
    let store = census
        .total
        .json(Some(&census.store), std::mem::size_of::<F>());
    summary(label, wall, staged, store);
}

fn run_sig<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    label: &str,
    per_batch: bool,
    max_batches: Option<usize>,
) {
    let mut census = SignatureCensus::<N, F> {
        census: Census::new(per_batch, max_batches),
    };
    let mut options = SigF4Options::default();
    options.workers = 1;
    options.parallel_cascade = true;
    options.small_prime_lane = true;
    options.small_prime_lane_min_reuse = 0;
    options.prime31_lane_min_reuse = 0;
    let clock = Instant::now();
    let (outcome, statistics) = sig_f4_observed(system, ORDER, &options, &mut census);
    let wall = clock.elapsed();
    let staged = Json::object([
        ("completed", Json::Bool(outcome.is_ok())),
        ("elements", Json::size(outcome.as_ref().map_or(0, Vec::len))),
        (
            "elimination_ms",
            Json::int(ms(statistics.elimination).round() as i128),
        ),
    ]);
    let census = census.census;
    let store = census
        .total
        .json(Some(&census.store), std::mem::size_of::<F>());
    summary(label, wall, staged, store);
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

/// A Goldilocks `corpus-instance-v1` record's id, variable count and equations.
type Record = (String, usize, Vec<Vec<(String, Vec<u32>)>>);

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
    assert_eq!(text(field.get("characteristic")), "18446744069414584321");
    let variables = record.get("variables").unwrap().items().len();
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
                    let exponents = term
                        .get("exponents")
                        .unwrap()
                        .items()
                        .iter()
                        .map(|e| u32::try_from(e.as_int().unwrap()).unwrap())
                        .collect();
                    (coefficient, exponents)
                })
                .collect()
        })
        .collect();
    (id.to_string(), variables, equations)
}

fn record_system<const N: usize, F: FiniteField>(
    record: &Record,
) -> Vec<MultivariatePolynomial<N, F>> {
    record
        .2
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

fn mq<const N: usize, F: FiniteField>(p: u64) -> Vec<MultivariatePolynomial<N, F>> {
    let input = dense_mq_instance(N, N as u64, p, ORDER, true);
    let names = std::array::from_fn(|i| input.variables[i].as_str());
    input
        .system
        .iter()
        .map(|g| MultivariatePolynomial::parse(g, names).expect("generated equation"))
        .collect()
}

/// `mq-full-N-s0`: `examples/m33_qualify.rs`'s `full_mq` at seed 0, N equations in N variables
/// with every monomial of degree at most two, the M43 frontier's dense MQ family.
fn full_mq<const N: usize, F: FiniteField>() -> Vec<MultivariatePolynomial<N, F>> {
    use rand::{rngs::StdRng, SeedableRng};
    let names: Vec<_> = (1..=N).map(|i| format!("x{i}")).collect();
    let refs: [&str; N] = std::array::from_fn(|i| names[i].as_str());
    let mut rng = StdRng::seed_from_u64(0x73800000 + N as u64);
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

fn bilinear_system<const N: usize, F: FiniteField>(x: usize) -> Vec<MultivariatePolynomial<N, F>> {
    let spec = BilinearSpec {
        x_variables: x,
        equations: N,
        affine: true,
        support_per_mille: 1000,
        perturbation: 0,
        planted: true,
        seed: 1,
    };
    bilinear::<N, F>(&spec).generators
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| args.iter().skip_while(|a| *a != flag).nth(1).cloned();
    let per_batch = args.iter().any(|a| a == "--batches");
    PLAIN.set(args.iter().any(|a| a == "--plain")).unwrap();
    let max_batches = value("--max-batches").map(|k| k.parse().expect("a batch count"));
    if let Some(path) = value("--catalog") {
        let catalog = std::fs::read_to_string(path).expect("readable catalog");
        let record = find_record(&catalog, &value("--id").expect("--id"));
        macro_rules! at {
            ($($n:literal),*) => {
                match record.1 {
                    $($n => run_f4::<$n, Goldilocks>(
                        &record_system(&record), &record.0, per_batch, max_batches),)*
                    n => panic!("no instantiation for {n} variables"),
                }
            };
        }
        at!(9, 10, 11, 12, 13, 14);
    } else if let (Some(n), Some("m31")) = (value("--mq"), value("--field").as_deref()) {
        let label = format!("dense-mq-{n}@m31");
        let p = 2147483647;
        match n.as_str() {
            "14" => run_f4::<14, Zp2147483647>(&mq(p), &label, per_batch, max_batches),
            "16" => run_f4::<16, Zp2147483647>(&mq(p), &label, per_batch, max_batches),
            _ => panic!("--mq at m31 takes 14 or 16"),
        }
    } else if let (Some(n), Some("goldilocks")) = (value("--mq-sig"), value("--field").as_deref()) {
        let label = format!("dense-mq-{n}@goldilocks");
        let p = 18446744069414584321;
        match n.as_str() {
            "14" => run_sig::<14, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            "16" => run_sig::<16, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            _ => panic!("--mq-sig at goldilocks takes 14 or 16"),
        }
    } else if let Some(n) = value("--mq") {
        let label = format!("dense-mq-{n}@goldilocks");
        let p = 18446744069414584321;
        match n.as_str() {
            "10" => run_f4::<10, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            "12" => run_f4::<12, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            "14" => run_f4::<14, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            "16" => run_f4::<16, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            "18" => run_f4::<18, Goldilocks>(&mq(p), &label, per_batch, max_batches),
            _ => panic!("--mq takes 10, 12, 14, 16 or 18"),
        }
    } else if let Some(n) = value("--mq-sig") {
        let label = format!("dense-mq-{n}@m31");
        let p = 2147483647;
        match n.as_str() {
            "12" => run_sig::<12, Zp2147483647>(&mq(p), &label, per_batch, max_batches),
            "14" => run_sig::<14, Zp2147483647>(&mq(p), &label, per_batch, max_batches),
            "16" => run_sig::<16, Zp2147483647>(&mq(p), &label, per_batch, max_batches),
            _ => panic!("--mq-sig takes 12, 14 or 16"),
        }
    } else if let Some(n) = value("--mq-full") {
        let sig = args.iter().any(|a| a == "--sig");
        let label = format!("mq-full-{n}-s0@{}", if sig { "m31" } else { "goldilocks" });
        macro_rules! at {
            ($($k:literal),*) => {
                match (n.as_str(), sig) {
                    $((stringify!($k), false) => run_f4::<$k, Goldilocks>(
                        &full_mq(), &label, per_batch, max_batches),
                    (stringify!($k), true) => run_sig::<$k, Zp2147483647>(
                        &full_mq(), &label, per_batch, max_batches),)*
                    _ => panic!("--mq-full takes 9 to 12"),
                }
            };
        }
        at!(9, 10, 11, 12);
    } else if let Some(shape) = value("--bilinear") {
        let label = format!("bilinear-{shape}-s1@babybear");
        match shape.as_str() {
            "5x5" => run_sig::<10, BabyBear>(&bilinear_system(5), &label, per_batch, max_batches),
            "7x7" => run_sig::<14, BabyBear>(&bilinear_system(7), &label, per_batch, max_batches),
            "4x12" => run_sig::<16, BabyBear>(&bilinear_system(4), &label, per_batch, max_batches),
            _ => panic!("--bilinear takes 5x5, 7x7 or 4x12"),
        }
    } else {
        panic!("one of --catalog, --mq, --mq-sig or --bilinear is required");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::grobner::benchmark_systems::katsura;

    /// A deterministic xorshift stream.
    struct Rng(u64);

    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    /// A random batch: monic reducers on distinct leads, lower rows with random support.
    fn random_batch(seed: u64, columns: usize, reducers: usize, lower: usize) -> Batch<Goldilocks> {
        let mut rng = Rng(seed);
        let mut leads: Vec<usize> = (0..columns).collect();
        for i in (1..columns).rev() {
            leads.swap(i, (rng.next() % (i as u64 + 1)) as usize);
        }
        let mut leads = leads[..reducers].to_vec();
        leads.sort_unstable();
        let reducer_count = leads.len() as u32;
        let row = |from: usize, rng: &mut Rng| {
            let mut entries: Vec<(usize, Goldilocks)> = Vec::new();
            for c in from + 1..columns {
                if rng.next().is_multiple_of(4) {
                    entries.push((c, Goldilocks::new(1 + rng.next() % 1000)));
                }
            }
            entries
        };
        let reducers = leads
            .iter()
            .map(|&lead| {
                let mut entries = vec![(lead, Goldilocks::new(1))];
                entries.extend(row(lead, &mut rng));
                SparseRow::new(&entries)
            })
            .collect();
        let lower = (0..lower)
            .map(|_| {
                let first = (rng.next() % columns as u64) as usize;
                let mut entries = vec![(first, Goldilocks::new(1 + rng.next() % 1000))];
                entries.extend(row(first, &mut rng));
                SparseRow::new(&entries)
            })
            .collect();
        Batch {
            columns,
            reducers,
            lower,
            reducer_rank: None,
            lower_rank: None,
            keys: (0..reducer_count).collect(),
            column_ids: (0..columns as u32).collect(),
        }
    }

    /// The blocked solve and product reproduce the sweep's rows and its product total.
    #[test]
    fn blocked_schur_complement_equals_the_sweep() {
        for seed in 1..20 {
            let batch = random_batch(seed, 60, 30, 25);
            let owner = batch.owner();
            let (swept, count, _) = sweep_all(&batch, &batch.reducers, &owner, None);
            let b = blocked(&batch, &owner, &swept);
            assert_eq!(b.solve_products + b.product_products, count.products);
            assert!(b.x_nonzeros >= count.primary_hits);
        }
    }

    /// Every analysed arm agrees with the forward order's reduced rows on random batches.
    #[test]
    fn every_arm_reproduces_the_reference_rows() {
        for seed in 1..12 {
            let batch = random_batch(seed, 50, 20, 30);
            let mut store = Store::new();
            let a = analyse(&batch, true, &mut store);
            assert_eq!(a.rank + a.zero_rows, 30);
            assert_eq!(a.solve_products + a.product_products, a.sweep.products);
        }
    }

    /// Tail-reducing every reducer leaves no reducer-led column in any reducer's tail.
    #[test]
    fn full_tail_reduction_clears_reducer_columns() {
        let batch = random_batch(7, 40, 20, 5);
        let owner = batch.owner();
        let (reduced, upkeep, _) = tail_reduce(&batch, &owner, &[true; 20]);
        assert!(upkeep.products > 0);
        for row in &reduced {
            let lead = row.leading_column().unwrap();
            assert!(row
                .entries()
                .iter()
                .all(|&(c, _)| c == lead || owner[c] == NONE));
        }
    }

    /// Signature-safe tail reduction leaves every row's admissible sweep unchanged.
    #[test]
    fn signature_safe_interreduction_keeps_the_admissible_sweep() {
        for seed in 1..12 {
            let mut batch = random_batch(seed, 50, 25, 20);
            let mut rng = Rng(seed + 100);
            batch.reducer_rank = Some((0..25).map(|_| rng.next() % 40).collect());
            batch.lower_rank = Some((0..20).map(|_| rng.next() % 40).collect());
            let mut store = Store::new();
            let a = analyse(&batch, false, &mut store);
            assert!(a.sweep.blocked > 0, "the ranks forbid some reductions");
        }
    }

    /// A batch seen twice is served entirely from the store, with no rework and no invalidation.
    #[test]
    fn a_repeated_batch_hits_the_store_exactly() {
        let batch = random_batch(3, 50, 25, 20);
        let mut store = Store::new();
        let first = analyse(&batch, true, &mut store);
        assert_eq!(first.reuse.hits, 0);
        let second = analyse(&batch, true, &mut store);
        assert_eq!(second.reuse.hits, second.reuse.used);
        assert_eq!(second.reuse.exact, second.reuse.hits);
        assert_eq!(second.reuse.rework, 0);
        assert_eq!(second.reuse.served_sweep, second.interreduced[0].0);
    }

    /// A whole Katsura-5 run passes every equality check in every batch.
    #[test]
    fn katsura_runs_every_arm() {
        let system = katsura::<6, Goldilocks>();
        let mut census = Census::<Goldilocks>::new(false, None);
        f4_observed(&system, ORDER, &f4_options(), &mut census).expect("Katsura-5 completes");
        assert!(census.seen > 3);
        assert!(census.total.sweep.products > 0);
    }

    /// A small bilinear run under the signature engine captures and replays its claim kernels.
    #[test]
    fn bilinear_signature_batches_are_analysed() {
        let system = bilinear_system::<6, BabyBear>(3);
        let mut census = SignatureCensus::<6, BabyBear> {
            census: Census::new(false, None),
        };
        let mut options = SigF4Options::default();
        options.workers = 1;
        options.parallel_cascade = true;
        options.small_prime_lane = true;
        options.small_prime_lane_min_reuse = 0;
        options.prime31_lane_min_reuse = 0;
        let (outcome, _) = sig_f4_observed(&system, ORDER, &options, &mut census);
        outcome.expect("bilinear 3x3 completes");
        assert!(census.census.seen > 0);
    }
}
