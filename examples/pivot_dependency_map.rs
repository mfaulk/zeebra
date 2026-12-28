//! #2146: how much of conventional F4's serial forward pass reduces rows against the batch's frozen
//! reducer pivots, how much waits on pivots the batch itself discovers, and a panel replay that
//! separates the two with pivots and rows identical to the shipped kernel's.
//!
//! cargo run --release --example pivot_dependency_map -- --catalog FILE --id ID
//!     [--max-batches K] [--panels 0,4096,1024,256,64] [--workers W] [--repeats R]
//!     [--map FILE] [--batches] [--gate-run] [--shapes]
//!     [--arms --arm-workers 1,8,16 --min-columns C [--arm-labels forward-fit,fl-fit]]
//!
//! `FILE` is a `corpus-instance-v1` catalog (the frozen permutation catalog of
//! `research/1442-campaign/catalog/`). The run is
//! exact conventional F4 as the dispatcher's conventional route configures it, at one worker, so
//! every batch's forward pass is `eliminate_rows` under `reduce_rows_against_pivots_tuned`, the
//! path M43's Poseidon2 R_P = 4 stop sat in (#2136). At each batch matrix the observer sees, a copy
//! is partitioned reducers first and reduced by the shipped kernel (`Backend::Adaptive`), timed
//! (median of `R`). The same copy is replayed by [`replay`] at panel width 1, which is the serial
//! trajectory itself and classifies every application, and at each width of `--panels` (0 is the
//! whole lower block as one panel). Every replay's rows are asserted equal to the shipped kernel's
//! before anything is printed. Under `research-work` the shipped kernel also runs inside
//! `work::measure_discovery`, and that trace's per-row products and dependencies must equal the
//! replay's.
//!
//! A replay's phase A reduces every row of a panel against pivots published before the panel and
//! stops at the first lead without one; those rows are independent of each other, so phase A is
//! the work a team could share with no change to any pivot or row. Phase B then finishes the
//! panel's rows in order on one thread. The gate columns model `ParallelForward::Auto`'s dispatch
//! at `W` workers: the workers `auto_workers` picks and the bytes `concurrent::reduce` charges
//! against `f4::parallel`'s 64 MiB `WORKSPACE_LIMIT` (both copied here; `--gate-run` checks the
//! model against a second F4 run under `Auto { max_workers: W }`).
//!
//! `--max-batches K` stops F4 after the K-th matrix, which is how a bounded run of a large rung
//! reads its first batches; `--shapes` prints only each batch's shape and gate model, with no
//! kernel or replay, so it costs F4 alone. `--map FILE` writes one JSON line per lower row: the dependency map.
//! Times are development figures; counts are deterministic.
//!
//! `--arms` (#2155) replaces the census: every batch at least `C` columns wide is re-reduced by the
//! library's own `reduce_batch` from the basis and pairs F4 handed it, once per arm, the arms
//! interleaved `R` times. At each `--arm-workers` count above one the arms are
//! `ParallelForward::Auto` as shipped (`forward`), the same with
//! `F4Reduction::fit_parallel_workers` (`forward-fit`), and the Faugère–Lachartre order with fitting
//! (`fl-fit`); at one worker, the serial forward and Faugère–Lachartre orders (`forward`, `fl`).
//! The first arm is the reference, so list 1 first for a serial one; `--arm-labels` keeps only the
//! named arms, so a batch the shipped arm would run serially need not be. Every arm's candidates,
//! sorted by leading monomial, must equal the reference's before a time is printed; the line carries
//! their SHA-256. A batch line gives each arm's median elimination and `reduce_batch` wall, and the
//! workers, fitted and fallback counts its parallel passes reported. The driving F4 run uses
//! `Auto` at the largest `--arm-workers` with fitting, which changes no batch.
use std::{
    io::Write,
    sync::OnceLock,
    time::{Duration, Instant},
};
use zeebra::{
    fields::PrimeFieldElement64,
    grobner::{
        f4::{
            macaulay::MacaulayMatrix,
            reduce_batch,
            symbolic::{MonicBasis, RowKind},
        },
        f4_observed,
        pairs::CriticalPair,
        BatchObserver, BatchOrder, F4Diagnostics, F4Limits, F4Options, F4Parallel, F4Reduction,
        ParallelForward, ParallelSymbolic,
    },
    linalg::{
        reduce_rows_against_pivots_with,
        sparse::{EliminationStatistics, SparseMatrix, SparseRow},
        Backend, DenseAccumulator,
    },
    util::{Json, Sha256},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// `f4::parallel::WORKSPACE_LIMIT`: dense rows and publication slots past which a batch stays serial.
const WORKSPACE_LIMIT: usize = 64 * 1024 * 1024;

/// One lower row's serial trajectory: what it was reduced against, and what it became.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct RowTrace {
    row: usize,
    input_nonzeros: usize,
    output_nonzeros: usize,
    /// Products against reducer rows before the row's first lead without a reducer pivot.
    frozen_prefix_products: usize,
    /// Products against reducer rows anywhere in the trajectory.
    frozen_products: usize,
    /// Products against pivots this batch's earlier lower rows claimed.
    new_products: usize,
    applications: usize,
    /// The rows whose new pivots it used, in the order it used them.
    dependencies: Vec<usize>,
    pivot_column: Option<usize>,
    /// Whether the row has met a lead without a reducer pivot; ends the frozen prefix.
    left_prefix: bool,
}

impl RowTrace {
    fn products(&self) -> usize {
        self.frozen_products + self.new_products
    }

    fn json(&self, batch: usize) -> Json {
        Json::object([
            ("batch", Json::size(batch)),
            ("row", Json::size(self.row)),
            ("input_nonzeros", Json::size(self.input_nonzeros)),
            ("output_nonzeros", Json::size(self.output_nonzeros)),
            (
                "frozen_prefix_products",
                Json::size(self.frozen_prefix_products),
            ),
            ("frozen_products", Json::size(self.frozen_products)),
            ("new_products", Json::size(self.new_products)),
            ("applications", Json::size(self.applications)),
            (
                "dependencies",
                Json::Array(self.dependencies.iter().copied().map(Json::size).collect()),
            ),
            (
                "pivot_column",
                self.pivot_column.map_or(Json::Null, Json::size),
            ),
        ])
    }
}

/// A replay's rows, per-row traces and phase split.
struct Replay<F: FiniteField> {
    rows: Vec<SparseRow<F>>,
    traces: Vec<RowTrace>,
    panels: usize,
    parallel_products: usize,
    serial_products: usize,
    parallel_time: Duration,
    serial_time: Duration,
    /// Most entries of partially reduced rows held between a panel's two phases.
    peak_retained_entries: usize,
}

/// Subtract `rows[pivot]` from the accumulator's lead and charge it to `trace`.
fn apply<F: FiniteField>(
    accumulator: &mut DenseAccumulator<F>,
    rows: &[SparseRow<F>],
    pivot: usize,
    split: usize,
    trace: &mut RowTrace,
) -> usize {
    let factor = accumulator
        .leading_coefficient()
        .expect("a row with a leading column has a leading coefficient");
    accumulator.subtract_scaled(&rows[pivot], factor);
    let products = rows[pivot].nonzeros();
    trace.applications += 1;
    if pivot < split {
        trace.frozen_products += products;
        if !trace.left_prefix {
            trace.frozen_prefix_products += products;
        }
    } else {
        trace.left_prefix = true;
        trace.new_products += products;
        trace.dependencies.push(pivot);
    }
    products
}

/// Reduce rows `[split..]` of `matrix` against rows `[..split]` as `eliminate_rows` does, in panels
/// of `panel` consecutive lower rows (0: one panel). Within a panel, phase A takes every row as far
/// as pivots published before the panel reach, and phase B finishes the rows in order. Each row's
/// operations are the serial kernel's in the serial order, so rows and pivots are its exactly.
fn replay<F: FiniteField>(matrix: &SparseMatrix<F>, split: usize, panel: usize) -> Replay<F> {
    let columns = matrix.num_columns();
    let mut rows: Vec<SparseRow<F>> = matrix.rows().to_vec();
    let mut pivot_of: Vec<Option<usize>> = vec![None; columns];
    for (index, row) in rows.iter().enumerate().take(split) {
        if let Some(column) = row.leading_column() {
            assert!(
                pivot_of[column].replace(index).is_none(),
                "duplicate reducer lead"
            );
        }
    }
    let lower = rows.len() - split;
    let width = if panel == 0 { lower.max(1) } else { panel };
    let mut traces: Vec<RowTrace> = (split..rows.len())
        .map(|row| RowTrace {
            row,
            input_nonzeros: rows[row].nonzeros(),
            ..RowTrace::default()
        })
        .collect();
    let mut accumulator = DenseAccumulator::new(columns);
    let mut out = Replay {
        rows: Vec::new(),
        traces: Vec::new(),
        panels: 0,
        parallel_products: 0,
        serial_products: 0,
        parallel_time: Duration::ZERO,
        serial_time: Duration::ZERO,
        peak_retained_entries: 0,
    };
    let mut start = split;
    while start < rows.len() {
        let end = (start + width).min(rows.len());
        out.panels += 1;

        let clock = Instant::now();
        let mut retained = 0;
        for index in start..end {
            let trace = &mut traces[index - split];
            let row = std::mem::take(&mut rows[index]);
            accumulator.load(&row);
            while let Some(column) = accumulator.leading_column() {
                let Some(pivot) = pivot_of[column] else {
                    trace.left_prefix = true;
                    break;
                };
                out.parallel_products += apply(&mut accumulator, &rows, pivot, split, trace);
            }
            rows[index] = accumulator.take();
            retained += rows[index].nonzeros();
        }
        out.parallel_time += clock.elapsed();
        out.peak_retained_entries = out.peak_retained_entries.max(retained);

        let clock = Instant::now();
        for index in start..end {
            let trace = &mut traces[index - split];
            let row = std::mem::take(&mut rows[index]);
            accumulator.load(&row);
            while let Some(column) = accumulator.leading_column() {
                match pivot_of[column] {
                    Some(pivot) => {
                        out.serial_products += apply(&mut accumulator, &rows, pivot, split, trace);
                    }
                    None => {
                        trace.left_prefix = true;
                        accumulator.normalize();
                        pivot_of[column] = Some(index);
                        trace.pivot_column = Some(column);
                        break;
                    }
                }
            }
            rows[index] = accumulator.take();
            trace.output_nonzeros = rows[index].nonzeros();
        }
        out.serial_time += clock.elapsed();
        start = end;
    }
    out.rows = rows;
    out.traces = traces;
    out
}

/// The frozen sweep's split: rows, then products and wall of each phase.
struct Sweep<F: FiniteField> {
    /// The rows after the sweep, before the echelon; read by the tests.
    #[cfg_attr(not(test), allow(dead_code))]
    swept: SparseMatrix<F>,
    rows: Vec<SparseRow<F>>,
    sweep_products: usize,
    echelon_products: usize,
    sweep_time: Duration,
    echelon_time: Duration,
    /// The echelon's own trajectory over the swept rows: what stays serial.
    echelon: Vec<RowTrace>,
}

/// Rows `[split..]` cleared of every reducer-led column, each independently (the Faugère–Lachartre
/// sweep), then echelonized in order against the pivots they claim. The rows are not the forward
/// order's, but the pivot columns and [`canonical`] rows are.
fn sweep_replay<F: FiniteField>(matrix: &SparseMatrix<F>, split: usize) -> Sweep<F> {
    let columns = matrix.num_columns();
    let mut rows: Vec<SparseRow<F>> = matrix.rows().to_vec();
    let mut pivot_of: Vec<Option<usize>> = vec![None; columns];
    for (index, row) in rows.iter().enumerate().take(split) {
        if let Some(column) = row.leading_column() {
            pivot_of[column] = Some(index);
        }
    }
    let mut sweep_products = 0;
    let clock = Instant::now();
    let mut cells: Vec<F> = vec![F::zero(); columns];
    for index in split..rows.len() {
        let row = std::mem::take(&mut rows[index]);
        for &(column, value) in row.entries() {
            cells[column] = value;
        }
        let first = row.leading_column().unwrap_or(columns);
        for column in first..columns {
            let factor = cells[column];
            if factor.is_zero() {
                continue;
            }
            if let Some(pivot) = pivot_of[column] {
                for &(c, v) in rows[pivot].entries() {
                    cells[c] -= factor * v;
                }
                sweep_products += rows[pivot].nonzeros();
            }
        }
        let mut entries = Vec::new();
        for (column, cell) in cells.iter_mut().enumerate().skip(first) {
            if !cell.is_zero() {
                entries.push((column, *cell));
                *cell = F::zero();
            }
        }
        rows[index] = SparseRow::new(&entries);
    }
    let sweep_time = clock.elapsed();
    let swept = SparseMatrix::new(columns, rows.clone());
    let clock = Instant::now();
    let echelon = replay(&swept, split, 1);
    let echelon_time = clock.elapsed();
    let echelon_products = echelon.traces.iter().map(RowTrace::products).sum();
    debug_assert_eq!(
        echelon
            .traces
            .iter()
            .map(|t| t.frozen_products)
            .sum::<usize>(),
        0
    );
    Sweep {
        swept,
        rows: echelon.rows,
        sweep_products,
        echelon_products,
        sweep_time,
        echelon_time,
        echelon: echelon.traces,
    }
}

/// The lower block's reduced rows keyed by lead: each lower pivot row cleared of every other pivot
/// column, reducer and lower alike. Unique for the row space, so two eliminations that agree here
/// hand F4 the same candidates. Also the products that reduction costs.
fn canonical<F: FiniteField>(
    rows: &[SparseRow<F>],
    split: usize,
    columns: usize,
) -> (Vec<SparseRow<F>>, usize) {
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
                products += reduced[pivot].nonzeros();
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

/// The dependency map of one batch's serial trajectory, from [`replay`] at panel width 1.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
struct DependencyMap {
    lower_rows: usize,
    new_pivots: usize,
    zero_rows: usize,
    /// Rows that use no pivot the batch discovers.
    independent_rows: usize,
    /// Rows whose new pivot at least one later row uses.
    producers: usize,
    /// Applications of new pivots, and the most applications of one.
    reuse: usize,
    max_fanout: usize,
    frozen_operations: usize,
    frozen_prefix_products: usize,
    frozen_products: usize,
    new_products: usize,
    /// The longest chain of new-pivot dependencies, in rows (0 when every row is independent).
    depth: usize,
    /// The heaviest such chain, in products: no schedule of this trajectory beats it.
    critical_products: usize,
    lower_input_nonzeros: usize,
    lower_output_nonzeros: usize,
}

impl DependencyMap {
    fn of(traces: &[RowTrace], split: usize) -> Self {
        let mut map = Self {
            lower_rows: traces.len(),
            ..Self::default()
        };
        let mut uses = vec![0usize; traces.len()];
        let mut level = vec![0usize; traces.len()];
        let mut chain = vec![0usize; traces.len()];
        for (position, trace) in traces.iter().enumerate() {
            map.new_pivots += usize::from(trace.pivot_column.is_some());
            map.zero_rows += usize::from(trace.output_nonzeros == 0);
            map.independent_rows += usize::from(trace.dependencies.is_empty());
            map.reuse += trace.dependencies.len();
            map.frozen_operations += trace.applications - trace.dependencies.len();
            map.frozen_prefix_products += trace.frozen_prefix_products;
            map.frozen_products += trace.frozen_products;
            map.new_products += trace.new_products;
            map.lower_input_nonzeros += trace.input_nonzeros;
            map.lower_output_nonzeros += trace.output_nonzeros;
            let mut longest = 0;
            let mut heaviest = 0;
            for &dependency in &trace.dependencies {
                let d = dependency - split;
                uses[d] += 1;
                longest = longest.max(level[d] + 1);
                heaviest = heaviest.max(chain[d]);
            }
            level[position] = longest;
            chain[position] = heaviest + trace.products();
            map.depth = map.depth.max(longest);
            map.critical_products = map.critical_products.max(chain[position]);
        }
        map.producers = uses.iter().filter(|&&n| n > 0).count();
        map.max_fanout = uses.iter().copied().max().unwrap_or(0);
        map
    }

    fn json(&self) -> Json {
        let products = self.frozen_products + self.new_products;
        Json::object([
            ("lower_rows", Json::size(self.lower_rows)),
            ("new_pivots", Json::size(self.new_pivots)),
            ("zero_rows", Json::size(self.zero_rows)),
            ("independent_rows", Json::size(self.independent_rows)),
            ("producers", Json::size(self.producers)),
            ("reuse", Json::size(self.reuse)),
            ("max_fanout", Json::size(self.max_fanout)),
            ("frozen_operations", Json::size(self.frozen_operations)),
            ("products", Json::size(products)),
            (
                "frozen_prefix_products",
                Json::size(self.frozen_prefix_products),
            ),
            ("frozen_products", Json::size(self.frozen_products)),
            ("new_products", Json::size(self.new_products)),
            ("depth", Json::size(self.depth)),
            ("critical_products", Json::size(self.critical_products)),
            (
                "lower_input_nonzeros",
                Json::size(self.lower_input_nonzeros),
            ),
            (
                "lower_output_nonzeros",
                Json::size(self.lower_output_nonzeros),
            ),
        ])
    }
}

/// What `ParallelForward::Auto { max_workers }` would do with a batch of this shape: the workers it
/// asks for (1: serial) and the workspace bytes `concurrent::reduce` would charge for them.
fn gate_model<F: FiniteField>(
    max_workers: usize,
    lower_rows: usize,
    lower_nonzeros: usize,
    columns: usize,
) -> (usize, usize, bool) {
    let workers = ParallelForward::Auto { max_workers }.workers(lower_rows, lower_nonzeros);
    let workspace = workspace_bytes::<F>(workers.min(lower_rows), columns);
    (
        workers,
        workspace,
        workers > 1 && workspace > WORKSPACE_LIMIT,
    )
}

/// `concurrent::reduce`'s workspace charge: one dense row per worker and one slot per column.
fn workspace_bytes<F: FiniteField>(workers: usize, columns: usize) -> usize {
    let slot = std::mem::size_of::<OnceLock<(usize, SparseRow<F>)>>()
        + std::mem::size_of::<Option<usize>>();
    workers * columns * std::mem::size_of::<F>() + columns * slot
}

fn median(mut samples: Vec<Duration>) -> Duration {
    samples.sort();
    samples[samples.len() / 2]
}

fn ms(duration: Duration) -> Json {
    Json::string(format!("{:.3}", duration.as_secs_f64() * 1e3))
}

fn share(part: usize, whole: usize) -> Json {
    Json::string(format!("{:.4}", part as f64 / whole.max(1) as f64))
}

/// The shipped kernel on `matrix`, timed; its output and statistics.
fn shipped<F: FiniteField>(
    matrix: &SparseMatrix<F>,
    split: usize,
    repeats: usize,
) -> (SparseMatrix<F>, EliminationStatistics, Duration) {
    let mut times = Vec::with_capacity(repeats);
    let mut result = None;
    for _ in 0..repeats.max(1) {
        let mut copy = matrix.clone();
        let clock = Instant::now();
        let statistics =
            reduce_rows_against_pivots_with(Backend::Adaptive, &mut copy, split, usize::MAX)
                .expect("an unlimited budget");
        times.push(clock.elapsed());
        result = Some((copy, statistics));
    }
    let (copy, statistics) = result.unwrap();
    (copy, statistics, median(times))
}

/// The library's own discovery trace of the shipped kernel, checked against `traces`, and its wall.
#[cfg(feature = "research-work")]
fn traced<F: FiniteField>(
    matrix: &SparseMatrix<F>,
    split: usize,
    expected: &SparseMatrix<F>,
    traces: &[RowTrace],
) -> Duration {
    let mut copy = matrix.clone();
    let clock = Instant::now();
    let (_, report) = zeebra::linalg::work::measure_discovery(|| {
        reduce_rows_against_pivots_with(Backend::Adaptive, &mut copy, split, usize::MAX)
            .expect("an unlimited budget")
    });
    let wall = clock.elapsed();
    assert_eq!(&copy, expected, "the traced kernel changed its output");
    let rows = &report.outside_batch.discovery;
    assert_eq!(rows.len(), traces.len());
    for (row, trace) in rows.iter().zip(traces) {
        assert_eq!(row.row, trace.row);
        assert_eq!(
            row.inherited_products, trace.frozen_products,
            "row {}",
            row.row
        );
        assert_eq!(
            row.discovered_products, trace.new_products,
            "row {}",
            row.row
        );
        assert_eq!(row.dependencies, trace.dependencies, "row {}", row.row);
        assert_eq!(row.pivot_column, trace.pivot_column, "row {}", row.row);
    }
    wall
}

struct Settings {
    /// `--arm-labels`: the arms `--arms` keeps; empty keeps every arm.
    arm_labels: Vec<String>,
    panels: Vec<usize>,
    workers: usize,
    repeats: usize,
    max_batches: Option<usize>,
    per_batch: bool,
    /// Shapes and the gate model only: no kernel, replay or sweep.
    shapes: bool,
}

/// Run totals across batches.
#[derive(Default)]
struct Totals {
    map: DependencyMap,
    shipped: Duration,
    traced: Duration,
    gate_dispatched: usize,
    gate_refused: usize,
    /// Per panel width: phase A products, phase B products, phase A time, phase B time, barriers.
    panels: Vec<(usize, usize, Duration, Duration, usize)>,
    /// Sweep products, echelon products, their walls, the backward products after the forward
    /// order and after the sweep, the echelon's deepest chain and summed critical products.
    sweep: (usize, usize, Duration, Duration, usize, usize, usize, usize),
}

fn sweep_json<F: FiniteField>(
    sweep: &Sweep<F>,
    echelon: &DependencyMap,
    forward_backward: usize,
    sweep_backward: usize,
) -> Json {
    Json::object([
        ("sweep_products", Json::size(sweep.sweep_products)),
        ("echelon_products", Json::size(sweep.echelon_products)),
        (
            "sweep_share",
            share(
                sweep.sweep_products,
                sweep.sweep_products + sweep.echelon_products,
            ),
        ),
        ("sweep_ms", ms(sweep.sweep_time)),
        ("echelon_ms", ms(sweep.echelon_time)),
        ("forward_backward_products", Json::size(forward_backward)),
        ("sweep_backward_products", Json::size(sweep_backward)),
        ("echelon_depth", Json::size(echelon.depth)),
        (
            "echelon_critical_products",
            Json::size(echelon.critical_products),
        ),
        (
            "echelon_independent_rows",
            Json::size(echelon.independent_rows),
        ),
    ])
}

struct Census<W: Write> {
    settings: Settings,
    seen: usize,
    totals: Totals,
    map: Option<W>,
}

impl<W: Write> Census<W> {
    fn analyse<const N: usize, F: FiniteField>(&mut self, source: &MacaulayMatrix<N, F>) {
        let batch = self.seen;
        let mut owned = source.clone();
        let split = owned.partition_reducers_first();
        let matrix = owned.matrix();
        if self.settings.shapes {
            let lower = &matrix.rows()[split..];
            let nonzeros = lower.iter().map(SparseRow::nonzeros).sum();
            let (workers, workspace, refused) = gate_model::<F>(
                self.settings.workers,
                lower.len(),
                nonzeros,
                matrix.num_columns(),
            );
            self.totals.gate_dispatched += usize::from(workers > 1 && !refused);
            self.totals.gate_refused += usize::from(refused);
            // The same gate on a machine with `W` threads free, whatever this process may use.
            let unclamped =
                ParallelForward::auto_workers(lower.len(), nonzeros, self.settings.workers);
            let unclamped_workspace =
                workspace_bytes::<F>(unclamped.min(lower.len()), matrix.num_columns());
            let line = Json::object([
                ("batch", Json::size(batch)),
                ("rows", Json::size(matrix.num_rows())),
                ("columns", Json::size(matrix.num_columns())),
                ("reducer_rows", Json::size(split)),
                ("lower_nonzeros", Json::size(nonzeros)),
                ("gate_workers", Json::size(workers)),
                ("gate_workspace_bytes", Json::size(workspace)),
                ("gate_refused", Json::Bool(refused)),
                ("unclamped_workers", Json::size(unclamped)),
                ("unclamped_workspace_bytes", Json::size(unclamped_workspace)),
                (
                    "unclamped_refused",
                    Json::Bool(unclamped > 1 && unclamped_workspace > WORKSPACE_LIMIT),
                ),
            ]);
            println!("{}", line.to_json().replace('\n', ""));
            return;
        }
        let (expected, statistics, shipped_time) = shipped(matrix, split, self.settings.repeats);

        let serial = replay(matrix, split, 1);
        assert_eq!(
            serial.rows,
            expected.rows(),
            "batch {batch}: serial replay differs"
        );
        let map = DependencyMap::of(&serial.traces, split);
        let columns = matrix.num_columns();
        let sweep = sweep_replay(matrix, split);
        let (forward_reduced, forward_backward) = canonical(expected.rows(), split, columns);
        let (sweep_reduced, sweep_backward) = canonical(&sweep.rows, split, columns);
        assert_eq!(
            forward_reduced, sweep_reduced,
            "batch {batch}: the sweep's reduced rows differ"
        );
        let echelon_map = DependencyMap::of(&sweep.echelon, split);
        let reducer_rank = matrix.rows()[..split]
            .iter()
            .filter(|r| !r.is_zero())
            .count();
        assert_eq!(
            map.new_pivots,
            statistics.rank - reducer_rank,
            "batch {batch}: rank"
        );
        assert_eq!(
            map.reuse + map.frozen_operations,
            statistics.row_operations,
            "batch {batch}: applications"
        );
        #[cfg(feature = "research-work")]
        let traced_time = traced(matrix, split, &expected, &serial.traces);
        #[cfg(not(feature = "research-work"))]
        let traced_time = Duration::ZERO;

        let (workers, workspace, refused) = gate_model::<F>(
            self.settings.workers,
            map.lower_rows,
            map.lower_input_nonzeros,
            columns,
        );
        self.totals.gate_dispatched += usize::from(workers > 1 && !refused);
        self.totals.gate_refused += usize::from(refused);

        if self.totals.panels.len() < self.settings.panels.len() {
            self.totals.panels = vec![Default::default(); self.settings.panels.len()];
        }
        let mut panels = Vec::new();
        for (slot, &width) in self.settings.panels.iter().enumerate() {
            let replayed = replay(matrix, split, width);
            assert_eq!(
                replayed.rows,
                expected.rows(),
                "batch {batch}: panel {width} differs"
            );
            assert_eq!(
                replayed.traces, serial.traces,
                "batch {batch}: panel {width} trajectory"
            );
            let total = &mut self.totals.panels[slot];
            total.0 += replayed.parallel_products;
            total.1 += replayed.serial_products;
            total.2 += replayed.parallel_time;
            total.3 += replayed.serial_time;
            total.4 += replayed.panels;
            panels.push(Json::object([
                ("panel", Json::size(width)),
                ("barriers", Json::size(replayed.panels)),
                ("parallel_products", Json::size(replayed.parallel_products)),
                ("serial_products", Json::size(replayed.serial_products)),
                (
                    "parallel_share",
                    share(
                        replayed.parallel_products,
                        replayed.parallel_products + replayed.serial_products,
                    ),
                ),
                ("parallel_ms", ms(replayed.parallel_time)),
                ("serial_ms", ms(replayed.serial_time)),
                (
                    "peak_retained_entries",
                    Json::size(replayed.peak_retained_entries),
                ),
            ]));
        }

        if let Some(out) = self.map.as_mut() {
            for trace in &serial.traces {
                writeln!(out, "{}", trace.json(batch).to_json().replace('\n', "")).unwrap();
            }
        }
        if self.settings.per_batch {
            let products = map.frozen_products + map.new_products;
            let line = Json::object([
                ("batch", Json::size(batch)),
                ("rows", Json::size(matrix.num_rows())),
                ("columns", Json::size(columns)),
                ("reducer_rows", Json::size(split)),
                (
                    "reducer_nonzeros",
                    Json::size(matrix.rows()[..split].iter().map(SparseRow::nonzeros).sum()),
                ),
                ("map", map.json()),
                ("frozen_share", share(map.frozen_products, products)),
                (
                    "frozen_prefix_share",
                    share(map.frozen_prefix_products, products),
                ),
                ("rank", Json::size(statistics.rank)),
                ("peak_nonzeros", Json::size(statistics.peak_nonzeros)),
                (
                    "accumulator_bytes",
                    Json::size(columns * std::mem::size_of::<F>()),
                ),
                ("shipped_ms", ms(shipped_time)),
                ("traced_ms", ms(traced_time)),
                ("gate_workers", Json::size(workers)),
                ("gate_workspace_bytes", Json::size(workspace)),
                ("gate_refused", Json::Bool(refused)),
                ("panels", Json::Array(panels)),
                (
                    "sweep",
                    sweep_json(&sweep, &echelon_map, forward_backward, sweep_backward),
                ),
            ]);
            println!("{}", line.to_json().replace('\n', ""));
        }
        accumulate(&mut self.totals.map, &map);
        let t = &mut self.totals.sweep;
        t.0 += sweep.sweep_products;
        t.1 += sweep.echelon_products;
        t.2 += sweep.sweep_time;
        t.3 += sweep.echelon_time;
        t.4 += forward_backward;
        t.5 += sweep_backward;
        t.6 = t.6.max(echelon_map.depth);
        t.7 += echelon_map.critical_products;
        self.totals.shipped += shipped_time;
        self.totals.traced += traced_time;
    }
}

fn accumulate(total: &mut DependencyMap, batch: &DependencyMap) {
    total.lower_rows += batch.lower_rows;
    total.new_pivots += batch.new_pivots;
    total.zero_rows += batch.zero_rows;
    total.independent_rows += batch.independent_rows;
    total.producers += batch.producers;
    total.reuse += batch.reuse;
    total.max_fanout = total.max_fanout.max(batch.max_fanout);
    total.frozen_operations += batch.frozen_operations;
    total.frozen_prefix_products += batch.frozen_prefix_products;
    total.frozen_products += batch.frozen_products;
    total.new_products += batch.new_products;
    total.depth = total.depth.max(batch.depth);
    total.critical_products += batch.critical_products;
    total.lower_input_nonzeros += batch.lower_input_nonzeros;
    total.lower_output_nonzeros += batch.lower_output_nonzeros;
}

impl<const N: usize, F: FiniteField, W: Write> BatchObserver<N, F> for Census<W> {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        self.analyse(matrix);
        self.seen += 1;
    }

    fn should_stop(&self) -> bool {
        self.settings.max_batches.is_some_and(|k| self.seen >= k)
    }
}

/// Observes nothing.
/// One `--arms` configuration: its label, forward setting, fitting and batch order.
#[derive(Clone, Copy)]
struct Arm {
    label: &'static str,
    workers: usize,
    fit: bool,
    order: BatchOrder,
}

impl Arm {
    fn options(self) -> F4Options {
        let forward = if self.workers <= 1 {
            ParallelForward::Serial
        } else {
            ParallelForward::Auto {
                max_workers: self.workers,
            }
        };
        options(forward).configured(|options| {
            options.reduction.fit_parallel_workers = self.fit;
            options.reduction.batch_order = self.order;
        })
    }
}

fn arms(workers: &[usize]) -> Vec<Arm> {
    let mut arms = Vec::new();
    for &w in workers {
        let set: &[(&'static str, bool, BatchOrder)] = if w <= 1 {
            &[
                ("forward", false, BatchOrder::Forward),
                ("fl", false, BatchOrder::FaugereLachartre),
            ]
        } else {
            &[
                ("forward", false, BatchOrder::Forward),
                ("forward-fit", true, BatchOrder::Forward),
                ("fl-fit", true, BatchOrder::FaugereLachartre),
            ]
        };
        for &(label, fit, order) in set {
            arms.push(Arm {
                label,
                workers: w.max(1),
                fit,
                order,
            });
        }
    }
    arms
}

/// `--arms`: preselected batches re-reduced by `reduce_batch` under each [`Arm`].
struct ArmReplay<const N: usize, F: FiniteField> {
    arms: Vec<Arm>,
    min_columns: usize,
    repeats: usize,
    max_batches: Option<usize>,
    seen: usize,
    replayed: usize,
    pending: Option<(MonicBasis<N, F>, Vec<CriticalPair<N>>)>,
    /// Per arm: summed median elimination and summed median `reduce_batch` wall.
    totals: Vec<(Duration, Duration)>,
}

fn sorted_candidates<const N: usize, F: FiniteField>(
    mut candidates: Vec<MultivariatePolynomial<N, F>>,
) -> Vec<MultivariatePolynomial<N, F>> {
    candidates.sort_by_key(|p| p.leading_monomial(ORDER));
    candidates
}

fn candidate_digest<const N: usize, F: FiniteField>(
    candidates: &[MultivariatePolynomial<N, F>],
) -> String {
    let mut hash = Sha256::new();
    for candidate in candidates {
        hash.update(format!("{candidate:?}\n").as_bytes());
    }
    hash.hex()
}

impl<const N: usize, F: FiniteField> ArmReplay<N, F> {
    fn replay(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let (basis, pairs) = self.pending.take().expect("batch precedes matrix");
        let lower = matrix
            .row_origins()
            .iter()
            .filter(|o| o.kind != RowKind::Reducer)
            .count();
        let mut elimination = vec![Vec::new(); self.arms.len()];
        let mut walls = vec![Vec::new(); self.arms.len()];
        let mut parallel = vec![Json::Null; self.arms.len()];
        let mut stage_split = vec![Json::Null; self.arms.len()];
        let mut reference: Option<(Vec<MultivariatePolynomial<N, F>>, String)> = None;
        for _ in 0..self.repeats {
            for (index, arm) in self.arms.iter().enumerate() {
                let options = arm.options();
                let clock = Instant::now();
                let outcome = reduce_batch(&basis, &pairs, ORDER, &options).unwrap_or_else(|e| {
                    panic!("batch {}: {} refused: {e:?}", self.seen, arm.label)
                });
                walls[index].push(clock.elapsed());
                elimination[index].push(outcome.statistics.stages.elimination);
                let candidates = sorted_candidates(outcome.candidates);
                match &reference {
                    None => {
                        let digest = candidate_digest(&candidates);
                        reference = Some((candidates, digest));
                    }
                    Some((expected, _)) => assert!(
                        candidates == *expected,
                        "batch {}: arm {} at {} workers changed the candidates",
                        self.seen,
                        arm.label,
                        arm.workers
                    ),
                }
                let p = outcome.statistics.parallel_forward;
                parallel[index] = Json::object([
                    ("batches", Json::size(p.batches)),
                    ("fitted", Json::size(p.fitted_batches)),
                    ("fallback", Json::size(p.fallback_batches)),
                    ("max_workers", Json::size(p.max_workers)),
                    ("passes", Json::size(p.passes)),
                    ("worker_slots", Json::size(p.worker_slots)),
                    ("busy_ms", ms(Duration::from_nanos(p.busy_ns))),
                    ("critical_ms", ms(Duration::from_nanos(p.critical_ns))),
                ]);
                let stages = outcome.statistics.stages;
                stage_split[index] = Json::object([
                    ("forward_ms", ms(stages.forward)),
                    ("backward_ms", ms(stages.backward)),
                    ("fl_sweep_ms", ms(stages.fl_sweep)),
                    ("fl_echelon_ms", ms(stages.fl_echelon)),
                ]);
            }
        }
        let (candidates, digest) = reference.expect("at least one arm ran");
        let mut lines = Vec::new();
        for (index, arm) in self.arms.iter().enumerate() {
            let e = median(elimination[index].clone());
            let w = median(walls[index].clone());
            self.totals[index].0 += e;
            self.totals[index].1 += w;
            lines.push(Json::object([
                ("arm", Json::string(arm.label)),
                ("workers", Json::size(arm.workers)),
                ("elimination_ms", ms(e)),
                ("wall_ms", ms(w)),
                ("parallel", parallel[index].clone()),
                ("last_stages", stage_split[index].clone()),
            ]));
        }
        let line = Json::object([
            ("batch", Json::size(self.seen)),
            ("rows", Json::size(matrix.num_rows())),
            ("columns", Json::size(matrix.num_columns())),
            ("lower_rows", Json::size(lower)),
            ("candidates", Json::size(candidates.len())),
            ("candidate_sha256", Json::string(&digest)),
            ("repeats", Json::size(self.repeats)),
            ("arms", Json::Array(lines)),
        ]);
        println!("{}", line.to_json().replace('\n', ""));
        self.replayed += 1;
    }
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for ArmReplay<N, F> {
    fn batch(&mut self, basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        self.pending = Some((basis.clone(), pairs.to_vec()));
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        if matrix.num_columns() >= self.min_columns {
            self.replay(matrix);
        }
        self.pending = None;
        self.seen += 1;
    }

    fn should_stop(&self) -> bool {
        self.max_batches.is_some_and(|k| self.seen >= k)
    }
}

fn run_arms<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    label: (&str, &str),
    settings: &Settings,
    workers: &[usize],
    min_columns: usize,
) {
    let only: Vec<String> = settings.arm_labels.clone();
    let arms: Vec<Arm> = arms(workers)
        .into_iter()
        .filter(|arm| only.is_empty() || only.iter().any(|l| l == arm.label))
        .collect();
    assert!(!arms.is_empty(), "--arm-labels left no arm");
    let mut replay = ArmReplay {
        totals: vec![(Duration::ZERO, Duration::ZERO); arms.len()],
        arms,
        min_columns,
        repeats: settings.repeats,
        max_batches: settings.max_batches,
        seen: 0,
        replayed: 0,
        pending: None,
    };
    let driver = Arm {
        label: "driver",
        workers: workers.iter().copied().max().unwrap_or(1),
        fit: true,
        order: BatchOrder::Forward,
    };
    let clock = Instant::now();
    let outcome = f4_observed(system, ORDER, &driver.options(), &mut replay);
    let totals = replay
        .arms
        .iter()
        .zip(&replay.totals)
        .map(|(arm, &(e, w))| {
            Json::object([
                ("arm", Json::string(arm.label)),
                ("workers", Json::size(arm.workers)),
                ("elimination_ms", ms(e)),
                ("wall_ms", ms(w)),
            ])
        })
        .collect();
    let line = Json::object([
        ("id", Json::string(label.0)),
        ("digest", Json::string(label.1)),
        ("completed", Json::Bool(outcome.is_ok())),
        (
            "error",
            outcome
                .as_ref()
                .err()
                .map_or(Json::Null, |e| Json::string(format!("{e:?}"))),
        ),
        ("batches", Json::size(replay.seen)),
        ("replayed", Json::size(replay.replayed)),
        ("min_columns", Json::size(min_columns)),
        ("wall_ms", ms(clock.elapsed())),
        ("totals", Json::Array(totals)),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

struct Quiet;

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Quiet {
    fn batch(&mut self, _basis: &MonicBasis<N, F>, _pairs: &[CriticalPair<N>]) {}
}

/// The conventional route's options at `forward` workers, with limits that refuse nothing here.
fn options(forward: ParallelForward) -> F4Options {
    F4Options::conventional().configured(|options| {
        options.parallel = F4Parallel {
            forward,
            symbolic: ParallelSymbolic::Serial,
        };
        options.reduction = F4Reduction::conventional();
        options.limits = F4Limits {
            max_matrix_rows: 100_000_000,
            max_matrix_columns: 100_000_000,
            max_live_nonzeros: usize::MAX,
            max_live_bytes: usize::MAX,
            ..options.limits
        };
        options.diagnostics = F4Diagnostics {
            measure_stages: true,
            ..F4Diagnostics::default()
        };
    })
}

struct Record {
    id: String,
    digest: String,
    characteristic: String,
    variables: usize,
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
                    let exponents: Vec<u32> = term
                        .get("exponents")
                        .unwrap()
                        .items()
                        .iter()
                        .map(|e| u32::try_from(e.as_int().unwrap()).unwrap())
                        .collect();
                    assert_eq!(exponents.len(), variables);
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

fn run<const N: usize, F: FiniteField>(
    system: &[MultivariatePolynomial<N, F>],
    label: (&str, &str),
    settings: Settings,
    map: Option<std::io::BufWriter<std::fs::File>>,
    gate_run: bool,
) {
    let workers = settings.workers;
    let mut census = Census {
        settings,
        seen: 0,
        totals: Totals::default(),
        map,
    };
    let clock = Instant::now();
    let outcome = f4_observed(
        system,
        ORDER,
        &options(ParallelForward::Serial),
        &mut census,
    );
    let wall = clock.elapsed();
    let (completed, elements, elimination) = match &outcome {
        Ok((basis, statistics)) => (true, basis.len(), statistics.stages.elimination),
        Err(_) => (false, 0, Duration::ZERO),
    };
    if let Some(out) = census.map.as_mut() {
        out.flush().unwrap();
    }
    let gate = gate_run.then(|| {
        let (_, statistics) = f4_observed(
            system,
            ORDER,
            &options(ParallelForward::Auto {
                max_workers: workers,
            }),
            &mut Quiet,
        )
        .expect("the gate run completes");
        Json::object([
            (
                "dispatched",
                Json::size(statistics.parallel_forward.batches),
            ),
            (
                "fallback",
                Json::size(statistics.parallel_forward.fallback_batches),
            ),
        ])
    });
    let totals = &census.totals;
    let products = totals.map.frozen_products + totals.map.new_products;
    let panels = census
        .settings
        .panels
        .iter()
        .zip(&totals.panels)
        .map(|(&width, &(a, b, ta, tb, barriers))| {
            Json::object([
                ("panel", Json::size(width)),
                ("barriers", Json::size(barriers)),
                ("parallel_products", Json::size(a)),
                ("serial_products", Json::size(b)),
                ("parallel_share", share(a, a + b)),
                ("parallel_ms", ms(ta)),
                ("serial_ms", ms(tb)),
            ])
        })
        .collect();
    let line = Json::object([
        ("id", Json::string(label.0)),
        ("digest", Json::string(label.1)),
        ("completed", Json::Bool(completed)),
        ("batches", Json::size(census.seen)),
        ("elements", Json::size(elements)),
        ("wall_ms", ms(wall)),
        ("f4_elimination_ms", ms(elimination)),
        ("map", totals.map.json()),
        ("frozen_share", share(totals.map.frozen_products, products)),
        (
            "frozen_prefix_share",
            share(totals.map.frozen_prefix_products, products),
        ),
        ("shipped_ms", ms(totals.shipped)),
        ("traced_ms", ms(totals.traced)),
        ("gate_workers", Json::size(workers)),
        ("gate_model_dispatched", Json::size(totals.gate_dispatched)),
        ("gate_model_refused", Json::size(totals.gate_refused)),
        ("gate_run", gate.unwrap_or(Json::Null)),
        ("panels", Json::Array(panels)),
        ("sweep", {
            let (a, b, ta, tb, fb, sb, depth, critical) = totals.sweep;
            Json::object([
                ("sweep_products", Json::size(a)),
                ("echelon_products", Json::size(b)),
                ("sweep_share", share(a, a + b)),
                ("sweep_ms", ms(ta)),
                ("echelon_ms", ms(tb)),
                ("forward_backward_products", Json::size(fb)),
                ("sweep_backward_products", Json::size(sb)),
                ("echelon_depth", Json::size(depth)),
                ("echelon_critical_products", Json::size(critical)),
            ])
        }),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let value = |flag: &str| args.iter().skip_while(|a| *a != flag).nth(1).cloned();
    let required = |flag: &str| value(flag).unwrap_or_else(|| panic!("{flag} is required"));
    let settings = Settings {
        arm_labels: value("--arm-labels")
            .map(|l| l.split(',').map(str::to_string).collect())
            .unwrap_or_default(),
        panels: value("--panels")
            .unwrap_or_else(|| "0,4096,1024,256,64".into())
            .split(',')
            .map(|p| p.parse().expect("a panel width"))
            .collect(),
        workers: value("--workers").map_or(32, |w| w.parse().expect("a worker count")),
        repeats: value("--repeats").map_or(1, |r| r.parse().expect("a repeat count")),
        max_batches: value("--max-batches").map(|k| k.parse().expect("a batch count")),
        per_batch: args.iter().any(|a| a == "--batches"),
        shapes: args.iter().any(|a| a == "--shapes"),
    };
    let gate_run = args.iter().any(|a| a == "--gate-run");
    let arm_workers: Option<Vec<usize>> = args.iter().any(|a| a == "--arms").then(|| {
        value("--arm-workers")
            .unwrap_or_else(|| "1,8,16".into())
            .split(',')
            .map(|w| w.parse().expect("a worker count"))
            .collect()
    });
    let min_columns = value("--min-columns").map_or(0, |c| c.parse().expect("a column count"));
    let map = value("--map").map(|path| {
        std::io::BufWriter::new(std::fs::File::create(path).expect("a writable map file"))
    });
    let catalog = std::fs::read_to_string(required("--catalog")).expect("readable catalog");
    let record = find_record(&catalog, &required("--id"));
    let label = (record.id.as_str(), record.digest.as_str());
    assert_eq!(
        record.characteristic, "18446744069414584321",
        "Goldilocks rows only"
    );
    macro_rules! at {
        ($($n:literal),*) => {
            match record.variables {
                $($n => match &arm_workers {
                    Some(workers) => run_arms::<$n, Goldilocks>(
                        &polynomials(&record), label, &settings, workers, min_columns,
                    ),
                    None => run::<$n, Goldilocks>(&polynomials(&record), label, settings, map, gate_run),
                },)*
                n => panic!("no instantiation for {n} variables"),
            }
        };
    }
    at!(9, 10, 11, 12, 13, 14);
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::grobner::benchmark_systems::katsura;

    type F = Goldilocks;

    fn row(entries: &[(usize, u64)]) -> SparseRow<F> {
        SparseRow::new(
            &entries
                .iter()
                .map(|&(c, v)| (c, F::new(v)))
                .collect::<Vec<_>>(),
        )
    }

    /// A deterministic matrix whose first `split` rows are monic with distinct leads.
    fn matrix(seed: u64, split: usize, lower: usize, columns: usize) -> SparseMatrix<F> {
        let mut state = seed | 1;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        let mut rows = Vec::new();
        let mut leads: Vec<usize> = (0..columns).collect();
        for i in (1..columns).rev() {
            leads.swap(i, (next() % (i as u64 + 1)) as usize);
        }
        for &lead in leads.iter().take(split) {
            let mut entries = vec![(lead, 1)];
            for column in lead + 1..columns {
                if next() % 4 == 0 {
                    entries.push((column, next() % 1000 + 1));
                }
            }
            rows.push(row(&entries));
        }
        for _ in 0..lower {
            let mut entries: Vec<(usize, u64)> = Vec::new();
            for column in 0..columns {
                if next() % 3 == 0 {
                    entries.push((column, next() % 1000 + 1));
                }
            }
            rows.push(row(&entries));
        }
        SparseMatrix::new(columns, rows)
    }

    fn reference(matrix: &SparseMatrix<F>, split: usize) -> SparseMatrix<F> {
        shipped(matrix, split, 1).0
    }

    /// Every panel width replays the shipped kernel's rows and the serial trajectory exactly.
    #[test]
    fn replay_matches_the_shipped_kernel_at_every_panel_width() {
        for seed in 1..12 {
            let m = matrix(seed, 9, 30, 40);
            let expected = reference(&m, 9);
            let serial = replay(&m, 9, 1);
            for width in [0, 1, 2, 3, 7, 30, 64] {
                let replayed = replay(&m, 9, width);
                assert_eq!(replayed.rows, expected.rows(), "seed {seed} panel {width}");
                assert_eq!(replayed.traces, serial.traces, "seed {seed} panel {width}");
            }
        }
    }

    /// A row that needs an earlier lower row's pivot records it as a dependency, past its prefix.
    #[test]
    fn replay_classifies_frozen_and_new_pivot_applications() {
        // The reducer leads column 0; row 1 claims column 1; row 2 meets 0, then 1, then claims 2;
        // row 3 claims 3 untouched.
        let m = SparseMatrix::new(
            4,
            vec![
                row(&[(0, 1), (3, 5)]),
                row(&[(1, 2), (2, 1)]),
                row(&[(0, 3), (1, 1), (2, 4), (3, 1)]),
                row(&[(3, 1)]),
            ],
        );
        let serial = replay(&m, 1, 1);
        let [first, second, third] = serial.traces.as_slice() else {
            panic!("three lower rows")
        };
        assert_eq!(first.dependencies, Vec::<usize>::new());
        assert_eq!(first.pivot_column, Some(1));
        assert_eq!(second.frozen_prefix_products, 2);
        assert_eq!(second.dependencies, vec![1]);
        assert_eq!(second.new_products, 2);
        assert_eq!(second.pivot_column, Some(2));
        assert_eq!(third.applications, 0);
        let map = DependencyMap::of(&serial.traces, 1);
        assert_eq!((map.independent_rows, map.producers, map.depth), (2, 1, 1));
        assert_eq!(serial.rows, reference(&m, 1).rows());
    }

    /// The whole-block panel's phase A does exactly the frozen-prefix work and nothing else.
    #[test]
    fn whole_panel_phase_a_is_the_frozen_prefix() {
        for seed in 20..30 {
            let m = matrix(seed, 15, 40, 50);
            let map = DependencyMap::of(&replay(&m, 15, 1).traces, 15);
            let whole = replay(&m, 15, 0);
            assert_eq!(whole.panels, 1);
            assert_eq!(
                whole.parallel_products, map.frozen_prefix_products,
                "seed {seed}"
            );
            assert_eq!(
                whole.parallel_products + whole.serial_products,
                map.frozen_products + map.new_products
            );
        }
    }

    /// The sweep matches the library's sweep, and leaves the forward order's pivots and reduced rows.
    #[test]
    fn sweep_matches_the_library_and_the_forward_reduced_rows() {
        for seed in 40..52 {
            let m = matrix(seed, 14, 36, 44);
            let sweep = sweep_replay(&m, 14);
            let mut library = m.clone();
            zeebra::linalg::echelon::sweep_rows_against_pivots(&mut library, 14, usize::MAX)
                .unwrap();
            assert_eq!(sweep.swept, library, "seed {seed}");
            assert_eq!(
                canonical(reference(&m, 14).rows(), 14, 44).0,
                canonical(&sweep.rows, 14, 44).0,
                "seed {seed}"
            );
        }
    }

    /// At Goldilocks a 32-worker forward pass fits the 64 MiB workspace up to 215,092 columns.
    #[test]
    fn workspace_gate_refuses_past_215_092_columns_at_32_workers() {
        assert!(workspace_bytes::<F>(32, 215_092) <= WORKSPACE_LIMIT);
        assert!(workspace_bytes::<F>(32, 215_093) > WORKSPACE_LIMIT);
        assert!(workspace_bytes::<F>(16, 364_722) <= WORKSPACE_LIMIT);
        assert!(workspace_bytes::<F>(16, 364_723) > WORKSPACE_LIMIT);
    }

    /// Every arm re-reduces every batch of a small run to the reference's candidates, the fitted
    /// arms included, and the label filter keeps only the arms named (#2155).
    #[test]
    fn arm_replay_keeps_every_candidate() {
        let all = arms(&[1, 2]);
        assert_eq!(
            all.iter().map(|a| (a.label, a.workers)).collect::<Vec<_>>(),
            [
                ("forward", 1),
                ("fl", 1),
                ("forward", 2),
                ("forward-fit", 2),
                ("fl-fit", 2)
            ]
        );
        let mut replay = ArmReplay::<5, F> {
            totals: vec![(Duration::ZERO, Duration::ZERO); all.len()],
            arms: all,
            min_columns: 0,
            repeats: 1,
            max_batches: None,
            seen: 0,
            replayed: 0,
            pending: None,
        };
        f4_observed(
            &katsura::<5, F>(),
            ORDER,
            &options(ParallelForward::Serial),
            &mut replay,
        )
        .unwrap();
        assert!(replay.replayed > 0 && replay.replayed == replay.seen);
    }

    /// The census replays every batch of a small F4 run, so every batch's assertions hold.
    #[test]
    fn census_replays_every_batch_of_a_small_run() {
        let settings = Settings {
            arm_labels: Vec::new(),
            panels: vec![0, 16, 4],
            workers: 4,
            repeats: 1,
            max_batches: None,
            per_batch: false,
            shapes: false,
        };
        let mut census = Census::<Vec<u8>> {
            settings,
            seen: 0,
            totals: Totals::default(),
            map: Some(Vec::new()),
        };
        f4_observed(
            &katsura::<5, F>(),
            ORDER,
            &options(ParallelForward::Serial),
            &mut census,
        )
        .expect("katsura-5 completes");
        assert!(census.seen > 2);
        let lines = census
            .map
            .as_ref()
            .unwrap()
            .iter()
            .filter(|&&b| b == b'\n')
            .count();
        assert_eq!(lines, census.totals.map.lower_rows);
    }

    /// With tracing off the kernel leaves no trace state behind, and turning it on changes nothing.
    #[cfg(feature = "research-work")]
    #[test]
    fn tracing_off_and_on_give_the_same_rows() {
        let m = matrix(77, 12, 40, 48);
        let expected = reference(&m, 12);
        let traces = replay(&m, 12, 1).traces;
        traced(&m, 12, &expected, &traces);
        let ((), report) = zeebra::linalg::work::measure(|| ());
        assert!(report.outside_batch.discovery.is_empty());
    }
}
