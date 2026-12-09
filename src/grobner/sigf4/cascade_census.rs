//! #1654's count: how many of the parallel cascade's pivot applications four claims would share.
//!
//! The cascade (`claim.rs`) has two passes, and in each a worker claims the next target when it
//! comes free. Which worker gets which target depends on scheduling; what a target then does does
//! not: its pivot applications are design 1's. So every application is logged against its target
//! and its worker, and a batch is grouped afterwards, two ways. **Worker** bands are each worker's
//! claims of a pass, [`BAND`] at a time in the order it made them. **Adjacent** bands are targets
//! `4i..4i + 4` in signature order, which is what a worker claiming four at a time would hold. A
//! **read** is one pivot row in one band and its lanes are the band's rows that applied it.
//!
//! [`start`] also sets how many adjacent targets a claim takes, so that claiming four can be run
//! and compared with claiming one. Off until started on the calling thread; a batch counts only
//! when the thread that runs its cascade has started the census.

use std::{
    cell::RefCell,
    sync::{
        atomic::{AtomicUsize, Ordering::Relaxed},
        Mutex,
    },
};

use super::engine::{PivotRow, NONE};

/// Rows a band holds.
pub const BAND: usize = 4;

/// The cascade's two passes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Pass {
    /// Phase A: every target against the reducer block alone.
    Block,
    /// The cascade pass: reducers the rule now admits, and earlier targets' final rows.
    Finish,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Count {
    pub applications: u64,
    /// Nonzeros right of the lead, summed over applications.
    pub products: u64,
}

/// Counts by the pivot's storage: the lane's sparse arm, its dense arm, a field row off the lane.
pub type Arms<T> = [T; 3];
pub const ARMS: [&str; 3] = ["sparse", "dense", "field"];

/// A band's reads by the lanes that shared them: index `k - 1` holds the reads `k` lanes applied
/// and the products those applications cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Shared {
    pub reads: [u64; BAND],
    pub products: [u64; BAND],
}

impl Shared {
    /// Products in reads at least `lanes` lanes shared.
    pub fn products_from(&self, lanes: usize) -> u64 {
        self.products[lanes - 1..].iter().sum()
    }
}

/// One pass under one grouping.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Grouped {
    pub bands: u64,
    pub band_rows: u64,
    /// Ranks a band spans, last less first plus one, summed over bands: `band_rows` when every
    /// band is adjacent targets.
    pub span: u64,
    /// Reads of reducer-block pivots.
    pub block: Arms<Shared>,
    /// Reads of an earlier target that is no row of the band.
    pub outer: Arms<Shared>,
    /// Reads of an earlier target that is a row of the band.
    pub inner: Arms<Shared>,
}

/// One pass of the cascade.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PassCount {
    pub rows: u64,
    /// Nonzero cells at a reducer's column that the signature rule kept the reducer from.
    pub refused: u64,
    pub block: Arms<Count>,
    pub targets: Arms<Count>,
    pub worker: Grouped,
    pub adjacent: Grouped,
}

/// The batches the engine kept, or the ones it abandoned at a promotion (#961) and redid.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Batches {
    pub batches: u64,
    pub lane_batches: u64,
    pub targets: u64,
    /// The products the cascade's own outcomes report, which the logged applications must equal.
    pub outcome_products: u64,
    pub block_pass: PassCount,
    pub finish: PassCount,
}

/// A run's counts.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CascadeCensus {
    pub kept: Batches,
    pub abandoned: Batches,
    /// A hash of every target's applications in rank order, batch after batch: equal in two runs
    /// exactly when no target's work depended on the schedule.
    pub rows_digest: u64,
    /// The same hash without each pivot's arm. The lane rule reads the worker count (#1123), so
    /// a batch can be on the lane at one count and on field rows at another: this is equal when
    /// the eliminations are the same and only their storage differs.
    pub work_digest: u64,
}

impl CascadeCensus {
    /// Every counter by name, for a report.
    pub fn fields(&self) -> Vec<(String, u64)> {
        let mut out = vec![
            ("rows_digest".to_string(), self.rows_digest),
            ("work_digest".to_string(), self.work_digest),
        ];
        for (kind, b) in [("kept", &self.kept), ("abandoned", &self.abandoned)] {
            out.push((format!("{kind}_batches"), b.batches));
            out.push((format!("{kind}_lane_batches"), b.lane_batches));
            out.push((format!("{kind}_targets"), b.targets));
            out.push((format!("{kind}_outcome_products"), b.outcome_products));
            for (pass, p) in [("block_pass", &b.block_pass), ("finish", &b.finish)] {
                let at = format!("{kind}_{pass}");
                out.push((format!("{at}_rows"), p.rows));
                out.push((format!("{at}_refused"), p.refused));
                for (source, arms) in [("block", &p.block), ("target", &p.targets)] {
                    for (arm, c) in ARMS.iter().zip(arms) {
                        out.push((format!("{at}_{source}_{arm}_applications"), c.applications));
                        out.push((format!("{at}_{source}_{arm}_products"), c.products));
                    }
                }
                for (grouping, g) in [("worker", &p.worker), ("adjacent", &p.adjacent)] {
                    let at = format!("{at}_{grouping}");
                    out.push((format!("{at}_bands"), g.bands));
                    out.push((format!("{at}_band_rows"), g.band_rows));
                    out.push((format!("{at}_span"), g.span));
                    for (source, arms) in [
                        ("block", &g.block),
                        ("outer", &g.outer),
                        ("inner", &g.inner),
                    ] {
                        for (arm, shared) in ARMS.iter().zip(arms) {
                            for k in 0..BAND {
                                let at = format!("{at}_{source}_{arm}");
                                out.push((format!("{at}_reads_{}", k + 1), shared.reads[k]));
                                out.push((format!("{at}_products_{}", k + 1), shared.products[k]));
                            }
                        }
                    }
                }
            }
        }
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct App {
    column: u32,
    products: u32,
    /// The earlier target whose final row was applied, or [`NONE`] for a reducer.
    owner: u32,
    arm: u8,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    pass: Pass,
    rank: u32,
    refused: u32,
    apps: Vec<App>,
}

/// One batch's logs, a list per worker, carried in the cascade's shared state.
#[derive(Default)]
pub(super) struct Batch {
    /// Adjacent targets a claim takes; zero when the batch is not counted.
    width: usize,
    logs: Mutex<Vec<Vec<Row>>>,
}

impl Batch {
    /// A batch counted when the calling thread has started the census.
    pub(super) fn new() -> Self {
        Self {
            width: CALLER.with_borrow(|c| c.width),
            logs: Mutex::new(Vec::new()),
        }
    }
}

/// A worker's state for the batch it is in.
#[derive(Default)]
struct Worker {
    width: usize,
    pass: Option<Pass>,
    /// Ranks claimed and not yet handed out.
    held: std::ops::Range<usize>,
    rows: Vec<Row>,
}

/// The thread that started the census: its counts and the logs of the batch just run.
#[derive(Default)]
struct Caller {
    width: usize,
    census: CascadeCensus,
    pending: Vec<Vec<Row>>,
    scratch: Scratch,
}

thread_local! {
    static WORKER: RefCell<Worker> = RefCell::new(Worker::default());
    static CALLER: RefCell<Caller> = RefCell::new(Caller::default());
}

/// Clears this thread's counters and counts every cascade it runs, with each claim taking
/// `width` adjacent targets.
///
/// # Panics
/// If `width` is zero.
pub fn start(width: usize) {
    assert!(width > 0, "a claim takes at least one target");
    CALLER.with_borrow_mut(|c| {
        *c = Caller {
            width,
            census: CascadeCensus {
                rows_digest: FNV_OFFSET,
                work_digest: FNV_OFFSET,
                ..CascadeCensus::default()
            },
            ..Caller::default()
        };
    });
}

/// Stops counting and returns this thread's counters.
pub fn finish() -> CascadeCensus {
    CALLER.with_borrow_mut(|c| std::mem::take(c).census)
}

/// A worker joins `batch`.
pub(super) fn worker_begin(batch: &Batch) {
    WORKER.with_borrow_mut(|w| {
        *w = Worker {
            width: batch.width,
            ..Worker::default()
        };
    });
}

/// A worker leaves `batch`, handing over what it logged.
pub(super) fn worker_end(batch: &Batch) {
    let rows = WORKER.with_borrow_mut(|w| std::mem::take(w).rows);
    if batch.width > 0 {
        batch.logs.lock().expect("never poisoned").push(rows);
    }
}

/// The worker's next target of `pass` among `targets`: the cascade's own `fetch_add(1)` when the
/// census is off, and otherwise the next of a run of adjacent ranks claimed together. At or past
/// `targets` when none is left.
pub(super) fn claim(next: &AtomicUsize, targets: usize, pass: Pass) -> usize {
    WORKER.with_borrow_mut(|w| {
        if w.width == 0 {
            return next.fetch_add(1, Relaxed);
        }
        if w.pass != Some(pass) {
            w.pass = Some(pass);
            w.held = 0..0;
        }
        if w.held.is_empty() {
            let first = next.fetch_add(w.width, Relaxed);
            w.held = first..targets.min(first + w.width);
            if first >= targets {
                return first;
            }
        }
        let rank = w.held.next().expect("a claim holds a target");
        w.rows.push(Row {
            pass,
            rank: rank as u32,
            refused: 0,
            apps: Vec::new(),
        });
        rank
    })
}

/// The claimed row's cell at a reducer's column is nonzero and the rule refuses the reducer.
pub(super) fn refused() {
    WORKER.with_borrow_mut(|w| {
        if let Some(row) = w.rows.last_mut() {
            row.refused += 1;
        }
    });
}

/// The claimed row applies `pivot` at `column`: target `owner`'s final row, or a reducer's when
/// `owner` is [`NONE`].
pub(super) fn applied<F>(column: usize, pivot: &PivotRow<'_, F>, owner: u32) {
    WORKER.with_borrow_mut(|w| {
        let Some(row) = w.rows.last_mut() else { return };
        let arm = match pivot {
            PivotRow::Lane(lane) if lane.census_sparse_columns().is_some() => 0,
            PivotRow::Lane(_) => 1,
            PivotRow::Field(_) | PivotRow::Shared(..) | PivotRow::Narrow(..) => 2,
        };
        row.apps.push(App {
            column: column as u32,
            products: pivot.products() as u32,
            owner,
            arm,
        });
    });
}

/// The cascade has run `batch`: its logs wait on the calling thread for [`batch_end`].
pub(super) fn collect(batch: &Batch) {
    if batch.width == 0 {
        return;
    }
    let logs = std::mem::take(&mut *batch.logs.lock().expect("never poisoned"));
    CALLER.with_borrow_mut(|c| c.pending = logs);
}

/// The engine has judged the batch [`collect`] took: `abandoned` at a promotion or kept, on the
/// `lane` or on field rows, with `outcome_products` the products its outcomes report.
pub(super) fn batch_end(lane: bool, abandoned: bool, outcome_products: u64) {
    CALLER.with_borrow_mut(|c| {
        if c.width == 0 {
            return;
        }
        let logs = std::mem::take(&mut c.pending);
        let batches = if abandoned {
            &mut c.census.abandoned
        } else {
            &mut c.census.kept
        };
        batches.batches += 1;
        batches.lane_batches += u64::from(lane);
        batches.outcome_products += outcome_products;
        for (pass, count) in [
            (Pass::Block, &mut batches.block_pass),
            (Pass::Finish, &mut batches.finish),
        ] {
            let mut ranked: Vec<&Row> = logs.iter().flat_map(|log| rows_of(log, pass)).collect();
            ranked.sort_unstable_by_key(|row| row.rank);
            if pass == Pass::Block {
                batches.targets += ranked.len() as u64;
            }
            for row in &ranked {
                count.rows += 1;
                count.refused += u64::from(row.refused);
                c.census.rows_digest = digest(c.census.rows_digest, row, true);
                c.census.work_digest = digest(c.census.work_digest, row, false);
                for app in &row.apps {
                    let arms = if app.owner == NONE {
                        &mut count.block
                    } else {
                        &mut count.targets
                    };
                    arms[usize::from(app.arm)].applications += 1;
                    arms[usize::from(app.arm)].products += u64::from(app.products);
                }
            }
            for band in ranked.chunks(BAND) {
                c.scratch.tally(band, &mut count.adjacent);
            }
            for log in &logs {
                for band in rows_of(log, pass).chunks(BAND) {
                    c.scratch.tally(band, &mut count.worker);
                }
            }
        }
    });
}

fn rows_of(log: &[Row], pass: Pass) -> Vec<&Row> {
    log.iter().filter(|row| row.pass == pass).collect()
}

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;

fn digest(mut hash: u64, row: &Row, arms: bool) -> u64 {
    let mut put = |v: u32| {
        for byte in v.to_le_bytes() {
            hash = (hash ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
        }
    };
    put(row.pass as u32);
    put(row.rank);
    put(row.refused);
    put(row.apps.len() as u32);
    for app in &row.apps {
        put(app.column);
        put(app.products);
        put(app.owner);
        if arms {
            put(u32::from(app.arm));
        }
    }
    hash
}

/// A column's read in the band being tallied.
#[derive(Clone, Copy, Default)]
struct Slot {
    lanes: u8,
    arm: u8,
    products: u32,
    owner: u32,
}

#[derive(Default)]
struct Scratch {
    /// A column's reducer read, then its earlier-target read.
    slots: Vec<[Slot; 2]>,
    touched: Vec<(u32, bool)>,
}

impl Scratch {
    /// Adds one band's reads to `grouped`. A column has at most one reducer in a batch and at
    /// most one target that leads there, and it has both when the rule refuses the reducer to
    /// some rows: so a column and a source name a read.
    fn tally(&mut self, band: &[&Row], grouped: &mut Grouped) {
        let Some(first) = band.iter().map(|row| row.rank).min() else {
            return;
        };
        let last = band.iter().map(|row| row.rank).max().unwrap_or(first);
        grouped.bands += 1;
        grouped.band_rows += band.len() as u64;
        grouped.span += u64::from(last - first) + 1;
        for row in band {
            for app in &row.apps {
                let column = app.column as usize;
                if self.slots.len() <= column {
                    self.slots.resize(column + 1, [Slot::default(); 2]);
                }
                let target = app.owner != NONE;
                let slot = &mut self.slots[column][usize::from(target)];
                if slot.lanes == 0 {
                    self.touched.push((app.column, target));
                    *slot = Slot {
                        lanes: 0,
                        arm: app.arm,
                        products: app.products,
                        owner: app.owner,
                    };
                }
                slot.lanes += 1;
            }
        }
        for (column, target) in self.touched.drain(..) {
            let slot = std::mem::take(&mut self.slots[column as usize][usize::from(target)]);
            let arms = if slot.owner == NONE {
                &mut grouped.block
            } else if band.iter().any(|row| row.rank == slot.owner) {
                &mut grouped.inner
            } else {
                &mut grouped.outer
            };
            let shared = &mut arms[usize::from(slot.arm)];
            let k = usize::from(slot.lanes);
            shared.reads[k - 1] += 1;
            shared.products[k - 1] += k as u64 * u64::from(slot.products);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{FiniteField, Zp2147483647},
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        poly::{MonomialOrder, MultivariatePolynomial},
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn row(rank: u32, apps: &[(u32, u32, u32)]) -> Row {
        Row {
            pass: Pass::Finish,
            rank,
            refused: 0,
            apps: apps
                .iter()
                .map(|&(column, products, owner)| App {
                    column,
                    products,
                    owner,
                    arm: 0,
                })
                .collect(),
        }
    }

    // A column whose reducer the rule refuses to some rows has two pivots, the reducer and the
    // earlier target that leads there, and a band holding both counts two reads.
    #[test]
    fn test_a_column_with_a_reducer_and_a_target_is_two_reads() {
        let rows = [
            row(6, &[(5, 7, NONE)]),
            row(7, &[(5, 3, 2)]),
            row(8, &[(5, 3, 2)]),
        ];
        let band: Vec<&Row> = rows.iter().collect();
        let mut grouped = Grouped::default();
        Scratch::default().tally(&band, &mut grouped);
        assert_eq!(grouped.block[0].reads, [1, 0, 0, 0]);
        assert_eq!(grouped.block[0].products, [7, 0, 0, 0]);
        assert_eq!(grouped.outer[0].reads, [0, 1, 0, 0]);
        assert_eq!(grouped.outer[0].products, [0, 6, 0, 0]);
    }

    // A band's reads are counted once a column with the rows that applied them, a target's row
    // apart from a reducer's and a row of the band apart from one outside it.
    #[test]
    fn test_a_band_counts_each_read_with_its_lanes_by_source() {
        let rows = [
            row(4, &[(3, 10, NONE), (5, 7, NONE), (8, 2, 1)]),
            row(5, &[(5, 7, NONE), (8, 2, 1), (9, 6, 4)]),
            row(9, &[(3, 10, NONE), (5, 7, NONE), (9, 6, 4)]),
        ];
        let band: Vec<&Row> = rows.iter().collect();
        let mut grouped = Grouped::default();
        Scratch::default().tally(&band, &mut grouped);
        assert_eq!((grouped.bands, grouped.band_rows, grouped.span), (1, 3, 6));
        assert_eq!(grouped.block[0].reads, [0, 1, 1, 0]);
        assert_eq!(grouped.block[0].products, [0, 20, 21, 0]);
        assert_eq!(grouped.outer[0].reads, [0, 1, 0, 0]);
        assert_eq!(grouped.outer[0].products, [0, 4, 0, 0]);
        assert_eq!(grouped.inner[0].reads, [0, 1, 0, 0]);
        assert_eq!(grouped.inner[0].products, [0, 12, 0, 0]);
        assert_eq!(grouped.block[0].products_from(2), 41);
    }

    // A claim of width four hands a worker adjacent ranks, starts again at each pass, and stops
    // at the last target; with the census off a claim is the cascade's own.
    #[test]
    fn test_a_claim_takes_its_width_of_adjacent_targets() {
        let batch = Batch {
            width: 4,
            logs: Mutex::new(Vec::new()),
        };
        worker_begin(&batch);
        let next = AtomicUsize::new(0);
        let taken: Vec<usize> = (0..7).map(|_| claim(&next, 6, Pass::Block)).collect();
        assert_eq!(taken[..6], [0, 1, 2, 3, 4, 5]);
        assert!(taken[6] >= 6);
        assert_eq!(next.load(Relaxed), 12);
        let next = AtomicUsize::new(0);
        assert_eq!(claim(&next, 6, Pass::Finish), 0);
        worker_end(&batch);
        let logs = batch.logs.lock().unwrap();
        assert_eq!(logs.len(), 1);
        assert_eq!(logs[0].len(), 7);
        drop(logs);
        worker_begin(&Batch::default());
        let next = AtomicUsize::new(0);
        assert_eq!(claim(&next, 6, Pass::Block), 0);
        assert_eq!(next.load(Relaxed), 1);
        worker_end(&Batch::default());
    }

    fn counted<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        workers: usize,
        width: usize,
    ) -> (
        CascadeCensus,
        Vec<MultivariatePolynomial<N, F>>,
        SigF4Statistics,
    ) {
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(SigF4Options::default()).tuning
            },
            workers,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        start(width);
        let (result, stats) = sig_f4_reported(system, ORDER, &options);
        (finish(), result.expect("the run completes"), stats)
    }

    fn products(batches: &Batches) -> u64 {
        [&batches.block_pass, &batches.finish]
            .iter()
            .flat_map(|p| p.block.iter().chain(&p.targets))
            .map(|c| c.products)
            .sum()
    }

    // Every product the cascade's outcomes report is a logged application, in kept and abandoned
    // batches alike, and each grouping holds every application once.
    #[test]
    fn test_the_log_holds_every_product_of_the_cascade() {
        holds_every_product(&eco::<7, Zp2147483647>());
        holds_every_product(&katsura::<6, Zp2147483647>());
    }

    fn holds_every_product<const N: usize>(system: &[MultivariatePolynomial<N, Zp2147483647>]) {
        {
            let (census, _, stats) = counted(system, 3, 1);
            assert!(census.kept.batches > 0);
            assert_eq!(
                census.abandoned.batches,
                stats.claim_promotion_fallbacks as u64
            );
            for batches in [&census.kept, &census.abandoned] {
                assert_eq!(products(batches), batches.outcome_products);
                for pass in [&batches.block_pass, &batches.finish] {
                    assert_eq!(pass.rows, batches.targets);
                    for grouped in [&pass.worker, &pass.adjacent] {
                        assert_eq!(grouped.band_rows, pass.rows);
                        for arm in 0..3 {
                            assert_eq!(
                                grouped.block[arm].products_from(1),
                                pass.block[arm].products
                            );
                            assert_eq!(
                                grouped.outer[arm].products_from(1)
                                    + grouped.inner[arm].products_from(1),
                                pass.targets[arm].products
                            );
                        }
                    }
                }
                assert_eq!(batches.block_pass.targets, [Count::default(); 3]);
            }
            assert!(census.kept.block_pass.block[0].products > 0);
        }
    }

    // Counting changes neither the basis nor the engine's counters, and what a target does is
    // the same at another worker count and with claims of four: only the worker bands move.
    #[test]
    fn test_claiming_four_changes_no_target_and_makes_worker_bands_adjacent() {
        let system = eco::<7, Zp2147483647>();
        let options = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                prime31_lane_min_reuse: 0,
                ..(SigF4Options::default()).tuning
            },
            workers: 3,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        let (plain, plain_stats) = sig_f4_reported(&system, ORDER, &options);
        let plain = plain.expect("the run completes");
        let (one, basis, stats) = counted(&system, 3, 1);
        let (four, basis_four, stats_four) = counted(&system, 3, BAND);
        let (two_workers, ..) = counted(&system, 2, 1);
        assert_eq!(basis, plain);
        assert_eq!(basis_four, plain);
        for s in [&stats, &stats_four] {
            assert_eq!(s.coefficient_products, plain_stats.coefficient_products);
            assert_eq!(
                s.claim_promotion_fallbacks,
                plain_stats.claim_promotion_fallbacks
            );
        }
        assert_eq!(one.rows_digest, four.rows_digest);
        assert_eq!(one.rows_digest, two_workers.rows_digest);
        for (a, b) in [(&one.kept, &four.kept), (&one.abandoned, &four.abandoned)] {
            for (p, q) in [(&a.block_pass, &b.block_pass), (&a.finish, &b.finish)] {
                assert_eq!(p.adjacent, q.adjacent);
                assert_eq!(q.worker, q.adjacent);
                assert_eq!(
                    (p.refused, p.block, p.targets),
                    (q.refused, q.block, q.targets)
                );
            }
        }
        assert_eq!(
            four.kept.finish.adjacent.span,
            four.kept.finish.adjacent.band_rows
        );
    }
}
