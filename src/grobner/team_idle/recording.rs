//! The recording behind the stage marks: the timeline, the report and the armed guards.

use super::{Span, Stage, Wait};
use std::{
    cell::RefCell,
    sync::{
        atomic::{AtomicU32, Ordering::Relaxed},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};

impl Stage {
    pub const ALL: [Stage; 29] = [
        Stage::Other,
        Stage::Select,
        Stage::Insert,
        Stage::Symbolic,
        Stage::SymbolicScan,
        Stage::SymbolicMerge,
        Stage::SymbolicFix,
        Stage::SymbolicSearch,
        Stage::SymbolicOrder,
        Stage::Setup,
        Stage::PhaseA,
        Stage::Cascade,
        Stage::Promoted,
        Stage::Prereduce,
        Stage::SerialPass,
        Stage::Settle,
        Stage::Interreduction,
        Stage::InterreductionSweep,
        Stage::F4Setup,
        Stage::F4Select,
        Stage::F4Criteria,
        Stage::F4Update,
        Stage::F4Pairs,
        Stage::F4Symbolic,
        Stage::F4Construction,
        Stage::F4Elimination,
        Stage::F4Backward,
        Stage::F4Extraction,
        Stage::F4Interreduction,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Stage::F4Setup => "f4_setup",
            Stage::F4Select => "f4_select",
            Stage::F4Criteria => "f4_criteria",
            Stage::F4Update => "f4_update",
            Stage::F4Pairs => "f4_pairs",
            Stage::F4Symbolic => "f4_symbolic",
            Stage::F4Construction => "f4_construction",
            Stage::F4Elimination => "f4_elimination",
            Stage::F4Backward => "f4_backward",
            Stage::F4Extraction => "f4_extraction",
            Stage::F4Interreduction => "f4_interreduction",
            Stage::Other => "other",
            Stage::Select => "select",
            Stage::Insert => "insert",
            Stage::Symbolic => "symbolic_rest",
            Stage::SymbolicScan => "symbolic_scan",
            Stage::SymbolicMerge => "symbolic_merge",
            Stage::SymbolicFix => "symbolic_fix",
            Stage::SymbolicSearch => "symbolic_search",
            Stage::SymbolicOrder => "symbolic_order",
            Stage::Setup => "setup",
            Stage::PhaseA => "phase_a",
            Stage::Cascade => "cascade",
            Stage::Promoted => "promoted",
            Stage::Prereduce => "prereduce",
            Stage::SerialPass => "serial_pass",
            Stage::Settle => "settle",
            Stage::Interreduction => "interreduction_rest",
            Stage::InterreductionSweep => "interreduction_sweep",
        }
    }
}

impl Wait {
    pub const ALL: [Wait; 6] = [
        Wait::Work,
        Wait::Barrier,
        Wait::Announcement,
        Wait::Final,
        Wait::Helpers,
        Wait::Join,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Wait::Work => "work",
            Wait::Barrier => "barrier",
            Wait::Announcement => "announcement",
            Wait::Final => "final",
            Wait::Helpers => "helpers",
            Wait::Join => "join",
        }
    }

    /// Whether the wait spins or yields rather than parks, so that it reads as CPU time.
    pub fn spins(self) -> bool {
        matches!(self, Wait::Announcement | Wait::Final | Wait::Helpers)
    }
}

const STAGES: usize = Stage::ALL.len();
/// A seat, then each wait.
const KINDS: usize = 1 + Wait::ALL.len();
const SEAT: u8 = 0;
/// Intervals a thread holds before it lays them over the timeline.
const BUFFER: usize = 4096;

/// One stage's thread-seconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StageIdle {
    pub stage: Stage,
    /// The calling thread's time in the stage.
    pub wall: Duration,
    /// Seat-seconds of the threads spawned beside it.
    pub seated: Duration,
    /// Seconds in each wait, over every thread, indexed as [`Wait::ALL`].
    pub waits: [Duration; Wait::ALL.len()],
}

fn signed(d: Duration) -> i128 {
    d.as_nanos() as i128
}

impl StageIdle {
    pub fn wait(&self, wait: Wait) -> Duration {
        self.waits[wait as usize]
    }

    pub fn waiting(&self) -> Duration {
        self.waits.iter().sum()
    }

    pub fn available_ns(&self, workers: usize) -> i128 {
        signed(self.wall) * workers as i128
    }

    pub fn busy_ns(&self) -> i128 {
        signed(self.wall) + signed(self.seated) - signed(self.waiting())
    }

    /// Thread-nanoseconds no thread existed to use; negative when more than `workers` threads
    /// were alive.
    pub fn empty_ns(&self, workers: usize) -> i128 {
        signed(self.wall) * (workers as i128 - 1) - signed(self.seated)
    }

    pub fn idle_ns(&self, workers: usize) -> i128 {
        self.empty_ns(workers) + signed(self.waiting())
    }

    /// The wall for which the seats beside the calling thread had nothing to do.
    pub fn one_thread(&self, workers: usize) -> Duration {
        if workers < 2 {
            return self.wall;
        }
        let unused = self.empty_ns(workers) + signed(self.wait(Wait::Work));
        Duration::from_nanos((unused.max(0) / (workers as i128 - 1)) as u64)
    }
}

/// What [`finish`] returns: every stage the call entered, in [`Stage::ALL`]'s order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Report {
    pub workers: usize,
    /// From [`start`] to [`finish`]; the stages' walls sum to it.
    pub wall: Duration,
    pub stages: Vec<StageIdle>,
    /// #2627: each stage's wall by the number of threads computing; empty unless the recording
    /// was opened with [`start_levels`].
    pub levels: Vec<StageLevels>,
}

/// #2627: one stage's wall by how many threads compute, from a sweep over every seat, wait and
/// span of the call. A thread computes while it is alive and in no wait. All in nanoseconds;
/// "thread-ns" sums over threads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StageLevels {
    pub stage: Stage,
    /// Wall with exactly `k` threads computing, at index `k`; the last index also holds more.
    pub levels: Vec<u64>,
    /// Of `levels[1]`: the one thread is the calling thread.
    pub alone_root: u64,
    /// Of `levels[1]`: the one thread is reducing a row's tail ([`Span::Tail`]).
    pub alone_tail: u64,
    /// Thread-ns the other threads spend in each wait while one computes, as [`Wait::ALL`].
    pub alone_waits: [u64; Wait::ALL.len()],
    /// Thread-ns of [`Span::Guarded`] while one computes.
    pub alone_guarded: u64,
    /// Wall in which some thread computes and every computing thread is in a tail.
    pub tail_only: u64,
    /// Thread-ns of computing inside a tail.
    pub tail_compute: u64,
    /// Thread-ns of [`Span::Guarded`].
    pub guarded: u64,
}

/// A thread's open intervals during the sweep.
#[derive(Clone, Copy, Default)]
struct Open {
    seat: u32,
    waits: [u32; Wait::ALL.len()],
    spans: [u32; Span::ALL.len()],
}

impl Open {
    fn computing(&self) -> bool {
        self.seat > 0 && self.waits.iter().all(|&w| w == 0)
    }
}

/// What the sweep counts over every thread at one instant.
#[derive(Default)]
struct Count {
    computing: u64,
    tails: u64,
    root: bool,
    waiting: [u64; Wait::ALL.len()],
    guarded: u64,
}

impl Count {
    fn apply(&mut self, thread: usize, open: &Open, add: bool) {
        let step = |n: &mut u64| if add { *n += 1 } else { *n -= 1 };
        if open.computing() {
            step(&mut self.computing);
            if open.spans[Span::Tail as usize] > 0 {
                step(&mut self.tails);
            }
            if thread == 0 {
                self.root = add;
            }
        }
        if open.seat > 0 {
            for (n, &w) in self.waiting.iter_mut().zip(&open.waits) {
                if w > 0 {
                    step(n);
                }
            }
            if open.spans[Span::Guarded as usize] > 0 {
                step(&mut self.guarded);
            }
        }
    }
}

/// Lays every logged interval, with its thread, over the timeline. Thread 0 is the calling
/// thread, alive from 0 to `end`.
fn sweep(
    timeline: &[(u64, Stage)],
    end: u64,
    log: &[(u64, u64, u8, u32)],
    workers: usize,
) -> Vec<StageLevels> {
    // (time, thread, kind, opens); a stage change has thread `u32::MAX` and its stage as kind.
    let mut events: Vec<(u64, u32, u8, bool)> = Vec::with_capacity(2 * log.len() + timeline.len());
    events.extend(
        timeline
            .iter()
            .map(|&(at, stage)| (at, u32::MAX, stage as u8, true)),
    );
    for &(from, to, kind, thread) in log {
        events.push((from.min(end), thread, kind, true));
        events.push((to.min(end), thread, kind, false));
    }
    events.sort_by_key(|e| e.0);
    let threads = log.iter().map(|l| l.3 as usize + 1).max().unwrap_or(1);
    let mut open = vec![Open::default(); threads];
    open[0].seat = 1;
    let mut count = Count::default();
    count.apply(0, &open[0], true);
    let blank = |stage| StageLevels {
        stage,
        levels: vec![0; workers + 2],
        alone_root: 0,
        alone_tail: 0,
        alone_waits: [0; Wait::ALL.len()],
        alone_guarded: 0,
        tail_only: 0,
        tail_compute: 0,
        guarded: 0,
    };
    let mut out: Vec<StageLevels> = Stage::ALL.into_iter().map(blank).collect();
    let mut stage = Stage::Other as usize;
    let mut now = 0;
    let tally = |s: &mut StageLevels, count: &Count, dt: u64| {
        let level = (count.computing as usize).min(workers + 1);
        s.levels[level] += dt;
        if count.computing == 1 {
            s.alone_root += if count.root { dt } else { 0 };
            s.alone_tail += count.tails * dt;
            for (sum, &n) in s.alone_waits.iter_mut().zip(&count.waiting) {
                *sum += n * dt;
            }
            s.alone_guarded += count.guarded * dt;
        }
        if count.computing > 0 && count.tails == count.computing {
            s.tail_only += dt;
        }
        s.tail_compute += count.tails * dt;
        s.guarded += count.guarded * dt;
    };
    for &(at, thread, kind, opens) in &events {
        if at > now {
            tally(&mut out[stage], &count, at - now);
            now = at;
        }
        if thread == u32::MAX {
            stage = kind as usize;
            continue;
        }
        let t = thread as usize;
        count.apply(t, &open[t], false);
        let slot = match kind as usize {
            0 => &mut open[t].seat,
            k if k < KINDS => &mut open[t].waits[k - 1],
            k => &mut open[t].spans[k - KINDS],
        };
        if opens {
            *slot += 1;
        } else {
            *slot -= 1;
        }
        count.apply(t, &open[t], true);
    }
    if end > now {
        tally(&mut out[stage], &count, end - now);
    }
    out.retain(|s| s.levels.iter().any(|&ns| ns > 0));
    out
}

impl Report {
    pub fn available_ns(&self) -> i128 {
        signed(self.wall) * self.workers as i128
    }

    pub fn busy_ns(&self) -> i128 {
        self.stages.iter().map(StageIdle::busy_ns).sum()
    }

    pub fn idle_ns(&self) -> i128 {
        self.stages.iter().map(|s| s.idle_ns(self.workers)).sum()
    }

    /// Seconds of the waits that spin, which a CPU clock counts as used.
    pub fn spinning(&self) -> Duration {
        let spun = |s: &StageIdle| -> Duration {
            let spins = Wait::ALL.iter().filter(|w| w.spins());
            spins.map(|&w| s.wait(w)).sum()
        };
        self.stages.iter().map(spun).sum()
    }

    /// The stages by [`StageIdle::one_thread`], largest first.
    pub fn one_thread_terms(&self) -> Vec<(Stage, Duration)> {
        let mut terms: Vec<_> = self
            .stages
            .iter()
            .map(|s| (s.stage, s.one_thread(self.workers)))
            .collect();
        terms.sort_by_key(|&(_, alone)| std::cmp::Reverse(alone));
        terms
    }
}

struct Shared {
    origin: Instant,
    workers: usize,
    /// The armed thread's stage changes, as nanoseconds since `origin`, in order. A change is
    /// stamped under the lock, so an interval that ended before a reader took the lock lies
    /// wholly in what the reader sees.
    timeline: Mutex<Vec<(u64, Stage)>>,
    sums: Mutex<[[u64; KINDS]; STAGES]>,
    /// #2627: every interval with its thread, kept for [`sweep`]; `None` without levels.
    log: Option<Mutex<Vec<(u64, u64, u8, u32)>>>,
    /// The next thread's number; the armed thread is 0.
    threads: AtomicU32,
}

impl Shared {
    fn now(&self) -> u64 {
        self.origin.elapsed().as_nanos() as u64
    }

    fn mark(&self, stage: Stage) {
        let mut timeline = self.timeline.lock().expect("the timeline");
        timeline.push((self.now(), stage));
    }

    /// Lays `intervals` over the timeline and adds each overlap to its stage.
    fn fold(&self, thread: u32, intervals: &mut Vec<(u64, u64, u8)>) {
        if intervals.is_empty() {
            return;
        }
        if let Some(log) = &self.log {
            let mut log = log.lock().expect("the log");
            log.extend(
                intervals
                    .iter()
                    .map(|&(from, to, kind)| (from, to, kind, thread)),
            );
        }
        let timeline = self.timeline.lock().expect("the timeline");
        let mut sums = self.sums.lock().expect("the sums");
        for (from, to, kind) in intervals.drain(..) {
            if kind as usize >= KINDS {
                continue;
            }
            let first = timeline.partition_point(|&(at, _)| at <= from).max(1) - 1;
            for (k, &(at, stage)) in timeline.iter().enumerate().skip(first) {
                if at >= to {
                    break;
                }
                let end = timeline.get(k + 1).map_or(u64::MAX, |next| next.0);
                let overlap = to.min(end).saturating_sub(from.max(at));
                sums[stage as usize][kind as usize] += overlap;
            }
        }
    }
}

struct Local {
    shared: Arc<Shared>,
    /// Only the armed thread moves the timeline.
    root: bool,
    thread: u32,
    stage: Stage,
    intervals: Vec<(u64, u64, u8)>,
}

impl Local {
    fn push(&mut self, from: u64, to: u64, kind: u8) {
        self.intervals.push((from, to, kind));
        if self.intervals.len() >= BUFFER {
            self.shared.fold(self.thread, &mut self.intervals);
        }
    }
}

thread_local! {
    static LOCAL: RefCell<Option<Local>> = const { RefCell::new(None) };
}

/// Arms the calling thread for a call on `workers` workers, in [`Stage::Other`]. Replaces a
/// recording already open on this thread.
pub fn start(workers: usize) {
    arm(workers, false);
}

/// #2627: [`start`], keeping every interval so that [`finish`] also reports
/// [`Report::levels`].
pub fn start_levels(workers: usize) {
    arm(workers, true);
}

fn arm(workers: usize, levels: bool) {
    let shared = Arc::new(Shared {
        origin: Instant::now(),
        workers: workers.max(1),
        timeline: Mutex::new(vec![(0, Stage::Other)]),
        sums: Mutex::new([[0; KINDS]; STAGES]),
        log: levels.then(|| Mutex::new(Vec::new())),
        threads: AtomicU32::new(1),
    });
    LOCAL.set(Some(Local {
        shared,
        root: true,
        thread: 0,
        stage: Stage::Other,
        intervals: Vec::new(),
    }));
}

/// Ends the recording [`start`] opened on this thread. `None` when there is none. Threads
/// spawned inside the recording must have been joined, as every `util::team` team is.
pub fn finish() -> Option<Report> {
    let mut local = LOCAL.take().filter(|local| local.root)?;
    let shared = local.shared.clone();
    let end = shared.now();
    shared.fold(0, &mut local.intervals);
    let timeline = shared.timeline.lock().expect("the timeline");
    let sums = shared.sums.lock().expect("the sums");
    let mut walls = [0u64; STAGES];
    for (k, &(at, stage)) in timeline.iter().enumerate() {
        let next = timeline.get(k + 1).map_or(end, |next| next.0);
        walls[stage as usize] += next.min(end).saturating_sub(at);
    }
    let stages = Stage::ALL
        .into_iter()
        .filter(|&stage| walls[stage as usize] > 0 || sums[stage as usize] != [0; KINDS])
        .map(|stage| {
            let row = &sums[stage as usize];
            StageIdle {
                stage,
                wall: Duration::from_nanos(walls[stage as usize]),
                seated: Duration::from_nanos(row[SEAT as usize]),
                waits: std::array::from_fn(|w| Duration::from_nanos(row[1 + w])),
            }
        })
        .collect();
    let levels = shared.log.as_ref().map_or_else(Vec::new, |log| {
        sweep(
            &timeline,
            end,
            &log.lock().expect("the log"),
            shared.workers,
        )
    });
    Some(Report {
        workers: shared.workers,
        wall: Duration::from_nanos(end),
        stages,
        levels,
    })
}

/// Restores the stage it replaced when dropped.
pub(crate) struct StageGuard(Option<Stage>);

impl Drop for StageGuard {
    fn drop(&mut self) {
        if let Some(previous) = self.0 {
            enter(previous);
        }
    }
}

/// Moves the armed thread into `stage` until the guard drops. Nothing on any other thread.
pub(crate) fn stage(stage: Stage) -> StageGuard {
    let previous = LOCAL.with_borrow(|local| local.as_ref().filter(|l| l.root).map(|l| l.stage));
    if previous.is_some() {
        enter(stage);
    }
    StageGuard(previous)
}

/// Moves the armed thread into `stage`, inside a [`stage`] guard that will restore what it
/// replaced. Nothing on any other thread.
pub(crate) fn enter(stage: Stage) {
    LOCAL.with_borrow_mut(|local| {
        if let Some(local) = local.as_mut().filter(|l| l.root) {
            if local.stage != stage {
                local.stage = stage;
                local.shared.mark(stage);
            }
        }
    });
}

/// Records the time to its drop as a wait of the thread that made it.
pub(crate) struct WaitGuard(Option<(u64, Wait)>);

impl Drop for WaitGuard {
    fn drop(&mut self) {
        let Some((from, wait)) = self.0 else { return };
        LOCAL.with_borrow_mut(|local| {
            if let Some(local) = local.as_mut() {
                let to = local.shared.now();
                local.push(from, to, 1 + wait as u8);
            }
        });
    }
}

pub(crate) fn wait(wait: Wait) -> WaitGuard {
    WaitGuard(LOCAL.with_borrow(|local| local.as_ref().map(|l| (l.shared.now(), wait))))
}

/// #2627: records the time to its drop as a span of the thread that made it. Only a recording
/// with levels keeps spans.
pub(crate) struct SpanGuard(Option<(u64, Span)>);

impl Drop for SpanGuard {
    fn drop(&mut self) {
        let Some((from, span)) = self.0 else { return };
        LOCAL.with_borrow_mut(|local| {
            if let Some(local) = local.as_mut() {
                let to = local.shared.now();
                local.push(from, to, (KINDS + span as usize) as u8);
            }
        });
    }
}

pub(crate) fn span(span: Span) -> SpanGuard {
    SpanGuard(LOCAL.with_borrow(|local| {
        let local = local.as_ref().filter(|l| l.shared.log.is_some())?;
        Some((local.shared.now(), span))
    }))
}

/// Closes a spawned thread's seat, also when its closure unwinds.
struct Seat(u64);

impl Drop for Seat {
    fn drop(&mut self) {
        if let Some(mut local) = LOCAL.take() {
            let to = local.shared.now();
            local.intervals.push((self.0, to, SEAT));
            local.shared.fold(local.thread, &mut local.intervals);
        }
    }
}

/// Wraps a closure `util::team` is about to spawn: under a recording, the new thread joins it
/// and records its seat.
pub(crate) fn enlist<T, F: FnOnce() -> T + Send>(f: F) -> impl FnOnce() -> T + Send {
    let shared = LOCAL.with_borrow(|local| local.as_ref().map(|l| l.shared.clone()));
    move || {
        let _seat = shared.map(|shared| {
            let from = shared.now();
            let thread = shared.threads.fetch_add(1, Relaxed);
            LOCAL.set(Some(Local {
                shared,
                root: false,
                thread,
                stage: Stage::Other,
                intervals: Vec::new(),
            }));
            Seat(from)
        });
        f()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::katsura,
            sigf4::{sig_f4_reported, SigF4Options},
        },
        util::team,
        MonomialOrder,
    };
    use std::thread::sleep;

    const MS: Duration = Duration::from_millis(1);

    fn near(got: Duration, want: Duration, slack: Duration) -> bool {
        got + slack >= want && got <= want + slack
    }

    fn row(report: &Report, stage: Stage) -> StageIdle {
        *report
            .stages
            .iter()
            .find(|s| s.stage == stage)
            .unwrap_or_else(|| panic!("{stage:?} was entered"))
    }

    /// Busy plus idle is wall times workers in every stage, and the stages' walls sum to the call's.
    #[test]
    fn the_stages_account_for_every_thread_second() {
        start(3);
        for stage_now in [Stage::Symbolic, Stage::Cascade, Stage::Symbolic] {
            let _stage = stage(stage_now);
            team::run(3, |_| sleep(5 * MS));
        }
        let report = finish().expect("a recording was open");
        let walls: Duration = report.stages.iter().map(|s| s.wall).sum();
        assert_eq!(walls, report.wall);
        for s in &report.stages {
            assert_eq!(s.busy_ns() + s.idle_ns(3), s.available_ns(3), "{s:?}");
        }
        assert_eq!(report.busy_ns() + report.idle_ns(), report.available_ns());
    }

    /// A wait that spans a stage change is charged to each stage for the part that fell in it.
    #[test]
    fn a_wait_is_split_at_a_stage_change() {
        let shared = Shared {
            origin: Instant::now(),
            workers: 2,
            timeline: Mutex::new(vec![
                (0, Stage::Select),
                (10, Stage::SymbolicScan),
                (25, Stage::Select),
            ]),
            sums: Mutex::new([[0; KINDS]; STAGES]),
            log: None,
            threads: AtomicU32::new(1),
        };
        let kind = 1 + Wait::Work as u8;
        shared.fold(0, &mut vec![(5, 30, kind), (10, 25, SEAT)]);
        let sums = shared.sums.lock().unwrap();
        assert_eq!(sums[Stage::Select as usize][kind as usize], 10);
        assert_eq!(sums[Stage::SymbolicScan as usize][kind as usize], 15);
        assert_eq!(sums[Stage::SymbolicScan as usize][SEAT as usize], 15);
        assert_eq!(sums[Stage::Select as usize][SEAT as usize], 0);
    }

    /// Without a recording the marks do nothing, and a helper thread's marks never move the timeline.
    #[test]
    fn marks_are_inert_off_the_armed_thread() {
        assert!(finish().is_none());
        drop(stage(Stage::Cascade));
        drop(wait(Wait::Join));
        start(2);
        team::run(2, |member| {
            if member == 1 {
                enter(Stage::Cascade);
                drop(stage(Stage::Settle));
            }
            sleep(5 * MS);
        });
        let report = finish().expect("a recording was open");
        assert_eq!(report.stages.len(), 1);
        assert_eq!(report.stages[0].stage, Stage::Other);
        assert!(finish().is_none());
    }

    /// On a small row at three workers the marks reproduce the engine's own stage clocks, every
    /// stage's busy share lies between zero and one, the team stages have seats and the
    /// pair insertion follows the selected route, and the basis is the one an unrecorded call returns.
    #[test]
    fn a_signature_call_is_accounted_by_stage() {
        let system = katsura::<8, Zp32003>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = SigF4Options {
            workers: 3,
            parallel_cascade: true,
            measure_stages: true,
            ..SigF4Options::default()
        };
        let (plain, _) = sig_f4_reported(&system, order, &options);
        start(3);
        let (recorded, s) = sig_f4_reported(&system, order, &options);
        let report = finish().expect("a recording was open");
        assert_eq!(plain.unwrap(), recorded.unwrap());

        let slack = |clock: Duration| clock / 10 + 3 * MS;
        assert!(near(report.wall, s.total, slack(s.total)), "{report:?}");
        let wall = |stages: &[Stage]| -> Duration {
            let entered = report.stages.iter().filter(|r| stages.contains(&r.stage));
            entered.map(|r| r.wall).sum()
        };
        let parts = [
            (
                "bookkeeping",
                wall(&[Stage::Select, Stage::Insert]),
                s.bookkeeping,
            ),
            (
                "symbolic",
                wall(&[
                    Stage::Symbolic,
                    Stage::SymbolicScan,
                    Stage::SymbolicMerge,
                    Stage::SymbolicFix,
                    Stage::SymbolicSearch,
                    Stage::SymbolicOrder,
                ]),
                s.symbolic,
            ),
            ("setup", wall(&[Stage::Setup]), s.elimination_setup),
            ("phase A", wall(&[Stage::PhaseA]), s.claim_phase_a),
            ("cascade", wall(&[Stage::Cascade]), s.claim_cascade),
            ("settle", wall(&[Stage::Settle]), s.elimination_settle),
            (
                "elimination",
                wall(&[
                    Stage::Setup,
                    Stage::PhaseA,
                    Stage::Cascade,
                    Stage::Promoted,
                    Stage::Prereduce,
                    Stage::SerialPass,
                    Stage::Settle,
                ]),
                s.elimination,
            ),
            (
                "interreduction",
                wall(&[Stage::Interreduction, Stage::InterreductionSweep]),
                s.interreduction,
            ),
        ];
        for (name, marked, clocked) in parts {
            assert!(
                near(marked, clocked, slack(clocked)),
                "{name}: {marked:?} against {clocked:?}"
            );
        }

        let walls: Duration = report.stages.iter().map(|r| r.wall).sum();
        assert_eq!(walls, report.wall);
        for r in &report.stages {
            let tolerance = signed(3 * MS);
            assert!(r.busy_ns() >= -tolerance, "{r:?}");
            assert!(r.busy_ns() <= r.available_ns(3) + tolerance, "{r:?}");
            assert_eq!(r.busy_ns() + r.idle_ns(3), r.available_ns(3), "{r:?}");
        }
        assert!(!s.claim_phase_a.is_zero() && !s.symbolic.is_zero() && !s.bookkeeping.is_zero());
        assert!(!row(&report, Stage::PhaseA).seated.is_zero());
        assert_eq!(row(&report, Stage::Select).seated, Duration::ZERO);
        if s.pairs_team_blocks == 0 {
            assert_eq!(row(&report, Stage::Insert).seated, Duration::ZERO);
        } else {
            assert!(!row(&report, Stage::Insert).seated.is_zero());
        }
    }

    /// The sweep charges each instant to its stage by the number of threads computing, and
    /// tells a lone thread in a tail from a lone calling thread.
    #[test]
    fn the_sweep_counts_computing_threads_by_stage() {
        let timeline = [(0, Stage::Select), (40, Stage::Cascade)];
        let wait = |w: Wait| 1 + w as u8;
        let span = |s: Span| (KINDS + s as usize) as u8;
        let log = [
            // Thread 1 is alive in 40..100, waits in 50..70 behind a guarded head.
            (40, 100, SEAT, 1),
            (50, 70, wait(Wait::Final), 1),
            (55, 70, span(Span::Guarded), 1),
            // Thread 2 is alive in 40..100 and in a tail in 60..90.
            (40, 100, SEAT, 2),
            (60, 90, span(Span::Tail), 2),
            // The calling thread joins in 45..100.
            (45, 100, wait(Wait::Join), 0),
        ];
        let levels = sweep(&timeline, 100, &log, 3);
        let select = &levels[0];
        assert_eq!(
            (select.stage, select.levels[1], select.alone_root),
            (Stage::Select, 40, 40)
        );
        let cascade = &levels[1];
        assert_eq!(cascade.stage, Stage::Cascade);
        // 40..45 three compute; 45..50 and 70..100 two; 50..70 thread 2 alone.
        assert_eq!(cascade.levels, vec![0, 20, 35, 5, 0]);
        assert_eq!((cascade.alone_root, cascade.alone_tail), (0, 10));
        assert_eq!(cascade.alone_waits[Wait::Final as usize], 20);
        assert_eq!(cascade.alone_waits[Wait::Join as usize], 20);
        assert_eq!((cascade.alone_guarded, cascade.guarded), (15, 15));
        // 60..70 the only computing thread is in a tail.
        assert_eq!((cascade.tail_only, cascade.tail_compute), (10, 30));
    }

    /// A recording opened with levels reports walls that sum to each stage's, and one opened
    /// without reports none.
    #[test]
    fn levels_partition_each_stage_wall() {
        start(3);
        team::run(3, |_| sleep(2 * MS));
        assert!(finish().expect("open").levels.is_empty());
        start_levels(3);
        for stage_now in [Stage::Symbolic, Stage::Cascade] {
            let _stage = stage(stage_now);
            team::run(3, |i| {
                let _tail = span(Span::Tail);
                let _wait = (i == 1).then(|| wait(Wait::Final));
                sleep(5 * MS);
            });
        }
        let report = finish().expect("a recording was open");
        assert_eq!(report.levels.len(), report.stages.len());
        for (levels, idle) in report.levels.iter().zip(&report.stages) {
            assert_eq!(levels.stage, idle.stage);
            let wall: u64 = levels.levels.iter().sum();
            assert_eq!(wall as u128, idle.wall.as_nanos(), "{levels:?}");
        }
        let cascade = report
            .levels
            .iter()
            .find(|l| l.stage == Stage::Cascade)
            .expect("entered");
        assert!(cascade.levels[2] >= 4_000_000, "{cascade:?}");
        assert!(cascade.tail_only >= 4_000_000, "{cascade:?}");
    }
}
