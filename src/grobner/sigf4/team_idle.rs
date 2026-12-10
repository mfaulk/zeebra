//! #1798's instrument: where a call's thread-seconds go, by stage.
//!
//! [`start`] arms the calling thread. From then until [`finish`], that thread's stage marks
//! (`stage`, `enter`) cut the call into a timeline, every thread spawned through
//! `util::team` records the interval it was alive (its seat), and every instrumented wait
//! records the interval it lasted. Each interval is laid over the timeline, so a helper that
//! waits through three stages is charged to each for the part that fell in it.
//!
//! For a stage of wall `W` on `w` workers, with `S` the seat-seconds of spawned threads and `Q`
//! the seconds every thread spent in a wait:
//!
//! - available = `W × w`; busy = `W + S − Q`; idle = available − busy = `(W × (w − 1) − S) + Q`.
//! - The first idle term is the **empty seats**: thread-seconds no thread existed to use. It is
//!   `W × (w − 1)` for a stage that spawns nothing, and negative where a team of `w` runs
//!   beside a caller that only joins it, which that caller's join wait then cancels.
//! - The **one-thread seconds** of a stage are (empty seats + waits for work) ÷ `(w − 1)`: the
//!   wall for which the seats beside the caller had nothing to do.
//!
//! Busy is wall-clock, not CPU: a thread the scheduler has descheduled still counts as busy, and
//! a mutex wait is not separated from work. The waits that spin ([`Wait::spins`]) burn CPU, so
//! a process CPU clock reads about busy plus those.

use std::{
    cell::RefCell,
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};

/// A part of the signature route's call, as the calling thread passes through it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Stage {
    /// Everything no mark below covers: input preparation, the loop between batches, the tail.
    Other,
    /// Bookkeeping: selecting a batch's targets.
    Select,
    /// Bookkeeping: inserting a batch's new elements and making their pairs.
    Insert,
    /// The symbolic stage outside the four parts below: building pieces and rounds, appending a
    /// piece's rows, and every round the team does not read.
    Symbolic,
    /// The team's scan of a piece.
    SymbolicScan,
    /// The lookups a scan deferred, made on the calling thread.
    SymbolicMerge,
    /// Writing the merge's answers back into the scanned rows.
    SymbolicFix,
    /// The reducer searches of a round, on the calling thread.
    SymbolicSearch,
    /// Sorting the columns and renumbering every handle.
    SymbolicOrder,
    /// Building a batch's rows, pivot map and lane block.
    Setup,
    /// The claim elimination to its barrier.
    PhaseA,
    /// The claim elimination's cascade pass.
    Cascade,
    /// Reducing promoted rows against the cascade's rows.
    Promoted,
    /// Design 2's parallel pass before a serial pass.
    Prereduce,
    /// The rest of the elimination: the serial pass.
    SerialPass,
    /// Settling a batch's outcomes in signature order.
    Settle,
    /// Final interreduction outside its sweep: the closure, the ordering and the output rows.
    Interreduction,
    /// Final interreduction's sweep.
    InterreductionSweep,
}

impl Stage {
    pub const ALL: [Stage; 18] = [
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
    ];

    pub fn name(self) -> &'static str {
        match self {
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

/// Why a thread that exists is not working.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Wait {
    /// A helper with no phase to run: the calling thread is working alone.
    Work,
    /// A worker that finished phase A before the slowest did.
    Barrier,
    /// A cascade target waiting for every earlier target to announce its lead.
    Announcement,
    /// A cascade target waiting for an earlier target's final row.
    Final,
    /// The calling thread waiting for the symbolic helpers to finish a phase.
    Helpers,
    /// A thread joining the ones it spawned, with no work of its own left.
    Join,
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
    fn fold(&self, intervals: &mut Vec<(u64, u64, u8)>) {
        if intervals.is_empty() {
            return;
        }
        let timeline = self.timeline.lock().expect("the timeline");
        let mut sums = self.sums.lock().expect("the sums");
        for (from, to, kind) in intervals.drain(..) {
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
    stage: Stage,
    intervals: Vec<(u64, u64, u8)>,
}

impl Local {
    fn push(&mut self, from: u64, to: u64, kind: u8) {
        self.intervals.push((from, to, kind));
        if self.intervals.len() >= BUFFER {
            self.shared.fold(&mut self.intervals);
        }
    }
}

thread_local! {
    static LOCAL: RefCell<Option<Local>> = const { RefCell::new(None) };
}

/// Arms the calling thread for a call on `workers` workers, in [`Stage::Other`]. Replaces a
/// recording already open on this thread.
pub fn start(workers: usize) {
    let shared = Arc::new(Shared {
        origin: Instant::now(),
        workers: workers.max(1),
        timeline: Mutex::new(vec![(0, Stage::Other)]),
        sums: Mutex::new([[0; KINDS]; STAGES]),
    });
    LOCAL.set(Some(Local {
        shared,
        root: true,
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
    shared.fold(&mut local.intervals);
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
    Some(Report {
        workers: shared.workers,
        wall: Duration::from_nanos(end),
        stages,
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

/// Closes a spawned thread's seat, also when its closure unwinds.
struct Seat(u64);

impl Drop for Seat {
    fn drop(&mut self) {
        if let Some(mut local) = LOCAL.take() {
            let to = local.shared.now();
            local.intervals.push((self.0, to, SEAT));
            local.shared.fold(&mut local.intervals);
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
            LOCAL.set(Some(Local {
                shared,
                root: false,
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

    /// A known split: 60 ms alone, then a team of four working 80 ms with one member waiting 50 ms of it.
    #[test]
    fn a_known_split_is_read_back() {
        start(4);
        {
            let _stage = stage(Stage::Select);
            sleep(60 * MS);
        }
        {
            let _stage = stage(Stage::PhaseA);
            team::run(4, |member| {
                if member == 2 {
                    let waiting = wait(Wait::Barrier);
                    sleep(50 * MS);
                    drop(waiting);
                    sleep(30 * MS);
                } else {
                    sleep(80 * MS);
                }
            });
        }
        let report = finish().expect("a recording was open");
        let slack = 25 * MS;

        let alone = row(&report, Stage::Select);
        assert!(near(alone.wall, 60 * MS, slack), "{alone:?}");
        assert_eq!(alone.seated, Duration::ZERO);
        assert_eq!(alone.one_thread(4), alone.wall);
        assert_eq!(alone.idle_ns(4), 3 * signed(alone.wall));

        let team = row(&report, Stage::PhaseA);
        assert!(near(team.wall, 80 * MS, slack), "{team:?}");
        assert!(near(team.seated, 240 * MS, 3 * slack), "{team:?}");
        assert!(near(team.wait(Wait::Barrier), 50 * MS, slack), "{team:?}");
        assert!(team.one_thread(4) < slack, "{team:?}");
        let idle = Duration::from_nanos(team.idle_ns(4).max(0) as u64);
        assert!(near(idle, 50 * MS, 3 * slack), "{team:?}");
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
        start(2);
        let first = stage(Stage::SymbolicSearch);
        std::thread::scope(|scope| {
            let helper = team::spawn(scope, || {
                let _wait = wait(Wait::Work);
                sleep(80 * MS);
            });
            sleep(40 * MS);
            enter(Stage::SymbolicScan);
            team::join(helper);
        });
        drop(first);
        let report = finish().expect("a recording was open");
        let slack = 25 * MS;
        let search = row(&report, Stage::SymbolicSearch);
        let scan = row(&report, Stage::SymbolicScan);
        assert!(near(search.wait(Wait::Work), 40 * MS, slack), "{search:?}");
        assert!(near(scan.wait(Wait::Work), 40 * MS, slack), "{scan:?}");
        assert!(near(scan.wait(Wait::Join), 40 * MS, slack), "{scan:?}");
        assert!(near(search.one_thread(2), 40 * MS, slack), "{search:?}");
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
    /// bookkeeping has none, and the basis is the one an unrecorded call returns.
    #[test]
    fn a_signature_call_is_accounted_by_stage() {
        let system = katsura::<8, Zp32003>();
        let order = MonomialOrder::GradedReverseLexicographic;
        let options = SigF4Options {
            workers: 3,
            parallel_cascade: true,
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
        assert_eq!(row(&report, Stage::Insert).seated, Duration::ZERO);
    }
}
