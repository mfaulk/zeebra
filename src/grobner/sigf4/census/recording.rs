//! The log behind the census marks and the tally of one batch.

use super::Why;
use crate::grobner::team_idle;
use std::{
    cell::RefCell,
    sync::{
        atomic::{AtomicU64, Ordering::Relaxed},
        Arc, Mutex,
    },
    time::{Duration, Instant},
};

const SEAT: u8 = 0;
const LEAVE: u8 = 1;
const CLAIM: u8 = 2;
const RELEASE: u8 = 3;
const WAIT: u8 = 4;
const YIELD: u8 = 5;
const RESUME: u8 = 6;
const UNCLAIMED: u8 = 7;
const ANNOUNCED: u8 = 8;

/// The `claim::backoff` round at which a wait stops spinning and yields.
const YIELD_ROUND: u32 = 64;

#[derive(Clone, Copy, Debug)]
struct Event {
    /// Nanoseconds since the batch's origin.
    at: u64,
    kind: u8,
    value: u32,
}

/// One worker of one batch.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WorkerCensus {
    /// Nanoseconds in each state, indexed as [`BatchCensus::STATES`]; they sum to the batch's
    /// [`BatchCensus::wall_ns`].
    pub ns: [u64; BatchCensus::STATES.len()],
    pub claims: u64,
    /// Rows over its claims; a row a band gave back is counted again when retaken.
    pub rows: u64,
    /// Waits begun, as idle, announcement, final.
    pub waits: [u64; 3],
    /// `claim::backoff` rounds in those waits.
    pub rounds: [u64; 3],
    /// Nanoseconds computing in a claim before the claim's first wait: what a row taken out of
    /// rank order can do before it depends on a row that is not finished.
    pub prompt_ns: u64,
    /// Claims that never waited.
    pub unwaited_claims: u64,
    /// The first wait of each claim that waited, as announcement, final.
    pub first_waits: [u64; 2],
    /// Nanoseconds computing in a claim after a wait, by the wait they followed: announcement,
    /// final. With `prompt_ns` they sum to the compute.
    pub post_wait_ns: [u64; 2],
    /// Nanoseconds computing in a claim after every row of it has announced: the reduction of
    /// tails, which no later row's lead depends on.
    pub tail_ns: u64,
}

/// One ranked batch's cascade pass.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BatchCensus {
    pub targets: usize,
    pub columns: usize,
    pub workers: usize,
    pub promoted: usize,
    /// The schedule's own clocks, as its report has them.
    pub phase_a: Duration,
    pub cascade: Duration,
    /// From the first worker seated in the pass to the last one gone.
    pub wall_ns: u64,
    pub events: u64,
    /// What merging the logs cost the calling thread, after the pass.
    pub tally: Duration,
    /// `holders_ns[n]`: nanoseconds with exactly `n` workers inside a claim.
    pub holders_ns: Vec<u64>,
    /// `computing_ns[u][n]`: nanoseconds with exactly `n` workers computing, while no worker
    /// could have taken a row (`u = 0`) and while a row no worker held existed (`u = 1`).
    pub computing_ns: [Vec<u64>; 2],
    /// Thread-nanoseconds of waits inside a claim, split the same way.
    pub held_wait_ns: [u64; 2],
    /// Thread-nanoseconds of idle workers, split the same way.
    pub idle_wait_ns: [u64; 2],
    /// The time integral of the count of rows no worker holds.
    pub unclaimed_row_ns: u64,
    /// The wall by which waits the computing workers have behind them in their claims: none of
    /// them any, some an announcement wait only, some a final wait only, some of each.
    pub after_wait_wall_ns: [u64; 4],
    /// The wall in which some worker computes and every computing worker's claim has announced
    /// all its rows: the pass advances by tail reductions alone.
    pub tail_only_wall_ns: u64,
    pub per_worker: Vec<WorkerCensus>,
}

const OUT: usize = 0;
const TAKING: usize = 1;
const IDLE: usize = 2;
const COMPUTE: usize = 4;

impl BatchCensus {
    pub const STATES: [&'static str; 9] = [
        "out",
        "taking",
        "idle_spin",
        "idle_yield",
        "compute",
        "announcement_spin",
        "announcement_yield",
        "final_spin",
        "final_yield",
    ];
}

#[derive(Clone, Copy, Default)]
struct Cursor {
    seated: bool,
    holding: bool,
    wait: Option<Why>,
    yielding: bool,
    /// The claim in hand has waited.
    waited: bool,
    /// The kind of the claim's latest wait: 0 announcement, 1 final.
    latest: Option<usize>,
    /// Rows of the claim in hand that have not announced.
    unannounced: u32,
    since: u64,
}

impl Cursor {
    fn state(&self) -> usize {
        match (self.seated, self.wait, self.holding) {
            (false, _, _) => OUT,
            (_, Some(Why::Idle), _) => IDLE + usize::from(self.yielding),
            (_, Some(Why::Announcement), _) => COMPUTE + 1 + usize::from(self.yielding),
            (_, Some(Why::Final), _) => COMPUTE + 3 + usize::from(self.yielding),
            (_, None, true) => COMPUTE,
            (_, None, false) => TAKING,
        }
    }

    /// Whether this worker computes on a claim whose rows have all announced.
    fn in_tail(&self) -> bool {
        self.state() == COMPUTE && self.unannounced == 0
    }

    /// The kind of wait this worker's compute follows, when it computes after one.
    fn follows(&self) -> Option<usize> {
        (self.state() == COMPUTE).then_some(self.latest).flatten()
    }
}

fn why(value: u32) -> Why {
    match value {
        0 => Why::Idle,
        1 => Why::Announcement,
        _ => Why::Final,
    }
}

/// Lays every worker's log on one clock. `unclaimed` is the count of rows no worker holds
/// before the first event that states it.
fn tally(logs: &[Vec<Event>], workers: usize, unclaimed: usize) -> BatchCensus {
    let workers = workers.max(logs.len());
    let mut census = BatchCensus {
        workers,
        holders_ns: vec![0; workers + 1],
        computing_ns: [vec![0; workers + 1], vec![0; workers + 1]],
        per_worker: vec![WorkerCensus::default(); workers],
        ..BatchCensus::default()
    };
    // A stable sort keeps each worker's own order where two of its events share a nanosecond.
    let mut events: Vec<(Event, usize)> = logs
        .iter()
        .enumerate()
        .flat_map(|(w, log)| log.iter().map(move |&e| (e, w)))
        .collect();
    events.sort_by_key(|(e, _)| e.at);
    census.events = events.len() as u64;
    let of = |kind: u8| events.iter().filter(move |(e, _)| e.kind == kind);
    let (Some(start), Some(end)) = (
        of(SEAT).map(|(e, _)| e.at).min(),
        of(LEAVE).map(|(e, _)| e.at).max(),
    ) else {
        return census;
    };
    census.wall_ns = end - start;
    let mut cursors = vec![
        Cursor {
            since: start,
            ..Cursor::default()
        };
        workers
    ];
    // Workers inside a claim, computing, waiting inside a claim, and idle.
    let (mut holding, mut computing, mut held, mut idle) = (0usize, 0usize, 0u64, 0u64);
    let mut unclaimed = unclaimed as u64;
    let mut last = start;
    // Workers computing after an announcement wait and after a final wait.
    let mut after = [0usize; 2];
    // Workers computing on a claim whose rows have all announced.
    let mut tails = 0usize;
    let mut advance = |census: &mut BatchCensus,
                       to: u64,
                       team: (usize, usize, u64, u64),
                       rows: u64,
                       (after, tails): ([usize; 2], usize)| {
        let dt = to - last;
        if team.1 > 0 && tails == team.1 {
            census.tail_only_wall_ns += dt;
        }
        census.after_wait_wall_ns[usize::from(after[0] > 0) + 2 * usize::from(after[1] > 0)] += dt;
        last = to;
        let open = usize::from(rows > 0);
        census.holders_ns[team.0] += dt;
        census.computing_ns[open][team.1] += dt;
        census.held_wait_ns[open] += team.2 * dt;
        census.idle_wait_ns[open] += team.3 * dt;
        census.unclaimed_row_ns += rows * dt;
    };
    for &(event, w) in &events {
        let at = event.at.clamp(start, end);
        advance(
            &mut census,
            at,
            (holding, computing, held, idle),
            unclaimed,
            (after, tails),
        );
        if event.kind == UNCLAIMED {
            unclaimed = u64::from(event.value);
            continue;
        }
        let cursor = &mut cursors[w];
        let worker = &mut census.per_worker[w];
        let before = cursor.state();
        worker.ns[before] += at - cursor.since;
        if before == COMPUTE && !cursor.waited {
            worker.prompt_ns += at - cursor.since;
        }
        if cursor.in_tail() {
            worker.tail_ns += at - cursor.since;
            tails -= 1;
        }
        let followed = cursor.follows();
        if let Some(kind) = followed {
            worker.post_wait_ns[kind] += at - cursor.since;
            after[kind] -= 1;
        }
        cursor.since = at;
        match event.kind {
            SEAT => cursor.seated = true,
            LEAVE => {
                *cursor = Cursor {
                    since: at,
                    ..Cursor::default()
                }
            }
            CLAIM => {
                cursor.holding = true;
                cursor.waited = false;
                cursor.latest = None;
                cursor.unannounced = event.value;
                worker.claims += 1;
                worker.rows += u64::from(event.value);
            }
            RELEASE => {
                cursor.holding = false;
                worker.unwaited_claims += u64::from(!cursor.waited);
            }
            WAIT => {
                let why = why(event.value);
                cursor.wait = Some(why);
                cursor.yielding = false;
                worker.waits[why as usize] += 1;
                if cursor.holding && why != Why::Idle {
                    cursor.latest = Some(why as usize - 1);
                }
                if cursor.holding && !cursor.waited && why != Why::Idle {
                    cursor.waited = true;
                    worker.first_waits[why as usize - 1] += 1;
                }
            }
            YIELD => cursor.yielding = true,
            ANNOUNCED => cursor.unannounced = cursor.unannounced.saturating_sub(1),
            _ => {
                if let Some(why) = cursor.wait.take() {
                    worker.rounds[why as usize] += u64::from(event.value);
                }
                cursor.yielding = false;
            }
        }
        if let Some(kind) = cursor.follows() {
            after[kind] += 1;
        }
        tails += usize::from(cursor.in_tail());
        let after = cursor.state();
        let inside = |state: usize| state >= COMPUTE;
        let waits_inside = |state: usize| state > COMPUTE;
        let idles = |state: usize| state == IDLE || state == IDLE + 1;
        holding = holding + usize::from(inside(after)) - usize::from(inside(before));
        computing = computing + usize::from(after == COMPUTE) - usize::from(before == COMPUTE);
        held = held + u64::from(waits_inside(after)) - u64::from(waits_inside(before));
        idle = idle + u64::from(idles(after)) - u64::from(idles(before));
    }
    advance(
        &mut census,
        end,
        (holding, computing, held, idle),
        unclaimed,
        (after, tails),
    );
    for (cursor, worker) in cursors.iter().zip(&mut census.per_worker) {
        worker.ns[cursor.state()] += end - cursor.since;
    }
    census
}

struct Inner {
    origin: Instant,
    targets: usize,
    columns: usize,
    workers: usize,
    logs: Mutex<Vec<Vec<Event>>>,
}

struct Log {
    origin: Instant,
    events: Vec<Event>,
    waiting: bool,
    rounds: u32,
}

impl Log {
    fn push(&mut self, kind: u8, value: usize) {
        self.events.push(Event {
            at: self.origin.elapsed().as_nanos() as u64,
            kind,
            value: u32::try_from(value).unwrap_or(u32::MAX),
        });
    }
}

thread_local! {
    /// The seated worker's log.
    static LOG: RefCell<Option<Log>> = const { RefCell::new(None) };
    /// The armed thread's batches.
    static CALL: RefCell<Option<Vec<BatchCensus>>> = const { RefCell::new(None) };
}

fn log(kind: u8, value: usize) -> bool {
    LOG.with_borrow_mut(|log| log.as_mut().map(|log| log.push(kind, value)).is_some())
}

/// Arms the calling thread: every ranked batch it runs from here to [`finish`] is logged.
pub fn start() {
    CALL.set(Some(Vec::new()));
}

/// The batches since [`start`], in order. `None` when the thread was not armed.
pub fn finish() -> Option<Vec<BatchCensus>> {
    CALL.take()
}

/// One batch's log, or nothing when the batch is not ranked or its thread is not armed.
pub(crate) struct Batch(Option<Arc<Inner>>);

impl Batch {
    pub(crate) fn new(ranked: bool, targets: usize, columns: usize, workers: usize) -> Self {
        let armed = ranked && CALL.with_borrow(Option::is_some);
        Batch(armed.then(|| {
            Arc::new(Inner {
                origin: Instant::now(),
                targets,
                columns,
                workers,
                logs: Mutex::new(Vec::new()),
            })
        }))
    }

    /// Seats the calling worker in the cascade pass until the guard drops.
    pub(crate) fn seat(&self) -> SeatGuard {
        let inner = self.0.clone();
        if let Some(inner) = &inner {
            let mut log = Log {
                origin: inner.origin,
                events: Vec::with_capacity(1024),
                waiting: false,
                rounds: 0,
            };
            log.push(SEAT, 0);
            LOG.set(Some(log));
        }
        SeatGuard(inner)
    }

    /// Tallies the pass, on the thread that built the batch, once every worker has gone.
    pub(crate) fn finish(&self, phase_a: Duration, cascade: Duration, promoted: usize) {
        let Some(inner) = &self.0 else { return };
        let logs = std::mem::take(&mut *inner.logs.lock().expect("the logs"));
        let clock = Instant::now();
        let mut census = tally(&logs, inner.workers, inner.targets);
        census.targets = inner.targets;
        census.columns = inner.columns;
        census.promoted = promoted;
        census.phase_a = phase_a;
        census.cascade = cascade;
        census.tally = clock.elapsed();
        CALL.with_borrow_mut(|call| {
            if let Some(call) = call {
                call.push(census);
            }
        });
    }
}

pub(crate) struct SeatGuard(Option<Arc<Inner>>);

impl Drop for SeatGuard {
    fn drop(&mut self) {
        let Some(inner) = &self.0 else { return };
        if let Some(mut log) = LOG.take() {
            log.push(LEAVE, 0);
            inner.logs.lock().expect("the logs").push(log.events);
        }
    }
}

pub(crate) struct ClaimGuard(bool);

impl Drop for ClaimGuard {
    fn drop(&mut self) {
        if self.0 {
            log(RELEASE, 0);
        }
    }
}

/// The seated worker holds `rows` rows until the guard drops.
pub(crate) fn claim(rows: usize) -> ClaimGuard {
    ClaimGuard(log(CLAIM, rows))
}

pub(crate) struct WaitGuard {
    logged: bool,
    _stage: team_idle::WaitGuard,
}

impl Drop for WaitGuard {
    fn drop(&mut self) {
        if self.logged {
            LOG.with_borrow_mut(|log| {
                if let Some(log) = log {
                    log.waiting = false;
                    let rounds = log.rounds as usize;
                    log.push(RESUME, rounds);
                }
            });
        }
    }
}

/// The calling worker waits until the guard drops; the stage report's wait rides along.
pub(crate) fn wait(why: Why) -> WaitGuard {
    let logged = LOG.with_borrow_mut(|log| {
        log.as_mut()
            .map(|log| {
                log.waiting = true;
                log.rounds = 0;
                log.push(WAIT, why as usize);
            })
            .is_some()
    });
    WaitGuard {
        logged,
        _stage: team_idle::wait(why.team_idle()),
    }
}

/// One `claim::backoff` round of the wait in progress.
pub(crate) fn round() {
    LOG.with_borrow_mut(|log| {
        if let Some(log) = log.as_mut().filter(|log| log.waiting) {
            log.rounds = log.rounds.saturating_add(1);
            if log.rounds == YIELD_ROUND {
                log.push(YIELD, 0);
            }
        }
    });
}

/// Microseconds a wait sleeps in place of each yield; zero yields.
static SLEEP_US: AtomicU64 = AtomicU64::new(0);

/// Makes every cascade wait of this process sleep `micros` microseconds where it would yield,
/// from now on; zero restores the yield. The basis does not depend on it.
pub fn sleep_in_waits(micros: u64) {
    SLEEP_US.store(micros, Relaxed);
}

/// Sleeps in place of a yield when [`sleep_in_waits`] asked for it. True when it slept.
pub(crate) fn slept() -> bool {
    match SLEEP_US.load(Relaxed) {
        0 => false,
        micros => {
            std::thread::sleep(Duration::from_micros(micros));
            true
        }
    }
}

/// `rows` rows are held by no worker. Called under the rank order's lock, so the counts of
/// different workers are stamped in the order they were made.
pub(crate) fn unclaimed(rows: usize) {
    log(UNCLAIMED, rows);
}

/// A row of the claim in hand announced.
pub(crate) fn announced() {
    log(ANNOUNCED, 0);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::BabyBear,
        grobner::{
            benchmark_systems::{bilinear, BilinearSpec},
            sigf4::{sig_f4_reported, SigF4Options, SignatureTuning},
        },
        MonomialOrder, MultivariatePolynomial,
    };

    fn ranked_bilinear() -> (Vec<MultivariatePolynomial<6, BabyBear>>, SigF4Options) {
        let system = bilinear::<6, BabyBear>(&BilinearSpec {
            x_variables: 3,
            equations: 6,
            affine: true,
            support_per_mille: 1000,
            perturbation: 0,
            planted: true,
            seed: 2443,
        })
        .generators;
        let options = SigF4Options {
            tuning: SignatureTuning {
                ranked_cascade: true,
                ..SignatureTuning::default()
            },
            workers: 3,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        (system, options)
    }

    fn event(at: u64, kind: u8, value: u32) -> Event {
        Event { at, kind, value }
    }

    fn accounted(census: &BatchCensus) {
        let wall = census.wall_ns;
        assert_eq!(census.holders_ns.iter().sum::<u64>(), wall, "holders");
        let computing = |n: usize| census.computing_ns[0][n] + census.computing_ns[1][n];
        let team = census.workers;
        assert_eq!((0..=team).map(computing).sum::<u64>(), wall, "computing");
        for worker in &census.per_worker {
            assert_eq!(worker.ns.iter().sum::<u64>(), wall, "{worker:?}");
        }
        let over = |state: usize| census.per_worker.iter().map(|w| w.ns[state]).sum::<u64>();
        let weighted = (0..=team).map(|n| n as u64 * computing(n)).sum::<u64>();
        assert_eq!(weighted, over(COMPUTE), "compute seconds");
        let held: u64 = (COMPUTE..BatchCensus::STATES.len()).map(over).sum();
        let holders = census.holders_ns.iter().enumerate();
        assert_eq!(holders.map(|(n, ns)| n as u64 * ns).sum::<u64>(), held);
        assert_eq!(
            census.held_wait_ns.iter().sum::<u64>(),
            held - over(COMPUTE),
            "waits inside a claim"
        );
        assert_eq!(
            census.idle_wait_ns.iter().sum::<u64>(),
            over(IDLE) + over(IDLE + 1)
        );
    }

    /// Two hand-written logs tally to the state each worker was in at every nanosecond, with a
    /// wait cut at its yield and split by whether an unclaimed row existed.
    #[test]
    fn a_log_tallies_to_one_state_a_worker_at_every_instant() {
        let first = vec![
            event(0, SEAT, 0),
            event(10, UNCLAIMED, 4),
            event(10, CLAIM, 4),
            event(40, WAIT, Why::Final as u32),
            event(50, YIELD, 0),
            event(70, RESUME, 80),
            event(90, RELEASE, 0),
            event(90, UNCLAIMED, 0),
            event(90, WAIT, Why::Idle as u32),
            event(100, RESUME, 3),
            event(100, LEAVE, 0),
        ];
        let second = vec![
            event(5, SEAT, 0),
            event(20, UNCLAIMED, 0),
            event(20, CLAIM, 4),
            event(30, WAIT, Why::Announcement as u32),
            event(60, RESUME, 12),
            event(80, RELEASE, 0),
            event(80, UNCLAIMED, 1),
            event(85, LEAVE, 0),
        ];
        let census = tally(&[first, second], 3, 8);
        assert_eq!(
            (census.wall_ns, census.workers, census.events),
            (100, 3, 19)
        );
        accounted(&census);
        assert_eq!(census.per_worker[0].ns, [0, 10, 10, 0, 50, 0, 0, 10, 20]);
        assert_eq!(census.per_worker[1].ns, [20, 20, 0, 0, 30, 30, 0, 0, 0]);
        assert_eq!(census.per_worker[2].ns[OUT], 100);
        assert_eq!(census.per_worker[0].waits, [1, 0, 1]);
        assert_eq!(census.per_worker[0].rounds, [3, 0, 80]);
        assert_eq!(census.per_worker[1].rounds, [0, 12, 0]);
        assert_eq!(
            (census.per_worker[0].claims, census.per_worker[0].rows),
            (1, 4)
        );
        assert_eq!(
            (
                census.per_worker[0].prompt_ns,
                census.per_worker[1].prompt_ns
            ),
            (30, 10)
        );
        assert_eq!(census.per_worker[0].first_waits, [0, 1]);
        assert_eq!(census.per_worker[1].first_waits, [1, 0]);
        assert_eq!(census.per_worker[0].unwaited_claims, 0);
        assert_eq!(census.holders_ns, [20, 20, 60, 0]);
        // Rows are unclaimed to 20 and from 80 to 90.
        assert_eq!(census.computing_ns[1], [10, 20, 0, 0]);
        assert_eq!(census.computing_ns[0], [30, 20, 20, 0]);
        assert_eq!(census.held_wait_ns, [60, 0]);
        assert_eq!(census.idle_wait_ns, [10, 0]);
        assert_eq!(census.unclaimed_row_ns, 8 * 10 + 4 * 10 + 10);
    }

    /// A claim that never waits is all prompt compute and is counted as unwaited.
    #[test]
    fn a_claim_without_a_wait_is_prompt_throughout() {
        let log = vec![
            event(0, SEAT, 0),
            event(0, CLAIM, 1),
            event(7, RELEASE, 0),
            event(7, CLAIM, 1),
            event(9, WAIT, Why::Announcement as u32),
            event(12, RESUME, 1),
            event(20, RELEASE, 0),
            event(20, LEAVE, 0),
        ];
        let census = tally(&[log], 1, 2);
        accounted(&census);
        let worker = &census.per_worker[0];
        assert_eq!((worker.prompt_ns, worker.unwaited_claims), (9, 1));
        assert_eq!((worker.ns[COMPUTE], worker.first_waits), (17, [1, 0]));
        assert_eq!(worker.post_wait_ns, [8, 0]);
    }

    /// Compute is tail compute once every row of the claim has announced, and the wall is
    /// tail-only while no worker computes otherwise.
    #[test]
    fn compute_after_the_last_announcement_is_tail_compute() {
        let first = vec![
            event(0, SEAT, 0),
            event(0, CLAIM, 2),
            event(3, ANNOUNCED, 0),
            event(5, ANNOUNCED, 0),
            event(12, RELEASE, 0),
            event(12, CLAIM, 1),
            event(20, RELEASE, 0),
            event(20, LEAVE, 0),
        ];
        let second = vec![
            event(0, SEAT, 0),
            event(0, CLAIM, 1),
            event(2, WAIT, Why::Final as u32),
            event(8, RESUME, 1),
            event(10, ANNOUNCED, 0),
            event(20, RELEASE, 0),
            event(20, LEAVE, 0),
        ];
        let census = tally(&[first, second], 2, 0);
        accounted(&census);
        assert_eq!(
            (census.per_worker[0].tail_ns, census.per_worker[1].tail_ns),
            (7, 10)
        );
        // Tail-only: 5-8 (the first alone) and 10-12 (both in their tails).
        assert_eq!(census.tail_only_wall_ns, 5);
    }

    /// Compute after a wait is charged to the kind of the wait it followed, not the claim's first.
    #[test]
    fn compute_after_a_wait_is_split_by_the_wait_it_followed() {
        let log = vec![
            event(0, SEAT, 0),
            event(0, CLAIM, 1),
            event(4, WAIT, Why::Announcement as u32),
            event(6, RESUME, 1),
            event(11, WAIT, Why::Final as u32),
            event(15, RESUME, 1),
            event(22, RELEASE, 0),
            event(22, LEAVE, 0),
        ];
        let census = tally(&[log], 1, 1);
        accounted(&census);
        let worker = &census.per_worker[0];
        assert_eq!((worker.prompt_ns, worker.post_wait_ns), (4, [5, 7]));
        // 0-4 prompt, 4-6 and 11-15 waiting, 6-11 after the announcement, 15-22 after the final.
        assert_eq!(census.after_wait_wall_ns, [10, 5, 7, 0]);
        assert_eq!(worker.ns[COMPUTE], 16);
    }

    /// With sleeping waits on, a call returns the basis of a call that yields.
    #[test]
    fn sleeping_waits_keep_the_basis() {
        let (system, options) = ranked_bilinear();
        let order = MonomialOrder::GradedReverseLexicographic;
        let (plain, _) = sig_f4_reported(&system, order, &options);
        sleep_in_waits(20);
        let (slept, _) = sig_f4_reported(&system, order, &options);
        sleep_in_waits(0);
        assert_eq!(plain.unwrap(), slept.unwrap());
    }

    /// A log with no seat tallies to an empty census and not to a panic.
    #[test]
    fn an_empty_batch_tallies_to_nothing() {
        let census = tally(&[], 2, 0);
        assert_eq!(census.wall_ns, 0);
        accounted(&census);
    }

    /// An armed bilinear call at three workers logs its ranked batches, every one accounting
    /// for wall times workers, and returns the basis of an unarmed call.
    #[test]
    fn an_armed_call_accounts_for_every_ranked_batch_and_keeps_the_basis() {
        let (system, options) = ranked_bilinear();
        let order = MonomialOrder::GradedReverseLexicographic;
        assert!(finish().is_none());
        let (plain, _) = sig_f4_reported(&system, order, &options);
        start();
        let (armed, _) = sig_f4_reported(&system, order, &options);
        let batches = finish().expect("the thread was armed");
        assert!(finish().is_none());
        assert_eq!(plain.unwrap(), armed.unwrap());
        assert!(!batches.is_empty(), "the call ranks no batch");
        for census in &batches {
            accounted(census);
            assert!(census.workers <= 3 && census.per_worker.len() == census.workers);
            let rows: u64 = census.per_worker.iter().map(|w| w.rows).sum();
            assert!(
                rows >= (census.targets + census.promoted) as u64,
                "{census:?}"
            );
            assert!(census.wall_ns > 0 && census.events > 0);
        }
    }
}
