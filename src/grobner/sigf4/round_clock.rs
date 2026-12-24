//! #1960's count: where symbolic preprocessing's wall goes, round by round
//! (`docs/research/1960-symbolic-rounds.md`).
//!
//! [`start`] arms the calling thread. Until [`finish`], every batch's symbolic stage on that
//! thread is cut by the calling thread's laps into [`Part`]s, and each round keeps its own: a
//! lap charges the time since the one before it, so a batch's parts sum to its wall exactly.
//! The team's scans and fixes also add each worker's time inside the phase, the calling thread's
//! included, which is the phase's thread-seconds against its wall.
//!
//! Armed, a one-worker run takes the round loop too, with every round built on the shipped
//! lookups: the serial stage does the same searches and rows in the same order
//! (`Engine::symbolic_rounds`), and its first-in first-out closure has no rounds to clock.
//! Unarmed, the laps return at once and nothing is recorded.

use std::{
    cell::RefCell,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
    time::Instant,
};

pub use super::engine::RoundPart as Part;
use super::symbolic_team;

const PARTS: usize = Part::ALL.len();

impl Part {
    pub const ALL: [Part; 14] = [
        Part::Size,
        Part::Spawn,
        Part::Build,
        Part::Allocate,
        Part::Scan,
        Part::Merge,
        Part::Fix,
        Part::Append,
        Part::Serial,
        Part::Search,
        Part::Join,
        Part::Order,
        Part::Renumber,
        Part::Columns,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Part::Size => "size",
            Part::Spawn => "spawn",
            Part::Build => "build",
            Part::Allocate => "allocate",
            Part::Scan => "scan",
            Part::Merge => "merge",
            Part::Fix => "fix",
            Part::Append => "append",
            Part::Serial => "serial",
            Part::Search => "search",
            Part::Join => "join",
            Part::Order => "order",
            Part::Renumber => "renumber",
            Part::Columns => "columns",
        }
    }
}

/// How a round's rows were built.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Class {
    /// Read by the team, in pieces.
    Team,
    /// Fewer terms than the floor: built on the calling thread.
    UnderFloor,
    /// At least the floor's terms, but a row is not id-backed: built on the calling thread.
    Unreadable,
    /// At least the floor's terms and readable, on a team of one.
    OneWorker,
}

impl Class {
    pub const ALL: [Class; 4] = [
        Class::Team,
        Class::UnderFloor,
        Class::Unreadable,
        Class::OneWorker,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Class::Team => "team",
            Class::UnderFloor => "under_floor",
            Class::Unreadable => "unreadable",
            Class::OneWorker => "one_worker",
        }
    }
}

/// One round: the targets' rows (round 0) or the rows of the reducers the round before found,
/// then the searches of the columns it was first to hold.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Round {
    pub rows: usize,
    /// Terms the round's rows multiply; a reducer row's lead is not one.
    pub terms: usize,
    /// Every row id-backed, so the team may read it.
    pub readable: bool,
    /// Pieces the team read; zero for a round built on the calling thread.
    pub pieces: usize,
    /// Columns this round was first to hold.
    pub columns: usize,
    /// The calling thread's nanoseconds, indexed as [`Part::ALL`].
    pub nanos: [u64; PARTS],
    /// Every worker's nanoseconds inside the phase, indexed as [`Part::ALL`]: [`Part::Scan`] and
    /// [`Part::Fix`] only.
    pub team_nanos: [u64; PARTS],
}

impl Round {
    pub fn class(&self, floor: usize) -> Class {
        if self.pieces > 0 {
            Class::Team
        } else if self.terms < floor.max(1) {
            Class::UnderFloor
        } else if !self.readable {
            Class::Unreadable
        } else {
            Class::OneWorker
        }
    }

    pub fn nanos(&self, part: Part) -> u64 {
        self.nanos[part as usize]
    }

    pub fn team_nanos(&self, part: Part) -> u64 {
        self.team_nanos[part as usize]
    }

    pub fn wall_nanos(&self) -> u64 {
        self.nanos.iter().sum()
    }
}

/// One batch's symbolic stage.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Batch {
    pub workers: usize,
    /// The round floor the batch ran under, in terms.
    pub floor: usize,
    pub rounds: Vec<Round>,
    /// The calling thread's nanoseconds after the last round, indexed as [`Part::ALL`]:
    /// [`Part::Join`], [`Part::Order`], [`Part::Renumber`] and [`Part::Columns`].
    pub tail: [u64; PARTS],
    /// The stage's wall: the rounds' nanoseconds plus the tail's.
    pub wall_nanos: u64,
    /// Matrix rows, targets and reducers.
    pub rows: usize,
}

impl Batch {
    pub fn tail_nanos(&self, part: Part) -> u64 {
        self.tail[part as usize]
    }

    pub fn columns(&self) -> usize {
        self.rounds.iter().map(|r| r.columns).sum()
    }
}

/// A stage in progress on the armed thread.
struct Open {
    workers: usize,
    last: Instant,
    begun: Instant,
    rounds: Vec<Round>,
    /// Laps since the last round closed.
    nanos: [u64; PARTS],
    team_nanos: [u64; PARTS],
    pieces: usize,
    columns: usize,
}

#[derive(Default)]
struct Armed {
    open: Option<Open>,
    batches: Vec<Batch>,
}

thread_local! {
    static ARMED: RefCell<Option<Armed>> = const { RefCell::new(None) };
}

/// Arms the calling thread, dropping what an earlier recording on it held.
pub fn start() {
    ARMED.set(Some(Armed::default()));
}

/// Disarms the calling thread: every batch since [`start`], in order. Empty when not armed.
pub fn finish() -> Vec<Batch> {
    ARMED.take().map_or_else(Vec::new, |armed| armed.batches)
}

pub(super) fn armed() -> bool {
    ARMED.with_borrow(Option::is_some)
}

fn open(f: impl FnOnce(&mut Open)) {
    ARMED.with_borrow_mut(|armed| {
        if let Some(open) = armed.as_mut().and_then(|armed| armed.open.as_mut()) {
            f(open);
        }
    });
}

impl Open {
    fn lap(&mut self, part: Part) {
        let now = Instant::now();
        self.nanos[part as usize] += now.duration_since(self.last).as_nanos() as u64;
        self.last = now;
    }
}

pub(super) fn begin(workers: usize) {
    ARMED.with_borrow_mut(|armed| {
        if let Some(armed) = armed {
            let now = Instant::now();
            armed.open = Some(Open {
                workers,
                last: now,
                begun: now,
                rounds: Vec::new(),
                nanos: [0; PARTS],
                team_nanos: [0; PARTS],
                pieces: 0,
                columns: 0,
            });
        }
    });
}

pub(super) fn lap(part: Part) {
    open(|open| open.lap(part));
}

/// The round's rows have `terms` terms each, the stage has read `pieces` pieces and holds
/// `columns` columns: charges the round's searches and closes it.
pub(super) fn round(terms: &[usize], readable: bool, pieces: usize, columns: usize) {
    open(|open| {
        open.lap(Part::Search);
        open.rounds.push(Round {
            rows: terms.len(),
            terms: terms.iter().sum(),
            readable,
            pieces: pieces - open.pieces,
            columns: columns - open.columns,
            nanos: std::mem::take(&mut open.nanos),
            team_nanos: std::mem::take(&mut open.team_nanos),
        });
        (open.pieces, open.columns) = (pieces, columns);
    });
}

/// The stage has its `rows` rows and its columns: charges the rest to [`Part::Columns`].
pub(super) fn end(rows: usize) {
    ARMED.with_borrow_mut(|armed| {
        let Some(armed) = armed else { return };
        let Some(mut open) = armed.open.take() else {
            return;
        };
        open.lap(Part::Columns);
        armed.batches.push(Batch {
            workers: open.workers,
            floor: symbolic_team::shape().min_terms,
            rounds: open.rounds,
            tail: open.nanos,
            wall_nanos: open.last.duration_since(open.begun).as_nanos() as u64,
            rows,
        });
    });
}

/// The team's time inside a phase, over every worker, until the calling thread's lap takes it.
#[derive(Default)]
pub struct Spent(AtomicU64);

/// A worker inside a phase: adds its time to the team's when dropped.
pub struct Working<'a>(&'a Spent, Instant);

impl Drop for Working<'_> {
    fn drop(&mut self) {
        (self.0)
            .0
            .fetch_add(self.1.elapsed().as_nanos() as u64, Relaxed);
    }
}

impl Spent {
    /// A helper is not the armed thread, so a worker clocks whenever the feature is compiled.
    pub(super) fn enter(&self) -> Working<'_> {
        Working(self, Instant::now())
    }

    /// [`lap`], with the team's time since the last such lap charged to `part` beside it.
    pub(super) fn charge(&self, part: Part) {
        let spent = self.0.swap(0, Relaxed);
        open(|open| {
            open.lap(part);
            open.team_nanos[part as usize] += spent;
        });
    }
}

#[cfg(test)]
mod tests {
    use super::{finish, start, Batch, Class, Part};
    use crate::{
        fields::Mersenne31,
        grobner::{
            benchmark_systems::{eco, katsura},
            sigf4::{
                sig_f4_reported,
                symbolic_team::{Shape, TEST_SHAPE},
                SigF4Options, SigF4Statistics,
            },
        },
        poly::MonomialOrder,
        MultivariatePolynomial,
    };

    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// A floor these small systems have rounds on both sides of.
    const FLOOR: usize = 512;
    const SMALL: Shape = Shape {
        min_terms: FLOOR,
        split: 4,
        cap: 1 << 20,
    };

    type System<const N: usize> = Vec<MultivariatePolynomial<N, Mersenne31>>;

    fn options(workers: usize) -> SigF4Options {
        SigF4Options::default().configured(|o| {
            o.workers = workers;
            o.parallel_cascade = workers > 1;
        })
    }

    /// One run under [`SMALL`]: the basis, the statistics and, if `armed`, the count.
    fn run<const N: usize>(
        system: &System<N>,
        workers: usize,
        armed: bool,
    ) -> (System<N>, SigF4Statistics, Vec<Batch>) {
        TEST_SHAPE.with(|s| s.set(Some(SMALL)));
        if armed {
            start();
        }
        let (basis, stats) = sig_f4_reported(system, GREVLEX, &options(workers));
        let batches = finish();
        TEST_SHAPE.with(|s| s.set(None));
        (basis.expect("a basis"), stats, batches)
    }

    /// Rows, terms, columns and readability of every round of every batch.
    fn shape_of(batches: &[Batch]) -> Vec<Vec<(usize, usize, usize, bool)>> {
        let round = |r: &super::Round| (r.rows, r.terms, r.columns, r.readable);
        let batch = |b: &Batch| b.rounds.iter().map(round).collect();
        batches.iter().map(batch).collect()
    }

    /// #1960: a batch's rounds and tail sum to its wall to the nanosecond, and the rounds' rows,
    /// columns and pieces are the engine's own totals, at one worker and at eight.
    #[test]
    fn test_the_parts_fill_the_stage_and_the_counts_are_the_engines() {
        for workers in [1, 8] {
            let (_, stats, batches) = run(&katsura::<8, Mersenne31>(), workers, true);
            assert_eq!(batches.len(), stats.batches, "a record per batch");
            let mut reducers = 0;
            for batch in &batches {
                let rounds: u64 = batch.rounds.iter().map(super::Round::wall_nanos).sum();
                let tail: u64 = batch.tail.iter().sum();
                assert_eq!(rounds + tail, batch.wall_nanos, "the parts fill the wall");
                assert!(batch.wall_nanos > 0);
                assert_eq!((batch.workers, batch.floor), (workers, FLOOR));
                let rows: usize = batch.rounds.iter().map(|r| r.rows).sum();
                assert_eq!(rows, batch.rows, "every row is in a round");
                reducers += rows - batch.rounds[0].rows;
            }
            assert_eq!(reducers, stats.reducer_rows);
            let widest = batches.iter().map(Batch::columns).max();
            assert_eq!(widest, Some(stats.max_matrix_columns));
            let tallest = batches.iter().map(|b| b.rows).max();
            assert_eq!(tallest, Some(stats.max_matrix_rows));
            let pieces: usize = batches
                .iter()
                .flat_map(|b| &b.rounds)
                .map(|r| r.pieces)
                .sum();
            assert_eq!(pieces, stats.symbolic_pieces);
        }
    }

    /// #1960: at eight workers a round goes to the team exactly when it is readable and has the
    /// floor's terms; a round under the floor is built on the calling thread and no worker scans.
    #[test]
    fn test_a_round_under_the_floor_stays_on_the_calling_thread() {
        let (_, _, batches) = run(&katsura::<8, Mersenne31>(), 8, true);
        let mut seen = [0usize; Class::ALL.len()];
        for round in batches.iter().flat_map(|b| &b.rounds) {
            let class = round.class(FLOOR);
            seen[class as usize] += 1;
            let wide = round.readable && round.terms >= FLOOR;
            assert_eq!(class == Class::Team, wide, "{round:?}");
            assert_ne!(class, Class::OneWorker);
            if class == Class::Team {
                assert!(round.team_nanos(Part::Scan) > 0, "{round:?}");
                assert!(round.nanos(Part::Scan) > 0 && round.nanos(Part::Merge) > 0);
            } else {
                assert_eq!(round.team_nanos, [0; super::PARTS], "{round:?}");
                for part in [Part::Allocate, Part::Scan, Part::Merge, Part::Fix] {
                    assert_eq!(round.nanos(part), 0, "{round:?}");
                }
                assert!(
                    round.rows == 0 || round.nanos(Part::Serial) > 0,
                    "{round:?}"
                );
            }
        }
        assert!(seen[Class::Team as usize] > 0, "no round on the team");
        assert!(
            seen[Class::UnderFloor as usize] > 0,
            "no round under the floor"
        );
    }

    /// #1960: the rounds do not depend on the worker count. One worker reads no piece, and a
    /// round the team would read is counted as such.
    #[test]
    fn test_one_worker_has_the_rounds_of_eight() {
        for system in [katsura::<8, Mersenne31>(), eco::<8, Mersenne31>()] {
            let (_, _, one) = run(&system, 1, true);
            let (_, _, eight) = run(&system, 8, true);
            assert!(!one.is_empty());
            assert_eq!(shape_of(&one), shape_of(&eight));
            for (a, b) in one
                .iter()
                .flat_map(|b| &b.rounds)
                .zip(eight.iter().flat_map(|b| &b.rounds))
            {
                assert_eq!((a.pieces, a.team_nanos), (0, [0; super::PARTS]));
                let expected = match b.class(FLOOR) {
                    Class::Team => Class::OneWorker,
                    other => other,
                };
                assert_eq!(a.class(FLOOR), expected);
            }
        }
    }

    /// #1960: armed or not, a run has the same basis, queued pairs, batches and work, at one
    /// worker (where the armed run takes the round loop) and at eight; unarmed it records nothing.
    #[test]
    fn test_the_clock_changes_nothing() {
        for workers in [1, 8] {
            let system = katsura::<8, Mersenne31>();
            let (expected, before, none) = run(&system, workers, false);
            assert!(none.is_empty(), "an unarmed run recorded");
            let (actual, after, batches) = run(&system, workers, true);
            assert!(!batches.is_empty());
            assert_eq!(actual, expected, "bases differ at {workers}");
            assert_eq!(after.pair_trace, before.pair_trace);
            assert_eq!(after.batch_trace, before.batch_trace);
            let work = |s: &SigF4Statistics| {
                (
                    (s.batches, s.targets, s.reducer_rows, s.coefficient_products),
                    (s.reductions_to_zero, s.zero_rows, s.elements_added),
                    (s.max_matrix_rows, s.max_matrix_columns, s.symbolic_pieces),
                )
            };
            assert_eq!(work(&after), work(&before));
        }
    }
}
