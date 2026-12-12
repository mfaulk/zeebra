//! A team of worker threads that outlives one job (#1845).
//!
//! [`crate::util::team::run`] spawns and joins its threads on every call. A stage that hands the
//! team thousands of small jobs pays that on each one, so a crew spawns once and parks its
//! members between jobs. The state the jobs read sits behind a lock: the caller holds it for
//! writing between jobs and every member for reading during one, which is what lets the state
//! change between jobs with no `unsafe`.
//!
//! A member's own index decides what it does with the state, so a job is posted by writing its
//! description into the state and calling [`Crew::run`].

use std::{
    any::Any,
    panic::{catch_unwind, resume_unwind, AssertUnwindSafe},
    sync::{
        atomic::{
            AtomicBool, AtomicU64,
            Ordering::{Acquire, Release},
        },
        mpsc::{self, Receiver, Sender},
        Condvar, Mutex, PoisonError, RwLock, RwLockWriteGuard,
    },
};

/// Checks of the job counter a member makes before it sleeps. A job's members are usually wanted
/// again within the time this takes, and a sleeping member costs a wake-up.
const SPINS: u32 = 2_000;

type Outcome<R> = Result<R, Box<dyn Any + Send>>;

/// The state a crew's jobs read, with the posted job's number and team size.
pub(super) struct Post<S> {
    pub(super) state: S,
    epoch: u64,
    members: usize,
}

/// What a crew shares: the posted state, and the signal that a job is up.
pub(super) struct Board<S> {
    post: RwLock<Post<S>>,
    /// The newest job's number, readable without the lock so a parked member can poll it.
    signal: AtomicU64,
    closed: AtomicBool,
    parked: Mutex<()>,
    wake: Condvar,
}

impl<S> Board<S> {
    pub(super) fn new(state: S) -> Self {
        Self {
            post: RwLock::new(Post {
                state,
                epoch: 0,
                members: 0,
            }),
            signal: AtomicU64::new(0),
            closed: AtomicBool::new(false),
            parked: Mutex::new(()),
            wake: Condvar::new(),
        }
    }

    fn notify(&self) {
        drop(self.parked.lock().unwrap_or_else(PoisonError::into_inner));
        self.wake.notify_all();
    }

    /// Blocks until a job newer than `seen` is posted and returns its number, or `None` once
    /// the crew is dismissed.
    fn next_job(&self, seen: u64) -> Option<u64> {
        let mut spins = 0;
        loop {
            if self.closed.load(Acquire) {
                return None;
            }
            let now = self.signal.load(Acquire);
            if now != seen {
                return Some(now);
            }
            if spins < SPINS {
                spins += 1;
                std::hint::spin_loop();
                continue;
            }
            let mut parked = self.parked.lock().unwrap_or_else(PoisonError::into_inner);
            while self.signal.load(Acquire) == seen && !self.closed.load(Acquire) {
                parked = self
                    .wake
                    .wait(parked)
                    .unwrap_or_else(PoisonError::into_inner);
            }
        }
    }
}

/// Dismisses the crew when the caller's body returns or unwinds.
struct Dismiss<'a, S>(&'a Board<S>);

impl<S> Drop for Dismiss<'_, S> {
    fn drop(&mut self) {
        self.0.closed.store(true, Release);
        self.0.notify();
    }
}

/// The calling thread's handle on a crew: member 0 of every job.
pub(super) struct Crew<'a, S, R> {
    board: &'a Board<S>,
    work: &'a (dyn Fn(&S, usize) -> R + Sync),
    results: Receiver<(usize, Outcome<R>)>,
    size: usize,
}

impl<S, R> Crew<'_, S, R> {
    /// Members, the calling thread included.
    pub(super) fn size(&self) -> usize {
        self.size
    }

    /// The state, for writing between jobs. No member holds it once [`Self::run`] has returned.
    pub(super) fn write(&self) -> RwLockWriteGuard<'_, Post<S>> {
        self.board
            .post
            .write()
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Runs `work(state, 0..members)` on the first `members` of the crew, the calling thread
    /// among them, and returns the outcomes in index order. `post` is the caller's write hold on
    /// the state, given up here. A member's panic is resumed on the calling thread.
    ///
    /// # Panics
    /// If `members` is zero or more than [`Self::size`].
    pub(super) fn run(&self, mut post: RwLockWriteGuard<'_, Post<S>>, members: usize) -> Vec<R> {
        assert!(
            (1..=self.size).contains(&members),
            "a job for {members} members on a crew of {}",
            self.size
        );
        post.epoch += 1;
        post.members = members;
        let epoch = post.epoch;
        drop(post);
        if members > 1 {
            self.board.signal.store(epoch, Release);
            self.board.notify();
        }

        let mut outcomes: Vec<Option<Outcome<R>>> = (0..members).map(|_| None).collect();
        {
            let post = self
                .board
                .post
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            outcomes[0] = Some(Ok((self.work)(&post.state, 0)));
        }
        let mut spins = 0;
        let mut pending = members - 1;
        while pending > 0 {
            let (index, outcome) = match self.results.try_recv() {
                Ok(result) => result,
                Err(_) if spins < SPINS => {
                    spins += 1;
                    std::hint::spin_loop();
                    continue;
                }
                Err(_) => self.results.recv().expect("the crew outlives its jobs"),
            };
            outcomes[index] = Some(outcome);
            pending -= 1;
        }
        outcomes
            .into_iter()
            .map(|outcome| {
                outcome
                    .expect("every member reports once")
                    .unwrap_or_else(|payload| resume_unwind(payload))
            })
            .collect()
    }
}

/// One member's life: do each posted job it belongs to, once, until the crew is dismissed.
fn serve<S, R>(
    board: &Board<S>,
    work: &(dyn Fn(&S, usize) -> R + Sync),
    index: usize,
    results: &Sender<(usize, Outcome<R>)>,
) {
    let (mut seen, mut done) = (0, 0);
    while let Some(signal) = board.next_job(seen) {
        seen = signal;
        // A poisoned state means the caller panicked while writing it.
        let Ok(post) = board.post.read() else { return };
        // The state names its own job, so a member that woke late neither repeats the job it
        // did early nor runs one it is not on.
        if post.epoch == done || index >= post.members {
            continue;
        }
        done = post.epoch;
        let outcome = catch_unwind(AssertUnwindSafe(|| work(&post.state, index)));
        drop(post);
        if results.send((index, outcome)).is_err() {
            return;
        }
    }
}

/// Runs `body` with a crew of `size` members over `board`, the calling thread included: the
/// other `size - 1` are spawned here, once, and have exited when this returns.
pub(super) fn with_crew<S, R, T>(
    board: &Board<S>,
    size: usize,
    work: impl Fn(&S, usize) -> R + Sync,
    body: impl FnOnce(&Crew<'_, S, R>) -> T,
) -> T
where
    S: Send + Sync,
    R: Send,
{
    let work: &(dyn Fn(&S, usize) -> R + Sync) = &work;
    std::thread::scope(|scope| {
        let (sender, results) = mpsc::channel();
        let handles: Vec<_> = (1..size.max(1))
            .map(|index| {
                let sender = sender.clone();
                crate::util::team::spawn(scope, move || serve(board, work, index, &sender))
            })
            .collect();
        let crew = Crew {
            board,
            work,
            results,
            size: size.max(1),
        };
        let outcome = {
            let _dismiss = Dismiss(board);
            body(&crew)
        };
        crate::util::team::join_all(handles);
        outcome
    })
}

#[cfg(test)]
mod tests {
    use super::{with_crew, Board};
    use crate::util::team::census::Census;
    use std::time::Duration;

    // A crew runs every job on the members asked for, in index order, on threads spawned once.
    #[test]
    fn test_a_crew_runs_many_jobs_on_one_set_of_threads() {
        let census = Census::arm(Duration::ZERO);
        let board = Board::new(0usize);
        let total = with_crew(
            &board,
            4,
            |state, index| state * 10 + index,
            |crew| {
                assert_eq!(crew.size(), 4);
                let mut total = 0;
                for job in 1..=200 {
                    let mut post = crew.write();
                    post.state = job;
                    let members = 1 + job % 4;
                    let parts = crew.run(post, members);
                    let expected: Vec<usize> = (0..members).map(|i| job * 10 + i).collect();
                    assert_eq!(parts, expected, "job {job}");
                    total += parts.len();
                }
                total
            },
        );
        assert_eq!(total, 500);
        assert_eq!(census.spawned(), 3);
        assert_eq!(census.live(), 0);
    }

    // A member's panic reaches the calling thread, and the crew still exits.
    #[test]
    #[should_panic(expected = "member 2 fails")]
    fn test_a_members_panic_is_resumed_on_the_caller() {
        let board = Board::new(());
        with_crew(
            &board,
            3,
            |(), index| assert_ne!(index, 2, "member 2 fails"),
            |crew| crew.run(crew.write(), 3),
        );
    }

    // A crew of one spawns nothing and runs its jobs on the caller.
    #[test]
    fn test_a_crew_of_one_spawns_nothing() {
        let census = Census::arm(Duration::ZERO);
        let board = Board::new(7usize);
        let parts = with_crew(
            &board,
            1,
            |state, index| state + index,
            |crew| crew.run(crew.write(), 1),
        );
        assert_eq!(parts, vec![7]);
        assert_eq!(census.spawned(), 0);
    }
}
