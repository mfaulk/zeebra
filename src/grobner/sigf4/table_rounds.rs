//! #1653: the run-wide monomial table read by a round's workers, replayed from a lookup trace.
//!
//! Symbolic preprocessing is a closure by rounds (`symbolic_census`): round 0 builds the target
//! rows, round `k` the reducer rows of the columns round `k − 1` was first to hold. Here a
//! round's rows are split among workers that only **read** the table (`MonomialTable::read`).
//! A lookup the table cannot answer without a write, because the batch does not hold the
//! monomial yet or the table does not, is deferred: the worker keeps the monomial once in a list
//! of its own and gives the term a placeholder. When the rows are built, one thread walks the
//! lists in row order and makes each deferred lookup with the serial table's own methods, and
//! the workers put the answers in their placeholders.
//!
//! **The ids are the serial table's.** The serial stage changes the table at the first lookup of
//! a monomial the table or the batch does not hold, and nowhere else. The merge makes exactly
//! those lookups, in the serial order: rows are dealt in contiguous chunks, a worker lists a
//! monomial at its first lookup of it, and the chunks are merged in row order, so the first
//! entry met for a monomial is its first lookup in the serial order. A later entry for it, from
//! another worker, finds it held and changes nothing. Run-wide ids, first-occurrence ids, the
//! table's slots and the batch's column list therefore come out as the serial stage's.
//!
//! **A round is read in pieces.** A tenth to a third of a round's lookups are of columns the
//! round itself is first to hold, and a reader of the whole round defers every one. So a round
//! is cut into contiguous pieces of growing size, each read and merged before the next: a later
//! piece finds the earlier ones' columns held. Any cut into contiguous pieces keeps the serial
//! order, so the ids do not depend on it.
//!
//! [`replay`] times that against the shipped lookups on one [`Plan`]. It replays products,
//! lookups, the merge, the column sort and the renumbering. It does not replay the reducer
//! searches, which read the engine's basis and not the table.

use std::{
    ops::Range,
    sync::{
        atomic::{
            AtomicBool, AtomicU64, AtomicUsize,
            Ordering::{Acquire, Relaxed, Release},
        },
        Condvar, Mutex, RwLock,
    },
    time::Instant,
};

use super::{
    engine::NONE,
    table::{hash, MonomialTable, Read},
    table_trace::{Event, TableTrace},
};
use crate::{Monomial, MonomialOrder};

/// Marks a placeholder in a row a reader built; first-occurrence ids stay below it.
const DEFERRED: u32 = 1 << 31;
/// Chunks a round is dealt in, per worker: enough that a long row does not hold a worker's share.
const CHUNKS_PER_WORKER: usize = 4;
/// Checks of the phase counter a parked worker makes before it sleeps.
const SPINS: u32 = 4_000;
/// Placeholders below which the calling thread fills them itself and wakes nobody.
const FIX_ALONE: usize = 4_096;

/// One round of a batch, as [`Plan::new`] counted it on the serial table.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RoundCounts {
    /// Columns searched for a reducer. Zero in round 0.
    pub searches: u64,
    pub rows: u64,
    /// A product and a lookup each: the rows' terms, less each reducer row's lead.
    pub terms: u64,
    pub longest_row: u64,
    /// Lookups that put a monomial in the table.
    pub inserts: u64,
    /// Lookups that were a column's first in the batch, inserts among them.
    pub sightings: u64,
    /// Lookups of a column this round was first to hold, after its first: what a reader of this
    /// round defers beyond the sightings, at the least.
    pub repeats_in_round: u64,
}

enum Kind<const N: usize> {
    Times {
        source: u32,
        mult: Monomial<N>,
        hm: u64,
    },
    Monos(Vec<(Monomial<N>, u64)>),
    /// A monomial found or inserted with no first-occurrence id taken. Foreign batches only.
    Find(Monomial<N>, u64),
}

struct Row<const N: usize> {
    /// A reducer row's lead handle: the searched column's first-occurrence id. `NONE` otherwise.
    lead: u32,
    terms: u32,
    kind: Kind<N>,
}

#[derive(Default)]
struct Round<const N: usize> {
    rows: Vec<Row<N>>,
    counts: RoundCounts,
}

struct Batch<const N: usize> {
    /// Whether the table's `begin_batch` opens it; a trace's events before its first batch are a
    /// batch that does not.
    begins: bool,
    /// Not the symbolic stage's: replayed on the shipped lookups, off the clock.
    foreign: bool,
    rounds: Vec<Round<N>>,
}

/// A trace laid out by batch and round, with the serial table's counts.
pub struct Plan<const N: usize> {
    sources: Vec<Vec<u32>>,
    batches: Vec<Batch<N>>,
}

impl<const N: usize> Plan<N> {
    /// Lays `trace` out by replaying it once on the serial table, which gives every row its
    /// round: a row is of the round after the one that first held its searched column.
    pub fn new(trace: &TableTrace) -> Result<Self, String> {
        if trace.variables != N {
            return Err(format!(
                "a trace of {} variables, read at {N}",
                trace.variables
            ));
        }
        let mut table = MonomialTable::<N>::default();
        let mut batches: Vec<Batch<N>> = Vec::new();
        let mut work: Vec<u32> = Vec::new();
        // Per column of `work`, the round that first held it; the current round and the length
        // of `work` when it began; and the searched column a row is about to follow.
        let mut round_of: Vec<u32> = Vec::new();
        let (mut round, mut round_start, mut lead) = (0usize, 0usize, NONE);
        // The table's length when the open batch began: a symbolic batch multiplies only what
        // the table held then, which is what lets a round's readers find every factor.
        let mut carried = 0usize;
        for &event in &trace.events {
            if let Event::Begin { foreign } = event {
                table.begin_batch();
                carried = table.count();
                work.clear();
                round_of.clear();
                (round, round_start, lead) = (0, 0, NONE);
                batches.push(Batch {
                    begins: true,
                    foreign,
                    rounds: vec![Round::default()],
                });
                continue;
            }
            if batches.is_empty() {
                batches.push(Batch {
                    begins: false,
                    foreign: true,
                    rounds: vec![Round::default()],
                });
            }
            let batch = batches.last_mut().expect("a batch is open");
            let (kind, terms) = match event {
                Event::Begin { .. } => unreachable!("handled above"),
                Event::Search { id } => {
                    if batch.foreign {
                        continue;
                    }
                    if id as usize >= table.count() {
                        return Err(format!(
                            "a search of id {id}, which the table does not hold"
                        ));
                    }
                    let column = table.held(id).ok_or(format!(
                        "a search of id {id}, which the batch does not hold"
                    ))?;
                    let next = round_of[column as usize] as usize + 1;
                    if next < round {
                        return Err("searches out of first-in, first-out order".into());
                    }
                    if next > round {
                        round = next;
                        round_start = work.len();
                        batch.rounds.resize_with(round + 1, Round::default);
                    }
                    batch.rounds[round].counts.searches += 1;
                    lead = column;
                    continue;
                }
                Event::Find { at } => {
                    if !batch.foreign {
                        return Err("a bare find in a symbolic batch".into());
                    }
                    let m = trace.monomial::<N>(at);
                    (Kind::Find(m, hash(&m)), 0)
                }
                Event::Times { source, mult } => {
                    let ids = &trace.sources[source as usize];
                    let known = if batch.foreign {
                        table.count()
                    } else {
                        carried
                    };
                    if let Some(id) = ids.iter().find(|&&id| id as usize >= known) {
                        return Err(format!(
                            "a product of id {id}, which the table did not hold when the batch began"
                        ));
                    }
                    let mult = trace.monomial::<N>(mult);
                    let hm = hash(&mult);
                    (Kind::Times { source, mult, hm }, ids.len())
                }
                Event::Monos { at, len } => {
                    let monos: Vec<_> = (at..at + len)
                        .map(|at| trace.monomial::<N>(at))
                        .map(|m| (m, hash(&m)))
                        .collect();
                    (Kind::Monos(monos), len as usize)
                }
            };
            let row = Row {
                lead: std::mem::replace(&mut lead, NONE),
                terms: terms as u32,
                kind,
            };
            let (held, inserted) = (work.len(), table.count());
            let mut repeats = 0u64;
            let mut seen = |local: u32| repeats += u64::from(local as usize >= round_start);
            match &row.kind {
                Kind::Find(m, h) => {
                    table.find_or_insert(*m, *h);
                }
                Kind::Times { source, mult, hm } => {
                    for &id in &trace.sources[*source as usize] {
                        seen(table.intern_times(id, mult, *hm, &mut work));
                    }
                }
                Kind::Monos(monos) => {
                    for &(m, h) in monos {
                        seen(table.intern(m, h, &mut work));
                    }
                }
            }
            round_of.resize(work.len(), round as u32);
            let counts = &mut batch.rounds[round].counts;
            let sightings = (work.len() - held) as u64;
            counts.rows += 1;
            counts.terms += terms as u64;
            counts.longest_row = counts.longest_row.max(terms as u64);
            counts.inserts += (table.count() - inserted) as u64;
            counts.sightings += sightings;
            counts.repeats_in_round += repeats - sightings;
            batch.rounds[round].rows.push(row);
        }
        Ok(Self {
            sources: trace.sources.clone(),
            batches,
        })
    }

    /// Each symbolic batch's rounds, in order.
    pub fn counts(&self) -> Vec<Vec<RoundCounts>> {
        let symbolic = self.batches.iter().filter(|b| !b.foreign);
        symbolic
            .map(|b| b.rounds.iter().map(|r| r.counts).collect())
            .collect()
    }
}

/// What a replay did, for holding one arm to another.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    pub products: u64,
    /// Lookups of the table by a row's term, a reader's and the serial stage's alike.
    pub lookups: u64,
    /// Slots those lookups read.
    pub probes: u64,
    pub inserts: u64,
    pub sightings: u64,
    /// Lookups a reader could not answer and left to the merge.
    pub deferred: u64,
    /// Monomials the workers listed for the merge; one monomial may be on several lists.
    pub merged: u64,
    /// Slots the merge's lookups read.
    pub merge_probes: u64,
}

/// One replay of a plan's symbolic batches from an empty table.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Replay {
    /// Products and lookups, the merge included.
    pub rows_ns: u64,
    /// The part of `rows_ns` the readers leave on one thread: the merge, and handing the rows
    /// on in order.
    pub merge_ns: u64,
    /// The column sort and the renumbering, which no arm splits.
    pub sort_ns: u64,
    /// Rounds of the symbolic batches, and the pieces of them the readers built.
    pub rounds: u64,
    pub reader_pieces: u64,
    /// With [`Check::digest`]: every batch's column list, sorted columns and renumbered rows,
    /// and the table afterwards.
    pub digest: u64,
    /// With [`Check::count`].
    pub work: Work,
}

/// The table a replay builds its rows on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arm {
    /// The shipped lookups, a row at a time on the calling thread.
    Shipped,
    /// Readers and a merge on `workers` threads, the caller among them. A round of at least
    /// `min_terms` terms goes to the readers in pieces: the first of `min_terms` terms, each
    /// later one `split` times the one before and at most `cap` terms (no bound at 0), or the
    /// round whole when `split` is below 2. A smaller round is built as [`Arm::Shipped`] builds
    /// it, and so is every round at one worker: a reader defers lookups only so that other
    /// readers can run beside it (#1652).
    Rounds {
        workers: usize,
        min_terms: usize,
        split: usize,
        cap: usize,
    },
    /// One reader and its merge on the calling thread, cut as [`Arm::Rounds`] cuts. No worker
    /// count takes it; it is here to test the reader and to read what it costs alone.
    Reader {
        min_terms: usize,
        split: usize,
        cap: usize,
    },
}

/// What a replay computes beside its clocks. Either makes its clocks unfit to quote.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Check {
    pub digest: bool,
    pub count: bool,
}

fn step(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x0000_0100_0000_01b3)
}

/// A worker's deferred lookups in one piece of a round: each monomial once, in the order first
/// met.
struct Pending<const N: usize> {
    keys: Vec<Key<N>>,
    /// Linear probing from the monomial's hash. A slot holds its key's tag and index plus one
    /// (`0` empty), so a repeat is answered from the slot's own cache line.
    slots: Vec<(u64, u32)>,
    shift: u32,
    /// Per key, the first-occurrence id the merge gave it.
    answers: Vec<u32>,
}

struct Key<const N: usize> {
    mono: Monomial<N>,
    hash: u64,
    /// The run-wide id, where the table holds the monomial; `NONE` where it does not.
    id: u32,
}

/// Set in the tag of a monomial the table does not hold, whose tag is its hash; a held one's is
/// its run-wide id, which decides it alone.
const ABSENT: u64 = 1 << 63;

impl<const N: usize> Default for Pending<N> {
    fn default() -> Self {
        const SLOTS: usize = 1 << 8;
        Self {
            keys: Vec::new(),
            slots: vec![(0, 0); SLOTS],
            shift: 64 - SLOTS.trailing_zeros(),
            answers: Vec::new(),
        }
    }
}

impl<const N: usize> Pending<N> {
    #[inline]
    fn home(&self, h: u64) -> usize {
        (h.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> self.shift) as usize
    }

    /// The index of `m`'s key, listing it if this is its first lookup here. `id` is its run-wide
    /// id or `NONE`, and `h` its hash.
    #[inline]
    fn note(&mut self, id: u32, m: &Monomial<N>, h: u64) -> u32 {
        let tag = if id == NONE {
            h | ABSENT
        } else {
            u64::from(id)
        };
        let mask = self.slots.len() - 1;
        let mut slot = self.home(h);
        loop {
            let (held, k) = self.slots[slot];
            if k == 0 {
                break;
            }
            if held == tag && (id != NONE || self.keys[k as usize - 1].mono == *m) {
                return k - 1;
            }
            slot = (slot + 1) & mask;
        }
        self.keys.push(Key {
            mono: *m,
            hash: h,
            id,
        });
        assert!(self.keys.len() < DEFERRED as usize, "a piece's deferrals");
        self.slots[slot] = (tag, self.keys.len() as u32);
        if 2 * self.keys.len() > self.slots.len() {
            self.grow();
        }
        self.keys.len() as u32 - 1
    }

    fn grow(&mut self) {
        let size = self.slots.len() * 2;
        self.slots = vec![(0, 0); size];
        self.shift -= 1;
        let mask = size - 1;
        for (k, key) in self.keys.iter().enumerate() {
            let mut slot = self.home(key.hash);
            while self.slots[slot].1 != 0 {
                slot = (slot + 1) & mask;
            }
            let tag = if key.id == NONE {
                key.hash | ABSENT
            } else {
                u64::from(key.id)
            };
            self.slots[slot] = (tag, k as u32 + 1);
        }
    }

    fn clear(&mut self) {
        if !self.keys.is_empty() {
            self.keys.clear();
            self.answers.clear();
            self.slots.fill((0, 0));
        }
    }
}

/// One row on the shipped lookups, as `Engine::symbolic` builds it.
#[inline]
fn shipped_row<const N: usize, const COUNT: bool>(
    table: &mut MonomialTable<N>,
    sources: &[Vec<u32>],
    row: &Row<N>,
    work: &mut Vec<u32>,
    tally: &mut Work,
) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.terms as usize + usize::from(row.lead != NONE));
    if row.lead != NONE {
        out.push(row.lead);
    }
    match &row.kind {
        Kind::Times { source, mult, hm } => {
            for &id in &sources[*source as usize] {
                if COUNT {
                    let (m, h) = table.times(id, mult, *hm);
                    tally.probes += table.probes(&m, h);
                }
                out.push(table.intern_times(id, mult, *hm, work));
            }
            tally.products += u64::from(row.terms);
        }
        Kind::Monos(monos) => {
            for &(m, h) in monos {
                if COUNT {
                    tally.probes += table.probes(&m, h);
                }
                out.push(table.intern(m, h, work));
            }
        }
        Kind::Find(m, h) => {
            table.find_or_insert(*m, *h);
        }
    }
    tally.lookups += u64::from(row.terms);
    out
}

/// One row by a reader. A term the table cannot answer gets `DEFERRED | key` and its place in
/// the row goes to `fixes` as `(k, place)`.
#[inline]
fn read_row<const N: usize, const COUNT: bool>(
    table: &MonomialTable<N>,
    sources: &[Vec<u32>],
    (k, row): (u32, &Row<N>),
    pending: &mut Pending<N>,
    fixes: &mut Vec<(u32, u32)>,
    tally: &mut Work,
) -> Vec<u32> {
    let mut out = Vec::with_capacity(row.terms as usize + usize::from(row.lead != NONE));
    if row.lead != NONE {
        out.push(row.lead);
    }
    let mut one = |m: &Monomial<N>, h: u64, out: &mut Vec<u32>| {
        if COUNT {
            tally.probes += table.probes(m, h);
        }
        let id = match table.read(m, h) {
            Read::Held(local) => {
                out.push(local);
                return;
            }
            Read::Carried(id) => id,
            Read::Absent => NONE,
        };
        fixes.push((k, out.len() as u32));
        out.push(DEFERRED | pending.note(id, m, h));
    };
    match &row.kind {
        Kind::Times { source, mult, hm } => {
            for &id in &sources[*source as usize] {
                let (m, h) = table.times(id, mult, *hm);
                one(&m, h, &mut out);
            }
            tally.products += u64::from(row.terms);
        }
        Kind::Monos(monos) => {
            for (m, h) in monos {
                one(m, *h, &mut out);
            }
        }
        Kind::Find(..) => unreachable!("a bare find is in no symbolic batch"),
    }
    tally.lookups += u64::from(row.terms);
    out
}

/// The engine's column sort and renumbering: the columns descending, every handle its column's
/// place.
fn sort_columns<const N: usize>(
    table: &MonomialTable<N>,
    order: MonomialOrder,
    ids: &[u32],
    handles: &mut [Vec<u32>],
) -> Vec<Monomial<N>> {
    let work: Vec<Monomial<N>> = ids.iter().map(|&id| *table.mono(id)).collect();
    let by_position = crate::sorting::positions_descending(&work, order);
    let mut position = vec![0u32; work.len()];
    for (k, &id) in by_position.iter().enumerate() {
        position[id as usize] = k as u32;
    }
    for row in handles.iter_mut() {
        for h in row.iter_mut() {
            *h = position[*h as usize];
        }
    }
    by_position.iter().map(|&id| work[id as usize]).collect()
}

fn fold_batch<const N: usize>(
    mut digest: u64,
    ids: &[u32],
    columns: &[Monomial<N>],
    handles: &[Vec<u32>],
) -> u64 {
    digest = ids.iter().fold(digest, |d, &id| step(d, u64::from(id)));
    for column in columns {
        digest = column
            .exponents
            .iter()
            .fold(digest, |d, &e| step(d, u64::from(e)));
    }
    for row in handles {
        digest = step(digest, row.len() as u64);
        digest = row.iter().fold(digest, |d, &h| step(d, u64::from(h)));
    }
    digest
}

/// The rows a worker built of one chunk of a piece.
struct Chunk {
    worker: usize,
    /// The keys this chunk added to its worker's list.
    keys: Range<usize>,
    rows: Vec<Vec<u32>>,
    fixes: Vec<(u32, u32)>,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Phase {
    /// Build the piece's chunks on a table nobody writes.
    #[default]
    Scan,
    /// Put the merge's answers in the placeholders of the chunks this worker built.
    Fix,
}

/// The piece of a round the team is building.
#[derive(Default)]
struct Job {
    phase: Phase,
    batch: usize,
    round: usize,
    /// Chunk `c` is rows `bounds[c]..bounds[c + 1]` of the round.
    bounds: Vec<usize>,
    chunks: Vec<Mutex<Option<Chunk>>>,
    next: AtomicUsize,
}

#[derive(Default)]
struct Seat<const N: usize> {
    pending: Pending<N>,
    /// The chunks of the open piece this worker built.
    built: Vec<usize>,
    tally: Work,
}

/// Starts the helpers on a phase and waits for them. A helper checks the counter a while before
/// it sleeps, so a phase that follows a short merge finds it awake.
#[derive(Default)]
struct Signal {
    generation: AtomicU64,
    left: AtomicUsize,
    stop: AtomicBool,
    lock: Mutex<()>,
    wake: Condvar,
}

impl Signal {
    fn start(&self, helpers: usize) {
        self.left.store(helpers, Release);
        let guard = self.lock.lock().expect("the signal's lock");
        self.generation.fetch_add(1, Release);
        drop(guard);
        self.wake.notify_all();
    }

    fn wait(&self) {
        let mut spins = 0u32;
        while self.left.load(Acquire) != 0 {
            std::hint::spin_loop();
            spins = spins.saturating_add(1);
            if spins > SPINS {
                std::thread::yield_now();
            }
        }
    }

    /// Blocks until a phase later than `seen` starts; `false` when the replay is over.
    fn next(&self, seen: &mut u64) -> bool {
        let moved = || self.generation.load(Acquire) != *seen || self.stop.load(Acquire);
        for _ in 0..SPINS {
            if moved() {
                break;
            }
            std::hint::spin_loop();
        }
        let mut guard = self.lock.lock().expect("the signal's lock");
        while !moved() {
            guard = self.wake.wait(guard).expect("the signal's lock");
        }
        drop(guard);
        *seen = self.generation.load(Acquire);
        !self.stop.load(Acquire)
    }

    fn finish(&self) {
        self.stop.store(true, Release);
        drop(self.lock.lock().expect("the signal's lock"));
        self.wake.notify_all();
    }
}

/// Counts a helper out of the phase, also when it unwinds: the caller then finds the chunk it
/// was building missing, and does not wait for ever.
struct Leaving<'a>(&'a Signal);

impl Drop for Leaving<'_> {
    fn drop(&mut self) {
        self.0.left.fetch_sub(1, Release);
    }
}

struct Team<'a, const N: usize> {
    plan: &'a Plan<N>,
    table: RwLock<MonomialTable<N>>,
    job: RwLock<Job>,
    seats: Vec<Mutex<Seat<N>>>,
    signal: Signal,
}

impl<const N: usize> Team<'_, N> {
    /// Builds chunks of the open piece until none is left, on a table nobody writes.
    fn scan<const COUNT: bool>(&self, worker: usize) {
        let job = self.job.read().expect("the job");
        let table = self.table.read().expect("the table");
        let mut seat = self.seats[worker].lock().expect("a seat");
        let seat = &mut *seat;
        let rows = &self.plan.batches[job.batch].rounds[job.round].rows;
        loop {
            let c = job.next.fetch_add(1, Relaxed);
            if c >= job.chunks.len() {
                break;
            }
            let (from, to) = (job.bounds[c], job.bounds[c + 1]);
            let first_key = seat.pending.keys.len();
            let mut fixes = Vec::new();
            let built = rows[from..to]
                .iter()
                .enumerate()
                .map(|(k, row)| {
                    read_row::<N, COUNT>(
                        &table,
                        &self.plan.sources,
                        (k as u32, row),
                        &mut seat.pending,
                        &mut fixes,
                        &mut seat.tally,
                    )
                })
                .collect();
            seat.built.push(c);
            *job.chunks[c].lock().expect("a chunk") = Some(Chunk {
                worker,
                keys: first_key..seat.pending.keys.len(),
                rows: built,
                fixes,
            });
        }
    }

    /// Puts the merge's answers in the placeholders of the chunks `worker` built.
    fn fix(&self, worker: usize) {
        let job = self.job.read().expect("the job");
        let mut seat = self.seats[worker].lock().expect("a seat");
        let seat = &mut *seat;
        for c in seat.built.drain(..) {
            let mut chunk = job.chunks[c].lock().expect("a chunk");
            let chunk = chunk.as_mut().expect("a built chunk");
            for &(k, place) in &chunk.fixes {
                let handle = &mut chunk.rows[k as usize][place as usize];
                *handle = seat.pending.answers[(*handle & !DEFERRED) as usize];
            }
        }
        seat.pending.clear();
    }

    fn help<const COUNT: bool>(&self, worker: usize) {
        let mut seen = 0;
        while self.signal.next(&mut seen) {
            let _leaving = Leaving(&self.signal);
            let phase = self.job.read().expect("the job").phase;
            match phase {
                Phase::Scan => self.scan::<COUNT>(worker),
                Phase::Fix => self.fix(worker),
            }
        }
    }

    /// Rows `piece` of a round on the readers: the rows appended to `handles`, the deferred
    /// lookups made in row order, and the nanoseconds the calling thread spent on that alone.
    fn piece<const COUNT: bool>(
        &self,
        (batch, round): (usize, usize),
        piece: Range<usize>,
        work: &mut Vec<u32>,
        handles: &mut Vec<Vec<u32>>,
        tally: &mut Work,
    ) -> u64 {
        let rows = &self.plan.batches[batch].rounds[round].rows[piece.clone()];
        let terms: usize = rows.iter().map(|r| r.terms as usize).sum();
        let chunks = (self.seats.len() * CHUNKS_PER_WORKER).min(rows.len());
        let share = terms.div_ceil(chunks).max(1);
        let mut bounds = vec![piece.start];
        let mut held = 0usize;
        for (k, row) in rows.iter().enumerate() {
            held += row.terms as usize;
            if held >= share && k + 1 < rows.len() {
                bounds.push(piece.start + k + 1);
                held = 0;
            }
        }
        bounds.push(piece.end);
        *self.job.write().expect("the job") = Job {
            phase: Phase::Scan,
            batch,
            round,
            chunks: (1..bounds.len()).map(|_| Mutex::new(None)).collect(),
            bounds,
            next: AtomicUsize::new(0),
        };
        let helpers = self.seats.len() - 1;
        self.signal.start(helpers);
        self.scan::<COUNT>(0);
        self.signal.wait();

        // Every listed monomial, chunk by chunk in row order, on the shipped lookups.
        let clock = Instant::now();
        let mut deferred = 0;
        {
            let job = self.job.read().expect("the job");
            let mut table = self.table.write().expect("the table");
            for chunk in &job.chunks {
                let chunk = chunk.lock().expect("a chunk");
                let chunk = chunk.as_ref().expect("every chunk of the piece was built");
                let mut seat = self.seats[chunk.worker].lock().expect("a seat");
                let pending = &mut seat.pending;
                debug_assert_eq!(pending.answers.len(), chunk.keys.start);
                for key in &pending.keys[chunk.keys.clone()] {
                    if COUNT {
                        tally.merge_probes += table.probes(&key.mono, key.hash);
                    }
                    pending.answers.push(if key.id == NONE {
                        table.intern(key.mono, key.hash, work)
                    } else {
                        table.local(key.id, work)
                    });
                }
                tally.merged += chunk.keys.len() as u64;
                deferred += chunk.fixes.len();
            }
        }
        tally.deferred += deferred as u64;
        let listed = clock.elapsed().as_nanos() as u64;

        if deferred < FIX_ALONE || helpers == 0 {
            for worker in 0..self.seats.len() {
                self.fix(worker);
            }
        } else {
            self.job.write().expect("the job").phase = Phase::Fix;
            self.signal.start(helpers);
            self.fix(0);
            self.signal.wait();
        }
        let clock = Instant::now();
        let job = self.job.read().expect("the job");
        for chunk in &job.chunks {
            let mut chunk = chunk
                .lock()
                .expect("a chunk")
                .take()
                .expect("a built chunk");
            handles.append(&mut chunk.rows);
        }
        listed + clock.elapsed().as_nanos() as u64
    }
}

/// A round's rows cut into pieces for the readers: the first of `first` terms, each later one
/// `split` times the one before and at most `cap` terms (no bound at 0), so that the columns a
/// round is first to hold are mostly held before most of its lookups are made. A remainder
/// below `first` joins the piece before it. One piece when `split` is below 2.
fn pieces<const N: usize>(
    rows: &[Row<N>],
    first: usize,
    split: usize,
    cap: usize,
) -> Vec<Range<usize>> {
    if rows.is_empty() {
        return Vec::new();
    }
    if split < 2 {
        return std::iter::once(0..rows.len()).collect();
    }
    let cap = if cap == 0 { usize::MAX } else { cap };
    let mut out: Vec<Range<usize>> = Vec::new();
    let (mut start, mut held, mut size) = (0, 0usize, first.clamp(1, cap));
    for (k, row) in rows.iter().enumerate() {
        held += row.terms as usize;
        if held >= size {
            out.push(start..k + 1);
            (start, held) = (k + 1, 0);
            size = size.saturating_mul(split).min(cap);
        }
    }
    match out.last_mut() {
        Some(last) if held < first => last.end = rows.len(),
        _ if start < rows.len() => out.push(start..rows.len()),
        _ => {}
    }
    out
}

/// Replays `plan` from an empty table on `arm`. Foreign batches are replayed on the shipped
/// lookups and are on no clock.
pub fn replay<const N: usize>(
    plan: &Plan<N>,
    order: MonomialOrder,
    arm: Arm,
    check: Check,
) -> Replay {
    if check.count {
        replay_as::<N, true>(plan, order, arm, check)
    } else {
        replay_as::<N, false>(plan, order, arm, check)
    }
}

fn replay_as<const N: usize, const COUNT: bool>(
    plan: &Plan<N>,
    order: MonomialOrder,
    arm: Arm,
    check: Check,
) -> Replay {
    let (workers, min_terms, split, cap) = match arm {
        Arm::Shipped => (1, usize::MAX, 0, 0),
        Arm::Rounds {
            workers,
            min_terms,
            split,
            cap,
        } => (workers.max(1), min_terms, split, cap),
        Arm::Reader {
            min_terms,
            split,
            cap,
        } => (1, min_terms, split, cap),
    };
    let readers = workers > 1 || matches!(arm, Arm::Reader { .. });
    let team = Team {
        plan,
        table: RwLock::new(MonomialTable::<N>::default()),
        job: RwLock::new(Job::default()),
        seats: (0..workers).map(|_| Mutex::default()).collect(),
        signal: Signal::default(),
    };
    let mut replay = Replay::default();
    let mut tally = Work::default();
    std::thread::scope(|scope| {
        for worker in 1..workers {
            let team = &team;
            scope.spawn(move || team.help::<COUNT>(worker));
        }
        let mut scratch: Vec<u32> = Vec::new();
        for (b, batch) in plan.batches.iter().enumerate() {
            if batch.foreign {
                let mut table = team.table.write().expect("the table");
                if batch.begins {
                    table.begin_batch();
                }
                scratch.clear();
                let rows = batch.rounds.iter().flat_map(|r| &r.rows);
                for row in rows {
                    shipped_row::<N, false>(
                        &mut table,
                        &plan.sources,
                        row,
                        &mut scratch,
                        &mut Work::default(),
                    );
                }
                continue;
            }
            let clock = Instant::now();
            let held = team.table.read().expect("the table").count();
            team.table.write().expect("the table").begin_batch();
            let mut work: Vec<u32> = Vec::new();
            let rows: usize = batch.rounds.iter().map(|r| r.rows.len()).sum();
            let mut handles: Vec<Vec<u32>> = Vec::with_capacity(rows);
            for (r, round) in batch.rounds.iter().enumerate() {
                replay.rounds += 1;
                if readers && round.counts.terms as usize >= min_terms {
                    for piece in pieces(&round.rows, min_terms, split, cap) {
                        replay.reader_pieces += 1;
                        replay.merge_ns +=
                            team.piece::<COUNT>((b, r), piece, &mut work, &mut handles, &mut tally);
                    }
                } else {
                    let mut table = team.table.write().expect("the table");
                    for row in &round.rows {
                        handles.push(shipped_row::<N, COUNT>(
                            &mut table,
                            &plan.sources,
                            row,
                            &mut work,
                            &mut tally,
                        ));
                    }
                }
            }
            let built = Instant::now();
            let table = team.table.read().expect("the table");
            let columns = sort_columns(&table, order, &work, &mut handles);
            replay.rows_ns += (built - clock).as_nanos() as u64;
            replay.sort_ns += built.elapsed().as_nanos() as u64;
            tally.inserts += (table.count() - held) as u64;
            tally.sightings += work.len() as u64;
            if check.digest {
                replay.digest = fold_batch(replay.digest, &work, &columns, &handles);
            }
        }
        team.signal.finish();
    });
    for seat in &team.seats {
        let seat = seat.lock().expect("a seat").tally;
        tally.products += seat.products;
        tally.lookups += seat.lookups;
        tally.probes += seat.probes;
    }
    if check.digest {
        replay.digest = team.table.read().expect("the table").fold(replay.digest);
    }
    replay.work = tally;
    replay
}

fn splitmix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// The shape of a [`synthetic`] trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub batches: usize,
    /// Target rows a batch.
    pub targets: usize,
    /// Terms a source row, about.
    pub terms: usize,
    /// Reducer rows a batch, at most; the closure's searches go on past them.
    pub reducers: usize,
}

/// A closure-shaped trace from `seed` alone: batches of target rows and, column by column in
/// first-in, first-out order, searches of which about half bring a reducer row. For tests and
/// for a machine with no captured trace; it is no engine's stream.
pub fn synthetic<const N: usize>(seed: u64, shape: Shape) -> TableTrace {
    let mut state = seed;
    let mut below = |n: usize| (splitmix(&mut state) % n.max(1) as u64) as usize;
    let mut trace = TableTrace {
        variables: N,
        ..TableTrace::default()
    };
    let mut table = MonomialTable::<N>::default();
    let mut work = Vec::new();
    let monomial = |below: &mut dyn FnMut(usize) -> usize, top: usize, set: usize| {
        let mut exponents = [0u32; N];
        for _ in 0..set {
            exponents[below(N)] = below(top) as u32;
        }
        Monomial::<N>::new(&exponents)
    };
    // A batch of its own interns the first monomials, as an engine's inputs are: a batch
    // multiplies only what the table held when it began.
    trace.events.push(Event::Begin { foreign: false });
    table.begin_batch();
    let len = (4 * shape.terms).max(8) as u32;
    for _ in 0..len {
        let m = monomial(&mut below, 4, N);
        trace.push(&m);
        table.intern(m, hash(&m), &mut work);
    }
    trace.events.push(Event::Monos { at: 0, len });
    for _ in 0..shape.batches {
        trace.events.push(Event::Begin { foreign: false });
        table.begin_batch();
        work.clear();
        let carried = table.count();
        let mut row =
            |trace: &mut TableTrace, table: &mut MonomialTable<N>, work: &mut Vec<u32>| {
                let len = 1 + below(2 * shape.terms);
                let ids: Vec<u32> = (0..len).map(|_| below(carried) as u32).collect();
                let mult = monomial(&mut below, 3, 2);
                let hm = hash(&mult);
                for &id in &ids {
                    table.intern_times(id, &mult, hm, work);
                }
                trace.sources.push(ids);
                let event = Event::Times {
                    source: trace.sources.len() as u32 - 1,
                    mult: trace.push(&mult),
                };
                trace.events.push(event);
            };
        for _ in 0..shape.targets {
            row(&mut trace, &mut table, &mut work);
        }
        let (mut next, mut reducers) = (0, 0);
        while next < work.len() {
            trace.events.push(Event::Search { id: work[next] });
            next += 1;
            if reducers < shape.reducers && next % 2 == 0 {
                reducers += 1;
                row(&mut trace, &mut table, &mut work);
            }
        }
    }
    trace
}

#[cfg(test)]
mod tests {
    use super::*;

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
    const BOTH: Check = Check {
        digest: true,
        count: true,
    };

    fn rounds(workers: usize, min_terms: usize, split: usize) -> Arm {
        Arm::Rounds {
            workers,
            min_terms,
            split,
            cap: if split == 3 { 300 } else { 0 },
        }
    }

    fn reader(min_terms: usize, split: usize) -> Arm {
        Arm::Reader {
            min_terms,
            split,
            cap: 0,
        }
    }

    fn shape() -> Shape {
        Shape {
            batches: 6,
            targets: 12,
            terms: 20,
            reducers: 60,
        }
    }

    /// Hand-built batches are laid out by round with the serial table's counts: a row is of the
    /// round after its searched column's, and a lookup is an insert, a first sighting, a repeat
    /// of a column this round was first to hold, or none of them.
    #[test]
    fn test_a_plan_files_rows_and_lookups_by_round() {
        let mono = |e: [u32; 3]| Monomial::<3>::new(&e);
        let mut trace = TableTrace {
            variables: 3,
            ..TableTrace::default()
        };
        // The first batch interns x, y, x: ids 0 and 1.
        let at = trace.push(&mono([1, 0, 0]));
        trace.push(&mono([0, 1, 0]));
        trace.push(&mono([1, 0, 0]));
        trace.events.push(Event::Begin { foreign: false });
        trace.events.push(Event::Monos { at, len: 3 });
        // The second's target is z·{x, y, x}: xz (id 2, column 0) and yz (id 3, column 1) are
        // new, and the second xz repeats a column of its own round.
        trace.events.push(Event::Begin { foreign: false });
        trace.sources.push(vec![0, 1, 0]);
        let z = trace.push(&mono([0, 0, 1]));
        trace.events.push(Event::Times { source: 0, mult: z });
        // Column 0 is searched and brings y·{x, y}: xy (id 4, column 2) and y² (id 5, column 3).
        // Column 1 is searched and brings nothing.
        trace.sources.push(vec![0, 1]);
        let y = trace.push(&mono([0, 1, 0]));
        trace.events.push(Event::Search { id: 2 });
        trace.events.push(Event::Times { source: 1, mult: y });
        trace.events.push(Event::Search { id: 3 });
        // Column 2 is of round 1, so its row is of round 2: xy·{x} is new.
        trace.sources.push(vec![0]);
        let xy = trace.push(&mono([1, 1, 0]));
        trace.events.push(Event::Search { id: 4 });
        trace.events.push(Event::Times {
            source: 2,
            mult: xy,
        });
        trace.events.push(Event::Search { id: 5 });
        let plan = Plan::<3>::new(&trace).unwrap();
        let target = RoundCounts {
            rows: 1,
            terms: 3,
            longest_row: 3,
            inserts: 2,
            sightings: 2,
            repeats_in_round: 1,
            ..RoundCounts::default()
        };
        let closure = vec![
            target,
            RoundCounts {
                searches: 2,
                rows: 1,
                terms: 2,
                longest_row: 2,
                inserts: 2,
                sightings: 2,
                repeats_in_round: 0,
            },
            RoundCounts {
                searches: 2,
                rows: 1,
                terms: 1,
                longest_row: 1,
                inserts: 1,
                sightings: 1,
                repeats_in_round: 0,
            },
        ];
        assert_eq!(plan.counts(), vec![vec![target], closure]);
        assert_eq!(plan.batches[1].rounds[1].rows[0].lead, 0);
        assert_eq!(plan.batches[1].rounds[2].rows[0].lead, 2);
        // A row that multiplies what its own batch inserted is no symbolic batch's.
        trace.sources[2] = vec![4];
        assert!(Plan::<3>::new(&trace).is_err());
    }

    /// A plan refuses a trace of another variable count, a product or a search of an id the
    /// table does not hold, and a search of a column the batch does not hold.
    #[test]
    fn test_a_plan_refuses_a_trace_that_is_no_closure() {
        let base = synthetic::<4>(7, shape());
        assert!(Plan::<5>::new(&base).is_err());
        let mut absent = base.clone();
        absent.sources[0][0] = u32::MAX - 7;
        assert!(Plan::<4>::new(&absent).is_err());
        let mut unsearchable = base.clone();
        unsearchable.events.push(Event::Search { id: u32::MAX - 7 });
        assert!(Plan::<4>::new(&unsearchable).is_err());
        let mut unheld = base.clone();
        unheld.events.push(Event::Begin { foreign: false });
        unheld.events.push(Event::Search { id: 0 });
        assert!(Plan::<4>::new(&unheld).is_err());
        assert!(Plan::<4>::new(&base).is_ok());
    }

    /// On generated streams the readers and the merge, one reader alone and 2, 3, 4 and 8
    /// workers, a round whole or cut into pieces, leave every
    /// batch's column list, sorted columns and renumbered rows and the table itself (ids,
    /// monomials, batch marks and slots) as the shipped lookups do, with as many products,
    /// lookups, inserts and first sightings.
    #[test]
    fn test_readers_and_a_merge_end_as_the_serial_table() {
        for seed in [1653, 1654, 1655] {
            let plan = Plan::<5>::new(&synthetic::<5>(seed, shape())).unwrap();
            let shipped = replay(&plan, ORDER, Arm::Shipped, BOTH);
            assert!(shipped.work.inserts > 100 && shipped.rounds > 12);
            let counts = plan.counts();
            let built = counts.iter().flatten().filter(|r| r.rows > 0).count() as u64;
            for (workers, split) in [(1, 0), (1, 2), (2, 0), (3, 2), (8, 0), (8, 4), (4, 3)] {
                let arm = if workers == 1 {
                    reader(0, split)
                } else {
                    rounds(workers, 0, split)
                };
                let read = replay(&plan, ORDER, arm, BOTH);
                assert_eq!(
                    read.digest, shipped.digest,
                    "seed {seed}, {workers} workers, split {split}"
                );
                assert!(read.reader_pieces >= built);
                assert_eq!(read.reader_pieces == built, split == 0);
                let (a, b) = (read.work, shipped.work);
                assert_eq!(
                    (a.products, a.lookups, a.inserts, a.sightings),
                    (b.products, b.lookups, b.inserts, b.sightings)
                );
                assert!(a.deferred >= a.sightings && a.merged >= a.sightings);
                assert!(a.merged <= a.deferred);
            }
        }
    }

    /// Below the round floor the rounds arm is the shipped lookups exactly: no round goes to a
    /// reader, and the work, the probe lengths among it, and the digest are the shipped arm's.
    #[test]
    fn test_one_worker_below_the_floor_is_the_serial_table() {
        let plan = Plan::<5>::new(&synthetic::<5>(31, shape())).unwrap();
        let shipped = replay(&plan, ORDER, Arm::Shipped, BOTH);
        let floor = replay(&plan, ORDER, rounds(1, usize::MAX, 4), BOTH);
        assert_eq!(floor.reader_pieces, 0);
        assert_eq!(floor.work, shipped.work);
        assert_eq!(floor.digest, shipped.digest);
        assert!(shipped.work.probes >= shipped.work.lookups);
        assert_eq!(shipped.work.deferred, 0);
    }

    /// One worker takes the shipped lookups whatever the round floor: no round goes to a reader,
    /// nothing is deferred or merged, and the work, probe lengths included, and the digest are
    /// the shipped arm's.
    #[test]
    fn test_one_worker_takes_the_shipped_lookups() {
        let plan = Plan::<5>::new(&synthetic::<5>(33, shape())).unwrap();
        let shipped = replay(&plan, ORDER, Arm::Shipped, BOTH);
        for split in [0, 2, 4] {
            let one = replay(&plan, ORDER, rounds(1, 0, split), BOTH);
            assert_eq!(one.reader_pieces, 0, "split {split}");
            assert_eq!((one.work.deferred, one.work.merged), (0, 0));
            assert_eq!(one.work, shipped.work);
            assert_eq!(one.digest, shipped.digest);
            assert_eq!(one.rounds, shipped.rounds);
        }
        // Two workers on the same plan do go to the readers.
        assert!(replay(&plan, ORDER, rounds(2, 0, 0), BOTH).reader_pieces > 0);
    }

    /// A reader's probes are the shipped lookup's on every term the table already answered, so
    /// one reader alone reads at least as many slots as lookups and defers exactly the
    /// lookups the plan counted as a round's first sightings and its repeats of them.
    #[test]
    fn test_one_reader_defers_what_the_plan_counted() {
        let plan = Plan::<5>::new(&synthetic::<5>(32, shape())).unwrap();
        let read = replay(&plan, ORDER, reader(0, 0), BOTH);
        let counted: u64 = plan
            .counts()
            .iter()
            .flatten()
            .map(|r| r.sightings + r.repeats_in_round)
            .sum();
        assert_eq!(read.work.deferred, counted);
        assert_eq!(read.work.merged, read.work.sightings);
        assert!(read.work.probes >= read.work.lookups);
        // Cut into pieces, a round's later pieces find the earlier ones' columns held.
        let cut = replay(&plan, ORDER, reader(0, 2), BOTH);
        assert!(cut.work.deferred < read.work.deferred);
        assert_eq!(cut.work.merged, cut.work.sightings);
    }

    /// A round is cut into contiguous pieces that cover it: the first of `first` terms, each
    /// later one `split` times the one before up to the cap, a short remainder joining the
    /// piece before it; below a split of 2 it is one piece.
    #[test]
    fn test_pieces_cover_a_round_in_order() {
        let row = |terms: u32| Row::<2> {
            lead: NONE,
            terms,
            kind: Kind::Monos(Vec::new()),
        };
        let rows: Vec<Row<2>> = (0..64).map(|_| row(10)).collect();
        assert_eq!(pieces(&rows, 10, 0, 0), vec![0..64]);
        assert_eq!(pieces(&rows, 10, 4, 0), vec![0..1, 1..5, 5..21, 21..64]);
        let capped = pieces(&rows, 10, 4, 100);
        assert_eq!(capped[..4], [0..1, 1..5, 5..15, 15..25]);
        assert_eq!(capped.last(), Some(&(55..64)));
        assert_eq!(pieces(&rows[..3], 20, 2, 0), vec![0..3]);
        assert_eq!(pieces(&rows[..1], 20, 4, 0), vec![0..1]);
        assert!(pieces::<2>(&[], 10, 4, 0).is_empty());
    }

    /// Many readers and few writers: sixteen workers on rounds of every size, whole and cut
    /// into pieces, where a merge's inserts land between two spells of reads, give the serial
    /// digest on every one of a run of replays, and a floor that sends the narrow rounds to one
    /// thread gives it too.
    #[test]
    fn test_sixteen_readers_under_contention_give_the_serial_digest() {
        let wide = Shape {
            batches: 10,
            targets: 64,
            terms: 48,
            reducers: 400,
        };
        let plan = Plan::<6>::new(&synthetic::<6>(99, wide)).unwrap();
        let digest = Check {
            digest: true,
            count: false,
        };
        let shipped = replay(&plan, ORDER, Arm::Shipped, digest);
        for attempt in 0..12 {
            let floor = if attempt % 3 == 2 { 2_000 } else { 0 };
            let read = replay(&plan, ORDER, rounds(16, floor, attempt % 5), digest);
            assert_eq!(read.digest, shipped.digest, "attempt {attempt}");
            assert!(read.reader_pieces > 0);
        }
    }

    /// A worker lists a monomial once: one the table holds by its id, one it does not by its
    /// exponents, and both keep their index when the list's slots grow.
    #[test]
    fn test_a_pending_list_holds_each_monomial_once() {
        let mut pending = Pending::<3>::default();
        let mono = |k: u32| Monomial::<3>::new(&[k, k % 7, 1]);
        let mut first = Vec::new();
        for k in 0..1_000u32 {
            let m = mono(k);
            let id = if k % 2 == 0 { k } else { NONE };
            first.push(pending.note(id, &m, hash(&m)));
        }
        assert_eq!(pending.keys.len(), 1_000);
        for k in 0..1_000u32 {
            let m = mono(k);
            let id = if k % 2 == 0 { k } else { NONE };
            assert_eq!(pending.note(id, &m, hash(&m)), first[k as usize]);
        }
        assert_eq!(pending.keys.len(), 1_000);
        pending.clear();
        let m = mono(5);
        assert_eq!(pending.note(NONE, &m, hash(&m)), 0);
    }

    /// A reader's lookup writes nothing and tells a column of the batch from a monomial an
    /// earlier batch left and from one the table has never held.
    #[test]
    fn test_a_read_tells_held_from_carried_from_absent() {
        let mono = |e: [u32; 3]| Monomial::<3>::new(&e);
        let (a, b, c) = (mono([1, 0, 0]), mono([0, 2, 0]), mono([0, 0, 3]));
        let mut table = MonomialTable::<3>::default();
        table.begin_batch();
        let mut work = Vec::new();
        table.intern(a, hash(&a), &mut work);
        table.begin_batch();
        work.clear();
        table.intern(b, hash(&b), &mut work);
        let before = table.fold(0);
        assert_eq!(table.read(&a, hash(&a)), Read::Carried(0));
        assert_eq!(table.read(&b, hash(&b)), Read::Held(0));
        assert_eq!(table.read(&c, hash(&c)), Read::Absent);
        assert_eq!(table.times(0, &b, hash(&b)), (a * b, hash(&(a * b))));
        assert_eq!((table.held(0), table.held(1)), (None, Some(0)));
        assert_eq!(table.fold(0), before);
        assert_eq!(table.count(), 2);
    }

    /// A trace survives its bytes, and bytes that are cut short, carry a foreign tag or point
    /// outside the trace are refused.
    #[test]
    fn test_a_trace_survives_its_bytes() {
        let trace = synthetic::<4>(3, shape());
        let bytes = trace.to_bytes();
        assert_eq!(TableTrace::from_bytes(&bytes).unwrap(), trace);
        assert!(TableTrace::from_bytes(&bytes[..bytes.len() - 1]).is_err());
        assert!(TableTrace::from_bytes(&bytes[1..]).is_err());
        let mut longer = bytes.clone();
        longer.push(0);
        assert!(TableTrace::from_bytes(&longer).is_err());
        let mut stray = trace.clone();
        stray.events.push(Event::Times {
            source: stray.sources.len() as u32,
            mult: 0,
        });
        assert!(TableTrace::from_bytes(&stray.to_bytes()).is_err());
    }
}

#[cfg(all(test, feature = "research-table-trace"))]
mod recorded {
    use super::*;
    use crate::{
        fields::Zp2147483647,
        grobner::{
            benchmark_systems::{eco, katsura, noon},
            sigf4::{sig_f4_reported, table_trace::record, SigF4Options},
        },
        MultivariatePolynomial,
    };

    const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    fn check<const N: usize>(name: &str, system: &[MultivariatePolynomial<N, Zp2147483647>]) {
        let options = SigF4Options::default();
        let (plain, _) = sig_f4_reported(system, ORDER, &options);
        let ((basis, statistics), traces) = record(|| sig_f4_reported(system, ORDER, &options));
        assert_eq!(
            basis.unwrap(),
            plain.unwrap(),
            "{name}: recording moved the basis"
        );
        assert_eq!(traces.len(), 1, "{name}: one table a run");
        let trace = TableTrace::from_bytes(&traces[0].to_bytes()).unwrap();
        let plan = Plan::<N>::new(&trace).unwrap();
        let counts = plan.counts();
        assert_eq!(counts.len(), statistics.batches, "{name}: batches");
        let reducers: u64 = counts.iter().flat_map(|b| &b[1..]).map(|r| r.rows).sum();
        assert_eq!(reducers, statistics.reducer_rows as u64, "{name}");
        for batch in &counts {
            // A round's searches are the round before's first sightings.
            for pair in batch.windows(2) {
                assert_eq!(pair[1].searches, pair[0].sightings, "{name}");
            }
        }
        let both = Check {
            digest: true,
            count: true,
        };
        let shipped = replay(&plan, ORDER, Arm::Shipped, both);
        let planned: u64 = counts.iter().flatten().map(|r| r.terms).sum();
        assert_eq!(shipped.work.lookups, planned, "{name}");
        for workers in [1, 2, 4, 8] {
            for (min_terms, split, cap) in [(0, 0, 0), (512, 4, 0), (64, 2, 4_096)] {
                let arm = Arm::Rounds {
                    workers,
                    min_terms,
                    split,
                    cap,
                };
                let alone = Arm::Reader {
                    min_terms,
                    split,
                    cap,
                };
                for arm in [arm, alone] {
                    let read = replay(&plan, ORDER, arm, both);
                    assert_eq!(read.digest, shipped.digest, "{name} at {workers}");
                    let (a, b) = (read.work, shipped.work);
                    assert_eq!(
                        (a.products, a.lookups, a.inserts, a.sightings),
                        (b.products, b.lookups, b.inserts, b.sightings),
                        "{name} at {workers}"
                    );
                }
            }
        }
    }

    /// On the engine's own lookup streams (Katsura-7, Eco-7 and Noon-5 at 2³¹ − 1) recording
    /// leaves the basis alone, the plan has the engine's batches and reducer rows, and the
    /// rounds arm at 1, 2, 4 and 8 workers and one reader alone end as the shipped lookups do:
    /// ids, columns, rows and table.
    #[test]
    fn test_recorded_streams_replay_to_the_serial_table() {
        check("katsura-7", &katsura::<7, Zp2147483647>());
        check("eco-7", &eco::<7, Zp2147483647>());
        check("noon-5", &noon::<5, Zp2147483647>());
    }

    /// Nothing is recorded outside `record`, and a packed table records nothing.
    #[test]
    fn test_only_an_armed_hashed_table_records() {
        let system = katsura::<5, Zp2147483647>();
        let options = SigF4Options::default();
        let _ = sig_f4_reported(&system, ORDER, &options);
        let (_, none) = record(|| ());
        assert!(none.is_empty());
        let packed = SigF4Options {
            tuning: crate::grobner::sigf4::SignatureTuning {
                packed_keys: true,
                ..(SigF4Options::default()).tuning
            },
            ..SigF4Options::default()
        };
        let (_, traces) = record(|| sig_f4_reported(&system, ORDER, &packed));
        assert!(traces.is_empty());
    }
}
