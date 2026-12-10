//! #1652: symbolic preprocessing's rounds on the team, with #1653's table.
//!
//! The ids stay the serial stage's because the table changes only at the first lookup of a
//! monomial the table or the batch does not hold, and the merge makes exactly those lookups, on
//! one thread, in the serial order (`docs/research/1653-round-table.md` §3). Nothing generic over
//! the field crosses a thread: a piece's terms are copied out of the basis as table ids.

use std::{
    mem,
    ops::Range,
    sync::{
        atomic::{
            AtomicBool, AtomicU64, AtomicUsize,
            Ordering::{Acquire, Relaxed, Release},
        },
        Condvar, Mutex, RwLock,
    },
};

use super::{
    engine::NONE,
    table::{MonomialTable, Read},
};
use crate::Monomial;

/// Marks a placeholder in a row a reader built; first-occurrence ids stay below it.
const DEFERRED: u32 = 1 << 31;
/// Chunks a piece is dealt in, per worker: enough that a long row does not hold a worker's share.
const CHUNKS_PER_WORKER: usize = 4;
/// Checks of the phase counter a parked worker makes before it sleeps.
const SPINS: u32 = 4_000;
/// Placeholders below which the calling thread fills them itself and wakes nobody.
const FIX_ALONE: usize = 4_096;
/// Terms of a batch below which its renumbering stays on the calling thread.
const RENUMBER_ALONE: usize = 1 << 16;

/// A round of fewer terms than the first of these is built on the calling thread; a wider one is
/// read in pieces, the first of that many terms and each later one `split` times the one before,
/// at most `cap` terms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Shape {
    pub min_terms: usize,
    pub split: usize,
    pub cap: usize,
}

/// #1653's screen's pieces, capped so that the copy of a piece's ids stays a few megabytes.
const SHAPE: Shape = Shape {
    min_terms: 16_384,
    split: 4,
    cap: 1 << 20,
};

#[cfg(test)]
thread_local! {
    /// The shape the engine on this thread reads in place of [`SHAPE`].
    pub(super) static TEST_SHAPE: std::cell::Cell<Option<Shape>> = const { std::cell::Cell::new(None) };
}

pub(super) fn shape() -> Shape {
    #[cfg(test)]
    if let Some(shape) = TEST_SHAPE.with(std::cell::Cell::get) {
        return shape;
    }
    SHAPE
}

/// A round's rows, by their term counts, cut into the pieces `shape` gives: contiguous, in
/// order, covering every row. A remainder below the first piece's size joins the piece before.
pub(super) fn pieces(terms: &[usize], shape: Shape) -> Vec<Range<usize>> {
    if terms.is_empty() {
        return Vec::new();
    }
    if shape.split < 2 {
        return std::iter::once(0..terms.len()).collect();
    }
    let cap = if shape.cap == 0 {
        usize::MAX
    } else {
        shape.cap
    };
    let mut out: Vec<Range<usize>> = Vec::new();
    let (mut start, mut held, mut size) = (0, 0usize, shape.min_terms.clamp(1, cap));
    for (k, &t) in terms.iter().enumerate() {
        held += t;
        if held >= size {
            out.push(start..k + 1);
            (start, held) = (k + 1, 0);
            size = size.saturating_mul(shape.split).min(cap);
        }
    }
    match out.last_mut() {
        Some(last) if held < shape.min_terms.max(1) => last.end = terms.len(),
        _ if start < terms.len() => out.push(start..terms.len()),
        _ => {}
    }
    out
}

/// One row of a piece: `mult` times the table ids `terms` of the piece's [`Piece::ids`], after
/// `lead`, the handle of the column a reducer row was found for (`NONE` for a target).
#[derive(Clone, Copy)]
pub(super) struct RowSpec<const N: usize> {
    pub terms: (usize, usize),
    pub mult: Monomial<N>,
    pub hm: u64,
    pub lead: u32,
}

/// A piece's rows and the run-wide ids they multiply, copied out of the basis by the caller.
pub(super) struct Piece<const N: usize> {
    pub ids: Vec<u32>,
    pub rows: Vec<RowSpec<N>>,
}

impl<const N: usize> Default for Piece<N> {
    fn default() -> Self {
        Self {
            ids: Vec::new(),
            rows: Vec::new(),
        }
    }
}

impl<const N: usize> Piece<N> {
    pub(super) fn clear(&mut self) {
        self.ids.clear();
        self.rows.clear();
    }
}

/// A worker's deferred lookups in one piece: each monomial once, in the order first met.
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

    #[inline]
    fn tag(id: u32, h: u64) -> u64 {
        if id == NONE {
            h | ABSENT
        } else {
            u64::from(id)
        }
    }

    /// The index of `m`'s key, listing it if this is its first lookup here. `id` is its run-wide
    /// id or `NONE`, and `h` its hash.
    #[inline]
    fn note(&mut self, id: u32, m: &Monomial<N>, h: u64) -> u32 {
        let tag = Self::tag(id, h);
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
            self.slots[slot] = (Self::tag(key.id, key.hash), k as u32 + 1);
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

/// One row by a reader, into `out`, which the calling thread allocated. A term the table cannot
/// answer gets `DEFERRED | key` and its place in the row goes to `fixes` as `(k, place)`.
#[inline]
fn read_row<const N: usize>(
    table: &MonomialTable<N>,
    ids: &[u32],
    (k, row): (u32, &RowSpec<N>),
    out: &mut Vec<u32>,
    pending: &mut Pending<N>,
    fixes: &mut Vec<(u32, u32)>,
) {
    let terms = &ids[row.terms.0..row.terms.1];
    if row.lead != NONE {
        out.push(row.lead);
    }
    for &id in terms {
        let (m, h) = table.times(id, &row.mult, row.hm);
        let found = match table.read(&m, h) {
            Read::Held(local) => {
                out.push(local);
                continue;
            }
            Read::Carried(id) => id,
            Read::Absent => NONE,
        };
        fixes.push((k, out.len() as u32));
        out.push(DEFERRED | pending.note(found, &m, h));
    }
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

/// The piece the team is building.
struct Job<const N: usize> {
    phase: Phase,
    piece: Piece<N>,
    /// Chunk `c` is rows `bounds[c]..bounds[c + 1]` of the piece.
    bounds: Vec<usize>,
    chunks: Vec<Mutex<Option<Chunk>>>,
    /// Per chunk, its rows' storage. The calling thread allocates it: a row outlives the stage,
    /// and one a helper allocated would leave its memory in that thread's arena when freed.
    outs: Vec<Mutex<Vec<Vec<u32>>>>,
    next: AtomicUsize,
}

impl<const N: usize> Default for Job<N> {
    fn default() -> Self {
        Self {
            phase: Phase::Scan,
            piece: Piece::default(),
            bounds: Vec::new(),
            chunks: Vec::new(),
            outs: Vec::new(),
            next: AtomicUsize::new(0),
        }
    }
}

struct Seat<const N: usize> {
    pending: Pending<N>,
    /// The chunks of the open piece this worker built.
    built: Vec<usize>,
}

impl<const N: usize> Default for Seat<N> {
    fn default() -> Self {
        Self {
            pending: Pending::default(),
            built: Vec::new(),
        }
    }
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
        #[cfg(feature = "research-team-idle")]
        let _waiting = super::team_idle::wait(super::team_idle::Wait::Helpers);
        let mut spins = 0u32;
        while self.left.load(Acquire) != 0 {
            std::hint::spin_loop();
            spins = spins.saturating_add(1);
            if spins > SPINS {
                std::thread::yield_now();
            }
        }
    }

    /// Blocks until a phase later than `seen` starts; `false` when the stage is over.
    fn next(&self, seen: &mut u64) -> bool {
        #[cfg(feature = "research-team-idle")]
        let _waiting = super::team_idle::wait(super::team_idle::Wait::Work);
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

/// The readers of one batch's symbolic stage: the calling thread is worker 0, and workers 1 on
/// run [`Team::help`] until [`Team::finish`]. The table is the engine's, lent for each scan.
pub(super) struct Team<const N: usize> {
    table: RwLock<Option<MonomialTable<N>>>,
    job: RwLock<Job<N>>,
    seats: Vec<Mutex<Seat<N>>>,
    signal: Signal,
}

/// Ends the team's helpers when dropped, also when the calling thread unwinds.
pub(super) struct Finish<'a, const N: usize>(pub &'a Team<N>);

impl<const N: usize> Drop for Finish<'_, N> {
    fn drop(&mut self) {
        self.0.signal.finish();
    }
}

impl<const N: usize> Team<N> {
    pub(super) fn new(workers: usize) -> Self {
        Self {
            table: RwLock::new(None),
            job: RwLock::new(Job::default()),
            seats: (0..workers.max(1)).map(|_| Mutex::default()).collect(),
            signal: Signal::default(),
        }
    }

    pub(super) fn workers(&self) -> usize {
        self.seats.len()
    }

    /// Builds chunks of the open piece until none is left, on a table nobody writes.
    fn scan(&self, worker: usize) {
        let job = self.job.read().expect("the job");
        let table = self.table.read().expect("the table");
        let table = table.as_ref().expect("the table is lent for a scan");
        let mut seat = self.seats[worker].lock().expect("a seat");
        let seat = &mut *seat;
        let rows = &job.piece.rows;
        loop {
            let c = job.next.fetch_add(1, Relaxed);
            if c >= job.chunks.len() {
                break;
            }
            let (from, to) = (job.bounds[c], job.bounds[c + 1]);
            let first_key = seat.pending.keys.len();
            let mut fixes = Vec::new();
            let mut built = mem::take(&mut *job.outs[c].lock().expect("a chunk's rows"));
            for (k, (row, out)) in rows[from..to].iter().zip(&mut built).enumerate() {
                read_row(
                    table,
                    &job.piece.ids,
                    (k as u32, row),
                    out,
                    &mut seat.pending,
                    &mut fixes,
                );
            }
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

    /// A helper's loop: each phase the caller starts, until [`Finish`].
    pub(super) fn help(&self, worker: usize) {
        let mut seen = 0;
        while self.signal.next(&mut seen) {
            let _leaving = Leaving(&self.signal);
            let phase = self.job.read().expect("the job").phase;
            match phase {
                Phase::Scan => self.scan(worker),
                Phase::Fix => self.fix(worker),
            }
        }
    }

    /// `piece`'s rows on the readers, appended to `handles` as the shipped lookups would build
    /// them: the table is lent to the team for the scan, and the lookups it could not answer
    /// are made afterwards on this thread, chunk by chunk in row order. `piece` comes back
    /// cleared, its storage kept.
    pub(super) fn read(
        &self,
        table: &mut MonomialTable<N>,
        piece: &mut Piece<N>,
        work: &mut Vec<u32>,
        handles: &mut Vec<Vec<u32>>,
    ) {
        let rows = piece.rows.len();
        if rows == 0 {
            return;
        }
        let terms: usize = piece.ids.len();
        let chunks = (self.seats.len() * CHUNKS_PER_WORKER).min(rows);
        let share = terms.div_ceil(chunks).max(1);
        let mut bounds = vec![0];
        let mut held = 0usize;
        for (k, row) in piece.rows.iter().enumerate() {
            held += row.terms.1 - row.terms.0;
            if held >= share && k + 1 < rows {
                bounds.push(k + 1);
                held = 0;
            }
        }
        bounds.push(rows);
        {
            let mut job = self.job.write().expect("the job");
            mem::swap(&mut job.piece, piece);
            job.phase = Phase::Scan;
            job.chunks = (1..bounds.len()).map(|_| Mutex::new(None)).collect();
            job.outs = bounds
                .windows(2)
                .map(|w| {
                    let rows = job.piece.rows[w[0]..w[1]].iter();
                    Mutex::new(
                        rows.map(|r| {
                            Vec::with_capacity(r.terms.1 - r.terms.0 + usize::from(r.lead != NONE))
                        })
                        .collect(),
                    )
                })
                .collect();
            job.bounds = bounds;
            job.next = AtomicUsize::new(0);
        }
        *self.table.write().expect("the table") =
            Some(mem::replace(table, MonomialTable::vacant()));
        let helpers = self.seats.len() - 1;
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::SymbolicScan);
        self.signal.start(helpers);
        self.scan(0);
        self.signal.wait();
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        *table = self
            .table
            .write()
            .expect("the table")
            .take()
            .expect("the lent table");

        // Every listed monomial, chunk by chunk in row order, on the shipped lookups.
        let mut deferred = 0;
        #[cfg(feature = "research-team-idle")]
        let stage = super::team_idle::stage(super::team_idle::Stage::SymbolicMerge);
        {
            let job = self.job.read().expect("the job");
            for chunk in &job.chunks {
                let chunk = chunk.lock().expect("a chunk");
                let chunk = chunk.as_ref().expect("every chunk of the piece was built");
                let mut seat = self.seats[chunk.worker].lock().expect("a seat");
                let pending = &mut seat.pending;
                debug_assert_eq!(pending.answers.len(), chunk.keys.start);
                for key in &pending.keys[chunk.keys.clone()] {
                    pending.answers.push(if key.id == NONE {
                        table.intern(key.mono, key.hash, work)
                    } else {
                        table.local(key.id, work)
                    });
                }
                deferred += chunk.fixes.len();
            }
        }
        #[cfg(feature = "research-team-idle")]
        super::team_idle::enter(super::team_idle::Stage::SymbolicFix);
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
        #[cfg(feature = "research-team-idle")]
        drop(stage);
        let mut job = self.job.write().expect("the job");
        for chunk in &job.chunks {
            let mut chunk = chunk
                .lock()
                .expect("a chunk")
                .take()
                .expect("a built chunk");
            handles.append(&mut chunk.rows);
        }
        mem::swap(&mut job.piece, piece);
        piece.clear();
    }
}

/// Every handle replaced by its column's place, on `workers` threads when the rows are long
/// enough to be worth it.
pub(super) fn renumber(handles: &mut [Vec<u32>], position: &[u32], workers: usize) {
    let terms: usize = handles.iter().map(Vec::len).sum();
    let one = |rows: &mut [Vec<u32>]| {
        for row in rows {
            for h in row.iter_mut() {
                *h = position[*h as usize];
            }
        }
    };
    if workers < 2 || terms < RENUMBER_ALONE {
        one(handles);
        return;
    }
    // Parts of about equal terms, more than workers so that a long row does not hold one back.
    let parts = (workers * CHUNKS_PER_WORKER).min(handles.len());
    let share = terms.div_ceil(parts).max(1);
    let mut cut: Vec<Mutex<&mut [Vec<u32>]>> = Vec::with_capacity(parts);
    let mut rest = handles;
    while !rest.is_empty() {
        let mut held = 0;
        let mut k = 0;
        while k < rest.len() && held < share {
            held += rest[k].len();
            k += 1;
        }
        let (part, tail) = rest.split_at_mut(k);
        cut.push(Mutex::new(part));
        rest = tail;
    }
    let next = AtomicUsize::new(0);
    let outcomes = crate::util::team::run(workers.min(cut.len()), |_| loop {
        let p = next.fetch_add(1, Relaxed);
        let Some(part) = cut.get(p) else { break };
        one(&mut part.lock().expect("a part"));
    });
    for outcome in outcomes {
        if let Err(payload) = outcome {
            std::panic::resume_unwind(payload);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Shape, TEST_SHAPE};
    use crate::{
        fields::{BabyBear, KoalaBear, Mersenne31, PrimeFieldElement64},
        grobner::{
            benchmark_systems::{eco, katsura, noon},
            sigf4::{sig_f4_reported, SigF4Options, SigF4Statistics},
        },
        poly::MonomialOrder,
        FiniteField, Monomial, MultivariatePolynomial,
    };

    type Prime64 = PrimeFieldElement64<18446744073709551557>;
    const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

    /// Every round on the readers, in pieces small enough that a round is several of them.
    const EVERY_ROUND: Shape = Shape {
        min_terms: 0,
        split: 2,
        cap: 256,
    };

    /// Chandrasekhar's H-equation collocated at `μ_i = i/N` with albedo 51/50, as the panel's
    /// `gen-chandrasekhar-h-N` (`tools/m34_public_corpus.py`): `2N·H_i − c·H_i·Σ_j i/(i+j)·H_j −
    /// 2N` for each `i`.
    fn chandrasekhar_h<const N: usize, F: FiniteField>() -> Vec<MultivariatePolynomial<N, F>> {
        let n = N as u64;
        (1..=N)
            .map(|i| {
                let mut linear = [0; N];
                linear[i - 1] = 1;
                let mut terms = vec![
                    (Monomial::new(&linear), F::new(2 * n)),
                    (Monomial::one(), -F::new(2 * n)),
                ];
                for j in 1..=N {
                    let mut e = [0; N];
                    e[i - 1] += 1;
                    e[j - 1] += 1;
                    let c = F::new(51 * i as u64) * F::new(50 * (i + j) as u64).inverse();
                    terms.push((Monomial::new(&e), -c));
                }
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    /// Dense quadratics in `N` variables, `2N` equations, vanishing at a planted point: the
    /// dense MQ family, small. Coefficients from `splitmix64` on `seed`.
    fn dense_quadratics<const N: usize, F: FiniteField>(
        seed: u64,
    ) -> Vec<MultivariatePolynomial<N, F>> {
        let mut state = seed;
        let mut next = move || {
            state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = state;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        };
        let point: Vec<F> = (0..N).map(|_| F::new(next())).collect();
        let mut support = Vec::new();
        for i in 0..N {
            for j in i..N {
                let mut e = [0; N];
                e[i] += 1;
                e[j] += 1;
                support.push(Monomial::new(&e));
            }
            let mut e = [0; N];
            e[i] = 1;
            support.push(Monomial::new(&e));
        }
        (0..2 * N)
            .map(|_| {
                let mut terms: Vec<(Monomial<N>, F)> =
                    support.iter().map(|m| (*m, F::new(next() | 1))).collect();
                let value = terms.iter().fold(F::zero(), |acc, (m, c)| {
                    let mut v = *c;
                    for (x, e) in point.iter().zip(m.exponents()) {
                        for _ in 0..*e {
                            v *= *x;
                        }
                    }
                    acc + v
                });
                terms.push((Monomial::one(), -value));
                MultivariatePolynomial::new(&terms)
            })
            .collect()
    }

    fn counters(s: &SigF4Statistics) -> Vec<usize> {
        vec![
            s.batches,
            s.targets,
            s.reducer_rows,
            s.coefficient_products as usize,
            s.products_on_zero_rows as usize,
            s.reductions_to_zero,
            s.zero_rows,
            s.promoted_reducers,
            s.elements_added,
            s.signature_basis_elements,
            s.signature_basis_terms,
            s.signature_basis_term_bytes,
            s.reduced_basis_elements,
            s.max_matrix_rows,
            s.max_matrix_columns,
            s.lane_batches,
            s.scan_batches,
            s.band_rows,
            s.claim_peak_live_bytes,
            s.interreduction_columns,
            s.interreduction_nonzeros,
            s.signature_metadata_bytes,
        ]
    }

    /// The run with the team against the run without, at `options`: the same basis, queued
    /// pairs, batches and work counters. Returns the pieces the team read.
    fn team_agrees<const N: usize, F: FiniteField>(
        system: &[MultivariatePolynomial<N, F>],
        options: &SigF4Options,
    ) -> usize {
        let run = |parallel_symbolic| {
            let options = SigF4Options {
                tuning: crate::grobner::sigf4::SignatureTuning {
                    parallel_symbolic,
                    check_signatures: true,
                    ..(options.clone()).tuning
                },
                ..options.clone()
            };
            sig_f4_reported(system, GREVLEX, &options)
        };
        let (expected, before) = run(false);
        let (actual, after) = run(true);
        assert_eq!(before.symbolic_pieces, 0, "the switch was off");
        assert_eq!(actual.unwrap(), expected.unwrap(), "bases differ");
        assert_eq!(after.pair_trace, before.pair_trace, "queued pairs differ");
        assert_eq!(after.batch_trace, before.batch_trace, "batches differ");
        assert_eq!(counters(&after), counters(&before), "counters differ");
        after.symbolic_pieces
    }

    /// Every kernel family's small sibling at one field, at 1, 2, 4 and 8 workers: the team
    /// keeps everything, reads nothing at one worker, and reads pieces above it.
    fn every_family<F: FiniteField>(options: &SigF4Options) -> usize {
        team_agrees(&eco::<8, F>(), options)
            + team_agrees(&katsura::<7, F>(), options)
            + team_agrees(&chandrasekhar_h::<6, F>(), options)
            + team_agrees(&dense_quadratics::<6, F>(0), options)
            + team_agrees(&dense_quadratics::<6, F>(1), options)
            + team_agrees(&noon::<5, F>(), options)
    }

    fn at_every_count<F: FiniteField>() {
        for workers in [1, 2, 4, 8] {
            let options = SigF4Options {
                workers,
                ..SigF4Options::default()
            };
            let pieces = every_family::<F>(&options);
            if workers == 1 || cfg!(feature = "research-sigf4-split") {
                assert_eq!(pieces, 0, "the run uses serial symbolic lookups");
            } else {
                assert!(pieces > 0, "the team read nothing at {workers} workers");
            }
        }
    }

    /// #1652: with every round on the team, the basis, pairs, batches and work counters are the
    /// serial stage's on Eco, Katsura, Chandrasekhar-H, dense MQ and Noon at 2³¹ − 1, at 1, 2, 4
    /// and 8 workers, and one worker never reaches the readers.
    #[test]
    fn test_the_team_keeps_everything_at_2_31_minus_1() {
        TEST_SHAPE.with(|s| s.set(Some(EVERY_ROUND)));
        at_every_count::<Mersenne31>();
        TEST_SHAPE.with(|s| s.set(None));
    }

    /// #1652: the same at BabyBear.
    #[test]
    fn test_the_team_keeps_everything_at_babybear() {
        TEST_SHAPE.with(|s| s.set(Some(EVERY_ROUND)));
        at_every_count::<BabyBear>();
        TEST_SHAPE.with(|s| s.set(None));
    }

    /// #1652: the same at KoalaBear.
    #[test]
    fn test_the_team_keeps_everything_at_koalabear() {
        TEST_SHAPE.with(|s| s.set(Some(EVERY_ROUND)));
        at_every_count::<KoalaBear>();
        TEST_SHAPE.with(|s| s.set(None));
    }

    /// #1652: the same at 2⁶⁴ − 59, a field outside the 31-bit lane.
    #[test]
    fn test_the_team_keeps_everything_at_a_64_bit_prime() {
        TEST_SHAPE.with(|s| s.set(Some(EVERY_ROUND)));
        at_every_count::<Prime64>();
        TEST_SHAPE.with(|s| s.set(None));
    }

    /// #1652: beside the parallel cascade, and at the shipped round floor (which these small
    /// systems mostly stay under), the team keeps everything too.
    #[test]
    fn test_the_team_keeps_everything_beside_the_cascade_and_at_the_shipped_shape() {
        let cascade = SigF4Options {
            workers: 4,
            parallel_cascade: true,
            ..SigF4Options::default()
        };
        TEST_SHAPE.with(|s| s.set(Some(EVERY_ROUND)));
        let pieces = every_family::<Mersenne31>(&cascade);
        assert_eq!(pieces > 0, !cfg!(feature = "research-sigf4-split"));
        TEST_SHAPE.with(|s| s.set(None));
        let shipped_shape = SigF4Options {
            workers: 8,
            ..SigF4Options::default()
        };
        every_family::<Mersenne31>(&shipped_shape);
        team_agrees(&katsura::<8, Mersenne31>(), &shipped_shape);
    }

    /// #1652: sixteen workers on pieces of a few dozen terms, twelve runs over, give the serial
    /// stage's basis and counters every time: the stage under contention.
    #[test]
    fn test_sixteen_workers_on_tiny_pieces_keep_everything() {
        TEST_SHAPE.with(|s| {
            s.set(Some(Shape {
                min_terms: 0,
                split: 2,
                cap: 48,
            }))
        });
        let options = SigF4Options {
            workers: 16,
            ..SigF4Options::default()
        };
        for run in 0..12 {
            let pieces = if run % 2 == 0 {
                team_agrees(&katsura::<7, Mersenne31>(), &options)
            } else {
                team_agrees(&eco::<8, KoalaBear>(), &options)
            };
            if cfg!(feature = "research-sigf4-split") {
                assert_eq!(pieces, 0, "split timings use serial symbolic lookups");
            } else {
                assert!(pieces > 10, "run {run} read {pieces} pieces");
            }
        }
        TEST_SHAPE.with(|s| s.set(None));
    }

    /// #1652: adopted, the switch is on by default here and in the dispatcher's recommended
    /// options, and off in the baseline.
    #[test]
    fn test_the_team_is_on_by_default() {
        assert!(SigF4Options::default().parallel_symbolic);
        let f4 = crate::grobner::F4Options::default();
        assert!(f4.signature.parallel_symbolic);
        let baseline = crate::grobner::F4Options::baseline();
        assert!(!baseline.signature.parallel_symbolic);
    }
}
