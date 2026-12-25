//! #2280's instrument: counts what a live band sweep does, saves sampled sweeps to a file, and
//! replays a saved file on any number of threads (`docs/research/m45-k-band-kernel.md`).
//!
//! A sweep is determined by its rows and by what its two callbacks answer, so a saved sweep is
//! those answers in call order plus every pivot row an answer named. Nothing is written unless
//! `ZEEBRA_BAND_TRACE_DIR` names a directory.

use super::{
    apply_band, flat, sparse_window, BandLead, BandRow, Kernel, LaneBand, Line, MAX_BAND_ROWS,
};
use crate::{
    linalg::{
        dispatch::LaneOptions,
        lane::{Body, Lane, LaneRow, Pivot, Wide, Word},
    },
    FiniteField,
};
use std::{
    cell::{Cell, RefCell},
    collections::HashMap,
    fs::{File, OpenOptions},
    io::{BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicU64, Ordering::Relaxed},
        Barrier, Mutex, OnceLock,
    },
    time::Instant,
};

const MAGIC: &[u8; 8] = b"ZBBT0001";

/// Added to a block size: defer dense pivots only.
pub const DENSE_ONLY: usize = super::DENSE_ONLY;
const NONE: u32 = u32::MAX;

struct Config {
    dir: PathBuf,
    min_columns: usize,
    sweeps: usize,
    pivot_bytes: u64,
    first: u64,
}

fn config() -> Option<&'static Config> {
    static CONFIG: OnceLock<Option<Config>> = OnceLock::new();
    CONFIG
        .get_or_init(|| {
            let dir = PathBuf::from(std::env::var_os("ZEEBRA_BAND_TRACE_DIR")?);
            let number = |name: &str, default: u64| {
                std::env::var(name)
                    .ok()
                    .and_then(|v| v.parse().ok())
                    .unwrap_or(default)
            };
            Some(Config {
                dir,
                min_columns: number("ZEEBRA_BAND_TRACE_MIN_COLUMNS", 100_000) as usize,
                sweeps: number("ZEEBRA_BAND_TRACE_SWEEPS", 12) as usize,
                pivot_bytes: number("ZEEBRA_BAND_TRACE_PIVOT_BYTES", 8 << 30),
                first: number("ZEEBRA_BAND_TRACE_FIRST", 32),
            })
        })
        .as_ref()
}

/// What one thread's sweeps of one shape and phase have done so far.
#[derive(Clone, Copy, Default)]
struct Counts {
    sweeps: u64,
    rows: u64,
    calls: u64,
    applications: u64,
    entries: u64,
    products: u64,
    sweep_ns: u64,
    frozen: u64,
}

struct Tap {
    id: u64,
    counts: HashMap<(usize, usize, u8), Counts>,
    cascade: HashMap<(usize, usize), bool>,
    flushed: Instant,
}

impl Tap {
    fn flush(&mut self) {
        let Some(config) = config() else { return };
        let mut text = String::new();
        for ((columns, width, phase), c) in &self.counts {
            text.push_str(&format!(
                "{{\"unix_ms\":{},\"thread\":{},\"columns\":{columns},\"width\":{width},\"phase\":\"{}\",\
                 \"sweeps\":{},\"rows\":{},\"calls\":{},\"applications\":{},\"entries\":{},\
                 \"products\":{},\"sweep_ns\":{},\"frozen\":{}}}\n",
                std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map_or(0, |d| d.as_millis()),
                self.id,
                *phase as char,
                c.sweeps,
                c.rows,
                c.calls,
                c.applications,
                c.entries,
                c.products,
                c.sweep_ns,
                c.frozen
            ));
        }
        let _guard = FILES.lock().expect("never poisoned");
        if let Ok(mut file) = OpenOptions::new()
            .create(true)
            .append(true)
            .open(config.dir.join("counts.jsonl"))
        {
            let _ = file.write_all(text.as_bytes());
        }
        self.flushed = Instant::now();
    }
}

impl Drop for Tap {
    fn drop(&mut self) {
        self.flush();
    }
}

thread_local! {
    static TAP: RefCell<Tap> = RefCell::new(Tap {
        id: NEXT_TAP.fetch_add(1, Relaxed),
        counts: HashMap::new(),
        cascade: HashMap::new(),
        flushed: Instant::now(),
    });
    /// Set by the replay: every application of the next sweeps, as the pivot row's address and
    /// its multipliers.
    static COLLECT: Cell<bool> = const { Cell::new(false) };
    static APPLIED: RefCell<Vec<(usize, [u32; MAX_BAND_ROWS])>> = const { RefCell::new(Vec::new()) };
}

static NEXT_TAP: AtomicU64 = AtomicU64::new(0);

/// One shape and phase's saved sweeps.
struct Class {
    seen: u64,
    next: u64,
    saved: usize,
    pivot_bytes: u64,
    file: BufWriter<File>,
    ids: HashMap<usize, u32>,
}

static FILES: Mutex<Option<HashMap<(usize, usize, u8), Class>>> = Mutex::new(None);

fn bytes_of(words: &[u32]) -> &[u8] {
    // SAFETY: a `u32` slice is `4 * len` initialized bytes.
    unsafe { std::slice::from_raw_parts(words.as_ptr().cast::<u8>(), words.len() * 4) }
}

#[derive(Clone, Copy)]
enum Event {
    /// `pivot(k, c)` and the pivot it offered, if any.
    Pivot(u8, u32, bool),
    /// `lead(k, c)` and its answer.
    Lead(u8, u32, bool, u8),
}

/// The live sweep's observer.
pub(super) struct Probe<'p, F> {
    on: bool,
    start: Instant,
    events: Vec<Event>,
    offered: Vec<&'p LaneRow<F>>,
    applications: u64,
    entries: u64,
    led: bool,
}

impl<'p, F: FiniteField> Probe<'p, F> {
    #[inline]
    pub(super) fn begin(columns: usize) -> Self {
        let on = config().is_some_and(|c| columns >= c.min_columns);
        Self {
            on,
            start: Instant::now(),
            events: Vec::new(),
            offered: Vec::new(),
            applications: 0,
            entries: 0,
            led: false,
        }
    }

    #[inline]
    pub(super) fn pivot(&mut self, k: usize, c: usize, offered: Option<&'p LaneRow<F>>) {
        if self.on {
            self.events
                .push(Event::Pivot(k as u8, c as u32, offered.is_some()));
            if let Some(row) = offered {
                self.offered.push(row);
            }
        }
    }

    #[inline]
    pub(super) fn lead(&mut self, k: usize, c: usize, found: &BandLead) {
        if self.on {
            self.led |= found.pivot;
            self.events.push(Event::Lead(
                k as u8,
                c as u32,
                found.pivot,
                found.keep as u8,
            ));
        }
    }

    #[inline]
    pub(super) fn apply(&mut self, row: &'p LaneRow<F>, negated: &[u32; MAX_BAND_ROWS]) {
        if self.on {
            self.applications += 1;
            self.entries += row.nonzeros;
        }
        if COLLECT.get() {
            APPLIED.with(|a| {
                a.borrow_mut()
                    .push((std::ptr::from_ref(row) as usize, *negated));
            });
        }
    }

    #[inline]
    pub(super) fn finish(
        self,
        lane: &Lane<F>,
        width: usize,
        columns: usize,
        rows: &[&[(u32, F)]],
        done: &[BandRow<F>],
    ) {
        if self.on {
            self.record(lane, width, columns, rows, done);
        }
    }

    #[inline(never)]
    fn record(
        self,
        lane: &Lane<F>,
        width: usize,
        columns: usize,
        rows: &[&[(u32, F)]],
        done: &[BandRow<F>],
    ) {
        let sweep_ns = self.start.elapsed().as_nanos() as u64;
        let config = config().expect("an armed probe has a configuration");
        let products: u64 = done.iter().map(|row| row.products).sum();
        let phase = TAP.with(|tap| {
            let mut tap = tap.borrow_mut();
            let cascade = tap.cascade.entry((columns, width)).or_insert(false);
            *cascade |= self.led;
            let phase = if *cascade { b'C' } else { b'A' };
            let c = tap.counts.entry((columns, width, phase)).or_default();
            c.sweeps += 1;
            c.rows += rows.len() as u64;
            c.calls += self.events.len() as u64;
            c.applications += self.applications;
            c.entries += self.entries;
            c.products += products;
            c.sweep_ns += sweep_ns;
            c.frozen += done.iter().filter(|row| row.frozen.is_some()).count() as u64;
            if tap.flushed.elapsed().as_secs() >= 5 {
                tap.flush();
            }
            phase
        });
        let mut files = FILES.lock().expect("never poisoned");
        let classes = files.get_or_insert_with(HashMap::new);
        let class = match classes.entry((columns, width, phase)) {
            std::collections::hash_map::Entry::Occupied(e) => e.into_mut(),
            std::collections::hash_map::Entry::Vacant(e) => {
                let name = format!("band-{columns}-w{width}-{}.zbbt", phase as char);
                let Ok(file) = File::create(config.dir.join(name)) else {
                    return;
                };
                let mut file = BufWriter::with_capacity(1 << 20, file);
                let _ = file.write_all(MAGIC);
                let _ = file.write_all(&lane.modulus.to_le_bytes());
                e.insert(Class {
                    seen: 0,
                    next: config.first,
                    saved: 0,
                    pivot_bytes: 0,
                    file,
                    ids: HashMap::new(),
                })
            }
        };
        class.seen += 1;
        if class.seen < class.next
            || class.saved >= config.sweeps
            || class.pivot_bytes >= config.pivot_bytes
        {
            return;
        }
        if self
            .offered
            .iter()
            .any(|row| !matches!(row.body, Body::ThirtyOne(_)))
        {
            return;
        }
        class.next = (class.seen + 1).max(class.seen * 8 / 5);
        class.saved += 1;
        let out = &mut class.file;
        let mut named = Vec::with_capacity(self.offered.len());
        for row in &self.offered {
            let key = std::ptr::from_ref::<LaneRow<F>>(row) as usize;
            let next = class.ids.len() as u32;
            let id = *class.ids.entry(key).or_insert(next);
            named.push(id);
            if id != next {
                continue;
            }
            let pivot = Wide::unwrap(&row.body);
            class.pivot_bytes += pivot.bytes() as u64;
            let _ = out.write_all(&[1]);
            let _ = out.write_all(&id.to_le_bytes());
            let _ = out.write_all(&row.lead.to_le_bytes());
            let _ = out.write_all(&row.nonzeros.to_le_bytes());
            match pivot {
                Pivot::Sparse { columns, values } => {
                    let _ = out.write_all(&[0]);
                    let _ = out.write_all(&0u32.to_le_bytes());
                    let _ = out.write_all(&(values.len() as u64).to_le_bytes());
                    let _ = out.write_all(bytes_of(columns));
                    let _ = out.write_all(bytes_of(values));
                }
                Pivot::Dense { start, values } => {
                    let _ = out.write_all(&[1]);
                    let _ = out.write_all(&start.to_le_bytes());
                    let _ = out.write_all(&(values.len() as u64).to_le_bytes());
                    let _ = out.write_all(bytes_of(values));
                }
            }
        }
        let _ = out.write_all(&[2, width as u8, phase, rows.len() as u8]);
        for word in [columns as u64, sweep_ns, products, class.seen] {
            let _ = out.write_all(&word.to_le_bytes());
        }
        for row in rows {
            let columns: Vec<u32> = row.iter().map(|(c, _)| *c).collect();
            let raws: Vec<u32> = row.iter().map(|(_, v)| Wide::raw(lane, v)).collect();
            let _ = out.write_all(&(row.len() as u64).to_le_bytes());
            let _ = out.write_all(bytes_of(&columns));
            let _ = out.write_all(bytes_of(&raws));
        }
        let _ = out.write_all(&(self.events.len() as u64).to_le_bytes());
        let mut named = named.into_iter();
        for event in &self.events {
            let (kind, k, c, payload) = match *event {
                Event::Pivot(k, c, true) => (0u8, k, c, named.next().expect("one id an offer")),
                Event::Pivot(k, c, false) => (0, k, c, NONE),
                Event::Lead(k, c, pivot, keep) => {
                    (1, k, c, u32::from(pivot) | u32::from(keep) << 1)
                }
            };
            let _ = out.write_all(&[kind, k]);
            let _ = out.write_all(&c.to_le_bytes());
            let _ = out.write_all(&payload.to_le_bytes());
        }
        let _ = out.flush();
    }
}

/// A saved pivot row.
struct SavedPivot {
    lead: u32,
    nonzeros: u64,
    pivot: Pivot<u32>,
}

/// A saved sweep.
struct SavedSweep {
    width: usize,
    columns: usize,
    live_ns: u64,
    products: u64,
    index: u64,
    rows: Vec<(Vec<u32>, Vec<u32>)>,
    events: Vec<(u8, u8, u32, u32)>,
}

/// A file of saved sweeps.
pub struct Trace {
    modulus: u64,
    pivots: Vec<SavedPivot>,
    sweeps: Vec<SavedSweep>,
}

fn word32(input: &mut impl Read) -> std::io::Result<u32> {
    let mut b = [0u8; 4];
    input.read_exact(&mut b)?;
    Ok(u32::from_le_bytes(b))
}

fn word64(input: &mut impl Read) -> std::io::Result<u64> {
    let mut b = [0u8; 8];
    input.read_exact(&mut b)?;
    Ok(u64::from_le_bytes(b))
}

fn words(input: &mut impl Read, len: usize) -> std::io::Result<Vec<u32>> {
    let mut out = vec![0u32; len];
    // SAFETY: the vector is `4 * len` writable bytes, and every bit pattern is a `u32`.
    let raw = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), len * 4) };
    input.read_exact(raw)?;
    Ok(out)
}

impl Trace {
    /// Reads a file a traced run wrote, keeping at most `limit` sweeps.
    pub fn load(path: &Path, limit: usize) -> std::io::Result<Self> {
        let mut input = BufReader::with_capacity(1 << 20, File::open(path)?);
        let mut magic = [0u8; 8];
        input.read_exact(&mut magic)?;
        if &magic != MAGIC {
            return Err(std::io::Error::other("not a band trace"));
        }
        let modulus = word64(&mut input)?;
        let (mut pivots, mut sweeps) = (Vec::new(), Vec::new());
        loop {
            let mut tag = [0u8; 1];
            if input.read_exact(&mut tag).is_err() || sweeps.len() == limit {
                break;
            }
            if tag[0] == 1 {
                let id = word32(&mut input)? as usize;
                let lead = word32(&mut input)?;
                let nonzeros = word64(&mut input)?;
                let mut kind = [0u8; 1];
                input.read_exact(&mut kind)?;
                let start = word32(&mut input)?;
                let len = word64(&mut input)? as usize;
                let pivot = if kind[0] == 0 {
                    let columns = words(&mut input, len)?;
                    Pivot::Sparse {
                        columns,
                        values: words(&mut input, len)?,
                    }
                } else {
                    Pivot::Dense {
                        start,
                        values: words(&mut input, len)?,
                    }
                };
                assert_eq!(id, pivots.len(), "pivots are numbered in file order");
                pivots.push(SavedPivot {
                    lead,
                    nonzeros,
                    pivot,
                });
            } else {
                let mut head = [0u8; 3];
                input.read_exact(&mut head)?;
                let columns = word64(&mut input)? as usize;
                let live_ns = word64(&mut input)?;
                let products = word64(&mut input)?;
                let index = word64(&mut input)?;
                let mut rows = Vec::new();
                for _ in 0..head[2] {
                    let len = word64(&mut input)? as usize;
                    let columns = words(&mut input, len)?;
                    rows.push((columns, words(&mut input, len)?));
                }
                let count = word64(&mut input)? as usize;
                let mut events = Vec::with_capacity(count);
                for _ in 0..count {
                    let mut kk = [0u8; 2];
                    input.read_exact(&mut kk)?;
                    events.push((kk[0], kk[1], word32(&mut input)?, word32(&mut input)?));
                }
                sweeps.push(SavedSweep {
                    width: head[0] as usize,
                    columns,
                    live_ns,
                    products,
                    index,
                    rows,
                    events,
                });
            }
        }
        Ok(Self {
            modulus,
            pivots,
            sweeps,
        })
    }

    /// The field's modulus.
    pub fn modulus(&self) -> u64 {
        self.modulus
    }

    /// One line per saved sweep and one for the file: what a pass addresses.
    pub fn census(&self) -> String {
        let mut text = String::new();
        let mut total = [0u64; 8];
        let pivot_bytes: usize = self.pivots.iter().map(|p| p.pivot.bytes()).sum();
        for (i, sweep) in self.sweeps.iter().enumerate() {
            let w = sweep.width;
            let mut seen = vec![false; self.pivots.len()];
            let (mut offers, mut distinct, mut steps, mut lines, mut dense) =
                (0u64, 0u64, 0u64, 0u64, 0u64);
            let mut span = 0u64;
            for &(kind, _, _, payload) in &sweep.events {
                if kind != 0 || payload == NONE {
                    continue;
                }
                offers += 1;
                if std::mem::replace(&mut seen[payload as usize], true) {
                    continue;
                }
                distinct += 1;
                match &self.pivots[payload as usize].pivot {
                    Pivot::Sparse { columns, .. } => {
                        steps += columns.len() as u64;
                        let mut last = usize::MAX;
                        for &c in columns {
                            let line = c as usize * w / MAX_BAND_ROWS;
                            lines += u64::from(line != last);
                            last = line;
                        }
                        if let (Some(a), Some(b)) = (columns.first(), columns.last()) {
                            span += u64::from(b - a + 1);
                        }
                    }
                    Pivot::Dense { values, .. } => {
                        dense += 1;
                        steps += values.len() as u64;
                        lines += (values.len() * w).div_ceil(MAX_BAND_ROWS) as u64;
                        span += values.len() as u64;
                    }
                }
            }
            let entries: usize = sweep.rows.iter().map(|r| r.0.len()).sum();
            text.push_str(&format!(
                "sweep={i} index={} width={w} columns={} rows={} row_entries={entries} offers={offers} \
                 pivots={distinct} dense_pivots={dense} steps={steps} lines={lines} span={span} \
                 products={} live_ns={}\n",
                sweep.index,
                sweep.columns,
                sweep.rows.len(),
                sweep.products,
                sweep.live_ns
            ));
            for (t, x) in total.iter_mut().zip([
                offers,
                distinct,
                steps,
                lines,
                span,
                sweep.products,
                sweep.live_ns,
                dense,
            ]) {
                *t += x;
            }
        }
        text.push_str(&format!(
            "file sweeps={} file_pivots={} pivot_bytes={pivot_bytes} offers={} pivots={} steps={} \
             lines={} span={} products={} live_ns={} dense_pivots={}\n",
            self.sweeps.len(),
            self.pivots.len(),
            total[0],
            total[1],
            total[2],
            total[3],
            total[4],
            total[5],
            total[6],
            total[7]
        ));
        text
    }

    /// The trace over `F`, whose modulus must be the file's.
    pub fn prepare<F: FiniteField>(self) -> Prepared<F> {
        let lane = LaneOptions::PRIME31
            .select::<F>()
            .expect("a band trace is of a 31-bit lane");
        assert_eq!(
            lane.modulus, self.modulus,
            "the trace is over another field"
        );
        let pivots = self
            .pivots
            .into_iter()
            .map(|p| LaneRow {
                lead: p.lead,
                nonzeros: p.nonzeros,
                body: Body::ThirtyOne(p.pivot),
            })
            .collect();
        let sweeps = self
            .sweeps
            .into_iter()
            .map(|s| ReadySweep {
                width: s.width,
                columns: s.columns,
                live_ns: s.live_ns,
                products: s.products,
                rows: s
                    .rows
                    .into_iter()
                    .map(|(columns, raws)| {
                        columns
                            .into_iter()
                            .zip(raws)
                            .map(|(c, raw)| (c, Wide::element(&lane, raw)))
                            .collect()
                    })
                    .collect(),
                events: s.events,
            })
            .collect();
        Prepared {
            lane,
            pivots,
            sweeps,
            steps: OnceLock::new(),
        }
    }
}

struct ReadySweep<F> {
    width: usize,
    columns: usize,
    live_ns: u64,
    products: u64,
    rows: Vec<Vec<(u32, F)>>,
    events: Vec<(u8, u8, u32, u32)>,
}

/// A trace ready to replay.
pub struct Prepared<F> {
    lane: Lane<F>,
    pivots: Vec<LaneRow<F>>,
    sweeps: Vec<ReadySweep<F>>,
    /// Pivot entries each sweep applies.
    steps: OnceLock<Vec<u64>>,
}

/// One timed pass of every thread over every saved sweep.
#[derive(Clone, Debug)]
pub struct Pass {
    /// From the common start to the last thread's end.
    pub wall_ns: u64,
    /// The threads' own clocks, summed.
    pub thread_ns: u64,
    /// Products the sweeps counted, all threads.
    pub products: u64,
    /// Pivot entries applied, all threads: one step of a whole cell each.
    pub steps: u64,
    /// A hash of every row every thread's sweeps returned, the same on every thread.
    pub digest: u64,
}

/// Which accumulator a control addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Control {
    /// The band itself: the shipped scatter over the recorded applications, outside the sweep.
    Scatter,
    /// Cells folded into a window of this many columns; the pivots are read as recorded.
    Folded(usize),
    /// Cells folded and one short pivot read over and over: arithmetic alone.
    Resident(usize),
}

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(29)
}

impl<F: FiniteField + Send + Sync> Prepared<F> {
    /// Saved sweeps.
    pub fn sweeps(&self) -> usize {
        self.sweeps.len()
    }

    /// The live clock and product count of the saved sweeps, summed.
    pub fn live(&self) -> (u64, u64) {
        self.sweeps
            .iter()
            .fold((0, 0), |(ns, p), s| (ns + s.live_ns, p + s.products))
    }

    fn band(&self, block: usize) -> LaneBand<F> {
        let first = &self.sweeps[0];
        let mut band = LaneBand::with_rows(self.lane, first.columns, first.width)
            .expect("the trace's lane bands");
        band.block = block;
        band
    }

    /// Sweeps `sweep` on `band` from its saved answers and returns its rows.
    fn sweep_one(&self, band: &mut LaneBand<F>, sweep: &ReadySweep<F>) -> Vec<BandRow<F>> {
        let rows: Vec<&[(u32, F)]> = sweep.rows.iter().map(Vec::as_slice).collect();
        let at = Cell::new(0usize);
        let next = |kind: u8, k: usize, c: usize| {
            let (found, row, column, payload) = sweep.events[at.get()];
            at.set(at.get() + 1);
            assert!(
                found == kind && row as usize == k && column as usize == c,
                "the sweep left its saved course at call {}",
                at.get() - 1
            );
            payload
        };
        let done = band.sweep(
            &rows,
            |k, c| {
                let id = next(0, k, c);
                (id != NONE).then(|| &self.pivots[id as usize])
            },
            |k, c| {
                let answer = next(1, k, c);
                BandLead {
                    pivot: answer & 1 == 1,
                    keep: (answer >> 1) as usize,
                }
            },
        );
        assert_eq!(
            at.get(),
            sweep.events.len(),
            "the sweep stopped short of its saved course"
        );
        for (k, row) in done.iter().enumerate() {
            if let Some(from) = row.frozen {
                let _ = band.resume(k, from, 0, |_| unreachable!("no relation is applied"));
            }
        }
        done
    }

    /// `passes` timed passes of `threads` threads, each sweeping every saved sweep `rounds`
    /// times from its own offset. `block` is the band's column block,
    /// zero for the shipped sweep.
    pub fn replay(&self, threads: usize, rounds: usize, passes: usize, block: usize) -> Vec<Pass> {
        let n = self.sweeps.len();
        let per_sweep = self.steps.get_or_init(|| {
            self.applications()
                .iter()
                .map(|list| {
                    list.iter()
                        .map(|(id, _)| Wide::unwrap(&self.pivots[*id].body).len() as u64)
                        .sum()
                })
                .collect()
        });
        (0..passes)
            .map(|_| {
                let barrier = Barrier::new(threads);
                let start = OnceLock::new();
                let per: Vec<(u64, u64, u64, u64, Instant)> = std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..threads)
                        .map(|t| {
                            let (barrier, start) = (&barrier, &start);
                            scope.spawn(move || {
                                let mut band = self.band(block);
                                let mut digests = vec![0u64; n];
                                let (mut products, mut steps) = (0u64, 0u64);
                                let per_sweep = per_sweep;
                                barrier.wait();
                                let begun = *start.get_or_init(Instant::now);
                                for i in 0..n * rounds {
                                    let s = (t + i) % n;
                                    let done = self.sweep_one(&mut band, &self.sweeps[s]);
                                    let mut h = 0u64;
                                    for row in &done {
                                        products += row.products;
                                        h = mix(h, row.frozen.map_or(u64::MAX, u64::from));
                                        for (c, v) in &row.out {
                                            h = mix(h, u64::from(*c));
                                            h = mix(h, u64::from(Wide::raw(&self.lane, v)));
                                        }
                                    }
                                    digests[s] = h;
                                }
                                let ns = begun.elapsed().as_nanos() as u64;
                                steps += per_sweep.iter().sum::<u64>() * rounds as u64;
                                let digest = digests.iter().fold(0, |h, &d| mix(h, d));
                                (ns, products, steps, digest, Instant::now())
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .map(|h| h.join().expect("a replay thread"))
                        .collect()
                });
                let begun = *start.get().expect("the threads started");
                assert!(
                    per.iter().all(|p| p.3 == per[0].3),
                    "threads disagree on a sweep's rows"
                );
                Pass {
                    wall_ns: per
                        .iter()
                        .map(|p| (p.4 - begun).as_nanos() as u64)
                        .max()
                        .unwrap_or(0),
                    thread_ns: per.iter().map(|p| p.0).sum(),
                    products: per.iter().map(|p| p.1).sum(),
                    steps: per.iter().map(|p| p.2).sum(),
                    digest: per[0].3,
                }
            })
            .collect()
    }

    /// Every application the shipped sweep makes on each saved sweep, in order: the pivot and
    /// its multipliers.
    fn applications(&self) -> Vec<Vec<(usize, [u32; MAX_BAND_ROWS])>> {
        let mut band = self.band(0);
        let base = self.pivots.as_ptr() as usize;
        self.sweeps
            .iter()
            .map(|sweep| {
                COLLECT.set(true);
                APPLIED.with(|a| a.borrow_mut().clear());
                let _ = self.sweep_one(&mut band, sweep);
                COLLECT.set(false);
                APPLIED.with(|a| {
                    a.borrow_mut()
                        .drain(..)
                        .map(|(address, negated)| {
                            ((address - base) / size_of::<LaneRow<F>>(), negated)
                        })
                        .collect()
                })
            })
            .collect()
    }

    /// `passes` timed passes of `threads` threads over the recorded applications alone.
    /// The cells hold nothing meaningful; the step is branch-free, so its
    /// cost does not depend on them. `Pass::products` is zero and `Pass::steps` counts entries.
    pub fn control(
        &self,
        threads: usize,
        rounds: usize,
        passes: usize,
        control: Control,
    ) -> Vec<Pass> {
        let list: Vec<_> = self.applications().into_iter().flatten().collect();
        let first = &self.sweeps[0];
        let (width, bound) = (first.width, self.lane.bound);
        let n = list.len();
        (0..passes)
            .map(|_| {
                let barrier = Barrier::new(threads);
                let start = OnceLock::new();
                let per: Vec<(u64, u64, Instant)> = std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..threads)
                        .map(|t| {
                            let (barrier, start, list) = (&barrier, &start, &list);
                            scope.spawn(move || {
                                let kernel = Kernel::detect();
                                let columns = match control {
                                    Control::Scatter => first.columns,
                                    Control::Folded(window) | Control::Resident(window) => window,
                                };
                                let mut lines = vec![
                                    Line::default();
                                    (columns * width).div_ceil(MAX_BAND_ROWS)
                                ];
                                let cells = flat(&mut lines);
                                let mut steps = 0u64;
                                barrier.wait();
                                let begun = *start.get_or_init(Instant::now);
                                for i in 0..n * rounds {
                                    let (id, negated) = list[(t * n / threads + i) % n];
                                    let pivot = Wide::unwrap(&self.pivots[id].body);
                                    steps += match control {
                                        Control::Scatter => {
                                            apply_band(kernel, width, cells, pivot, negated, bound);
                                            match pivot {
                                                Pivot::Sparse { values, .. }
                                                | Pivot::Dense { values, .. } => {
                                                    values.len() as u64
                                                }
                                            }
                                        }
                                        Control::Folded(window) => sparse_window(
                                            kernel,
                                            width,
                                            cells,
                                            pivot,
                                            negated,
                                            bound,
                                            window,
                                            usize::MAX,
                                        ),
                                        Control::Resident(window) => sparse_window(
                                            kernel, width, cells, pivot, negated, bound, window,
                                            window,
                                        ),
                                    };
                                }
                                (begun.elapsed().as_nanos() as u64, steps, Instant::now())
                            })
                        })
                        .collect();
                    handles
                        .into_iter()
                        .map(|h| h.join().expect("a control thread"))
                        .collect()
                });
                let begun = *start.get().expect("the threads started");
                Pass {
                    wall_ns: per
                        .iter()
                        .map(|p| (p.2 - begun).as_nanos() as u64)
                        .max()
                        .unwrap_or(0),
                    thread_ns: per.iter().map(|p| p.0).sum(),
                    products: 0,
                    steps: per.iter().map(|p| p.1).sum(),
                    digest: 0,
                }
            })
            .collect()
    }
}
