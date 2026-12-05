//! #1653: the run-wide monomial table's lookup stream, as a file.
//!
//! A trace is what the table was asked, in order, and nothing of the engine that asked: the
//! batches begun, each row of products as the table ids of the row's source and its multiplier,
//! and the columns searched for a reducer. `table_rounds` replays it. With
//! `research-table-trace` the table records its own stream ([`record`], or
//! `ZEEBRA_TABLE_TRACE=FILE` for a binary that is not changed to call it).
//!
//! The table sees lookups and not rows, so a row is a run of products by one multiplier. A
//! reducer row always follows its column's search and is exact. Two adjacent target rows with one
//! multiplier are one row here.

use crate::Monomial;

const MAGIC: &[u8; 8] = b"ZB1653T1";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Event {
    /// A batch begins. `foreign`: it took batch-local ids of bare table ids or interned outside a
    /// batch-local lookup, so it is not the default symbolic stage's (the final interreduction,
    /// the row-reuse buffer).
    Begin { foreign: bool },
    /// One monomial found or inserted, with no batch-local id taken.
    Find { at: u32 },
    /// A column, by run-wide id, was searched for a reducer.
    Search { id: u32 },
    /// A row: each id of source `source` times the monomial at `mult`.
    Times { source: u32, mult: u32 },
    /// A row of `len` monomials from `at`, interned as they are.
    Monos { at: u32, len: u32 },
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TableTrace {
    pub(super) variables: usize,
    /// Distinct id lists: a basis element's terms, or its terms after the lead.
    pub(super) sources: Vec<Vec<u32>>,
    /// Monomials, `variables` exponents each; the events index it by monomial.
    pub(super) exponents: Vec<u16>,
    pub(super) events: Vec<Event>,
}

impl TableTrace {
    pub fn variables(&self) -> usize {
        self.variables
    }

    pub(super) fn monomial<const N: usize>(&self, at: u32) -> Monomial<N> {
        let from = at as usize * N;
        let mut exponents = [0u32; N];
        for (e, &x) in exponents.iter_mut().zip(&self.exponents[from..from + N]) {
            *e = u32::from(x);
        }
        Monomial::new(&exponents)
    }

    pub(super) fn push<const N: usize>(&mut self, m: &Monomial<N>) -> u32 {
        let at = (self.exponents.len() / N.max(1)) as u32;
        self.exponents.extend(
            m.exponents
                .iter()
                .map(|&e| u16::try_from(e).expect("a traced exponent fits sixteen bits")),
        );
        at
    }

    /// Little-endian:
    ///
    /// ```text
    /// "ZB1653T1" variables:u32
    /// sources:u32   { n:u32  n x u32 id }
    /// monomials:u32 { variables x u16 exponent }
    /// events:u32    { 0 foreign:u8 | 1 at:u32 | 2 id:u32 | 3 source:u32 mult:u32 | 4 at:u32 len:u32 }
    /// ```
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        let word = |out: &mut Vec<u8>, x: u32| out.extend(x.to_le_bytes());
        word(&mut out, self.variables as u32);
        word(&mut out, self.sources.len() as u32);
        for source in &self.sources {
            word(&mut out, source.len() as u32);
            for &id in source {
                word(&mut out, id);
            }
        }
        word(
            &mut out,
            (self.exponents.len() / self.variables.max(1)) as u32,
        );
        for &e in &self.exponents {
            out.extend(e.to_le_bytes());
        }
        word(&mut out, self.events.len() as u32);
        for &event in &self.events {
            match event {
                Event::Begin { foreign } => out.extend([0, u8::from(foreign)]),
                Event::Find { at } => {
                    out.push(1);
                    word(&mut out, at);
                }
                Event::Search { id } => {
                    out.push(2);
                    word(&mut out, id);
                }
                Event::Times { source, mult } => {
                    out.push(3);
                    word(&mut out, source);
                    word(&mut out, mult);
                }
                Event::Monos { at, len } => {
                    out.push(4);
                    word(&mut out, at);
                    word(&mut out, len);
                }
            }
        }
        out
    }

    /// The trace [`Self::to_bytes`] wrote. Every index an event holds into the sources and the
    /// monomials is checked here; table ids are checked when the trace is planned.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut bytes = Bytes(
            bytes
                .strip_prefix(MAGIC)
                .ok_or("not a ZB1653T1 table trace")?,
        );
        let variables = bytes.word()? as usize;
        if variables == 0 {
            return Err("a trace of no variables".into());
        }
        let mut sources = Vec::new();
        for _ in 0..bytes.word()? {
            let n = bytes.word()?;
            sources.push(
                (0..n)
                    .map(|_| bytes.word())
                    .collect::<Result<Vec<u32>, _>>()?,
            );
        }
        let monomials = bytes.word()? as usize;
        let exponents = bytes
            .take(monomials.saturating_mul(variables).saturating_mul(2))?
            .as_chunks::<2>()
            .0
            .iter()
            .map(|e| u16::from_le_bytes(*e))
            .collect();
        let within = |at: u32, len: u32| at as usize + len as usize <= monomials;
        let mut events = Vec::new();
        for _ in 0..bytes.word()? {
            let event = match bytes.take(1)?[0] {
                0 => Event::Begin {
                    foreign: bytes.take(1)?[0] != 0,
                },
                1 => Event::Find { at: bytes.word()? },
                2 => Event::Search { id: bytes.word()? },
                3 => Event::Times {
                    source: bytes.word()?,
                    mult: bytes.word()?,
                },
                4 => Event::Monos {
                    at: bytes.word()?,
                    len: bytes.word()?,
                },
                other => return Err(format!("event tag {other}")),
            };
            let sound = match event {
                Event::Begin { .. } | Event::Search { .. } => true,
                Event::Find { at } => within(at, 1),
                Event::Times { source, mult } => {
                    (source as usize) < sources.len() && within(mult, 1)
                }
                Event::Monos { at, len } => within(at, len),
            };
            if !sound {
                return Err(format!("{event:?} points outside the trace"));
            }
            events.push(event);
        }
        if !bytes.0.is_empty() {
            return Err("bytes after the trace's last event".into());
        }
        Ok(Self {
            variables,
            sources,
            exponents,
            events,
        })
    }
}

struct Bytes<'a>(&'a [u8]);

impl<'a> Bytes<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if self.0.len() < n {
            return Err("the trace is cut short".into());
        }
        let (head, tail) = self.0.split_at(n);
        self.0 = tail;
        Ok(head)
    }

    fn word(&mut self) -> Result<u32, String> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
}

#[cfg(feature = "research-table-trace")]
pub use recorder::record;
#[cfg(feature = "research-table-trace")]
pub(super) use recorder::Recorder;

#[cfg(feature = "research-table-trace")]
mod recorder {
    use std::{
        cell::{Cell, RefCell},
        collections::HashMap,
        path::PathBuf,
        sync::{
            atomic::{AtomicUsize, Ordering::Relaxed},
            Mutex,
        },
    };

    use super::{Event, TableTrace};
    use crate::Monomial;

    /// The most monomials one `Monos` row holds: the table cannot see where such a row ends.
    const MONOS_AT_MOST: u32 = 1 << 12;

    thread_local! {
        static ARMED: Cell<bool> = const { Cell::new(false) };
        static TAKEN: RefCell<Vec<TableTrace>> = const { RefCell::new(Vec::new()) };
    }

    /// Tables this process has written to `ZEEBRA_TABLE_TRACE`.
    static FILES: AtomicUsize = AtomicUsize::new(0);

    /// Runs `f` with every hashed monomial table this thread makes recording, and returns their
    /// traces in the order the tables were dropped. A table still alive when `f` returns is not
    /// among them.
    pub fn record<R>(f: impl FnOnce() -> R) -> (R, Vec<TableTrace>) {
        ARMED.with(|a| a.set(true));
        let result = f();
        ARMED.with(|a| a.set(false));
        (result, TAKEN.with(|t| std::mem::take(&mut *t.borrow_mut())))
    }

    enum Sink {
        Thread,
        File(PathBuf),
    }

    pub(in super::super) struct Recorder<const N: usize> {
        trace: TableTrace,
        /// Sources by a hash of their ids.
        by_hash: HashMap<u64, Vec<u32>>,
        /// The open `Times` row's ids and multiplier.
        run: Vec<u32>,
        mult: Monomial<N>,
        /// The open `Monos` row.
        monos: Option<(u32, u32)>,
        /// The last monomial found, until the next call says whether its batch-local id is taken.
        found: Option<(Monomial<N>, u32)>,
        /// The open batch's `Begin`.
        batch: Option<usize>,
        /// `None` once discarded.
        sink: Option<Sink>,
    }

    impl<const N: usize> Recorder<N> {
        /// A recorder for a new table: this thread's inside [`record`], else one writing
        /// `ZEEBRA_TABLE_TRACE` (suffixed `.1`, `.2`, … after the process's first table).
        pub(in super::super) fn attach() -> Option<Mutex<Self>> {
            let sink = if ARMED.with(Cell::get) {
                Sink::Thread
            } else {
                let mut path = PathBuf::from(std::env::var_os("ZEEBRA_TABLE_TRACE")?);
                let nth = FILES.fetch_add(1, Relaxed);
                if nth > 0 {
                    path.as_mut_os_string().push(format!(".{nth}"));
                }
                Sink::File(path)
            };
            Some(Mutex::new(Self {
                trace: TableTrace {
                    variables: N,
                    ..TableTrace::default()
                },
                by_hash: HashMap::new(),
                run: Vec::new(),
                mult: Monomial::one(),
                monos: None,
                found: None,
                batch: None,
                sink: Some(sink),
            }))
        }

        /// Drops a recorder without delivering its trace.
        pub(in super::super) fn discard(recorder: Option<Mutex<Self>>) {
            if let Some(Ok(mut recorder)) = recorder.map(Mutex::into_inner) {
                recorder.sink = None;
            }
        }

        pub(in super::super) fn begin(&mut self) {
            self.flush();
            self.batch = Some(self.trace.events.len());
            self.trace.events.push(Event::Begin { foreign: false });
        }

        pub(in super::super) fn times(&mut self, id: u32, mult: &Monomial<N>) {
            self.flush_found();
            self.flush_monos();
            if !self.run.is_empty() && self.mult != *mult {
                self.flush_run();
            }
            self.mult = *mult;
            self.run.push(id);
        }

        /// `m` was found or inserted under run-wide id `id`.
        pub(in super::super) fn find(&mut self, m: &Monomial<N>, id: u32) {
            self.flush_found();
            self.found = Some((*m, id));
        }

        /// The batch-local id of run-wide id `id` was taken: with the find before it, one
        /// interned monomial; alone, a lookup that is not the default symbolic stage's.
        pub(in super::super) fn local(&mut self, id: u32) {
            match self.found.take() {
                Some((m, found)) if found == id => {
                    self.flush_run();
                    let at = self.trace.push(&m);
                    self.monos = match self.monos {
                        Some((from, len)) => Some((from, len + 1)),
                        None => Some((at, 1)),
                    };
                    if self.monos.is_some_and(|(_, len)| len == MONOS_AT_MOST) {
                        self.flush_monos();
                    }
                }
                other => {
                    self.found = other;
                    self.flush();
                    self.foreign();
                }
            }
        }

        pub(in super::super) fn search(&mut self, id: u32) {
            self.flush();
            self.trace.events.push(Event::Search { id });
        }

        fn foreign(&mut self) {
            if let Some(begin) = self.batch {
                self.trace.events[begin] = Event::Begin { foreign: true };
            }
        }

        fn flush(&mut self) {
            self.flush_found();
            self.flush_monos();
            self.flush_run();
        }

        fn flush_found(&mut self) {
            if let Some((m, _)) = self.found.take() {
                self.flush_monos();
                self.flush_run();
                let at = self.trace.push(&m);
                self.trace.events.push(Event::Find { at });
                self.foreign();
            }
        }

        fn flush_monos(&mut self) {
            if let Some((at, len)) = self.monos.take() {
                self.trace.events.push(Event::Monos { at, len });
            }
        }

        fn flush_run(&mut self) {
            if self.run.is_empty() {
                return;
            }
            let hash = self.run.iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &id| {
                (h ^ u64::from(id)).wrapping_mul(0x0000_0100_0000_01b3)
            });
            let sources = &mut self.trace.sources;
            let known = self.by_hash.entry(hash).or_default();
            let source = match known.iter().find(|&&s| sources[s as usize] == self.run) {
                Some(&source) => source,
                None => {
                    known.push(sources.len() as u32);
                    sources.push(self.run.clone());
                    sources.len() as u32 - 1
                }
            };
            self.run.clear();
            let mult = self.trace.push(&self.mult);
            self.trace.events.push(Event::Times { source, mult });
        }
    }

    impl<const N: usize> Drop for Recorder<N> {
        fn drop(&mut self) {
            self.flush();
            let trace = std::mem::take(&mut self.trace);
            match &self.sink {
                None => {}
                Some(Sink::Thread) => TAKEN.with(|t| t.borrow_mut().push(trace)),
                Some(Sink::File(path)) => {
                    if let Err(error) = std::fs::write(path, trace.to_bytes()) {
                        eprintln!("ZEEBRA_TABLE_TRACE: {}: {error}", path.display());
                    }
                }
            }
        }
    }
}
