//! Checkpoint and resume for the signature engine at batch boundaries (#1228).
//!
//! A checkpoint holds what the main loop carries from one selection round to the next: the signed
//! basis, the pending signatures in queue order, the syzygy store's signatures in insertion order,
//! the stop rules' state and the cumulative counters. The indexes over the basis (ratio ranks, the
//! rewriter buckets, the lead index) are rebuilt by enrolling the elements in order, which is how
//! they were built. The monomial table is not saved: it is rebuilt from the elements' terms, and its
//! cached reducer searches only save work, since a fresh search finds the same element. A resumed
//! run therefore takes the uninterrupted run's batches, row for row.
//!
//! A stop inside a round resumes from the state at its start. The basis only grows in a round and
//! the queue only loses that round's entries, so the session keeps that state as lengths, the
//! round's entries and the store's signatures, and builds the checkpoint only on a stop or a write.
//!
//! The file reuses the step checkpoints' header, checksum and atomic writer; see
//! `docs/research/f4-checkpoint-resume.md` §7.

use std::{fs, io, path::Path};

use super::{sorted_monic, Engine, LaneReuse, Pending, Source, Terms};
use crate::{
    grobner::{
        column_basis::Output,
        f4::{
            checkpoint::{
                malformed, put_str, put_u32, put_u64, write_bytes_atomic, CheckpointError,
                CheckpointSchedule, Reader,
            },
            F4Error,
        },
        sigf4::{
            signature::{mask, InsertWork, Signature, SyzygySource, SyzygyStore},
            table::hash,
            SigF4Error, SigF4Options, SigF4Statistics, SignatureBatchObserver,
        },
        step_checkpoint::{self, Pace, StepCheckpointIdentity, StepCheckpointSchedule},
    },
    poly::MonomialOrder,
    FiniteField, Monomial, MultivariatePolynomial,
};

use super::{coprime_stop::CoprimeStop, lead_ideal::LeadIdealStop};

const MAGIC: &[u8; 8] = b"ZBSGCKPT";

/// The layout of a signature checkpoint's body, after the shared header.
const BODY_VERSION: u32 = 1;

/// A counter carried across a resume, as a `u64` in the file.
trait Counter {
    fn get(&self) -> u64;
    fn put(&mut self, value: u64);
}

impl Counter for usize {
    fn get(&self) -> u64 {
        *self as u64
    }
    fn put(&mut self, value: u64) {
        *self = value as usize;
    }
}

impl Counter for u64 {
    fn get(&self) -> u64 {
        *self
    }
    fn put(&mut self, value: u64) {
        *self = value;
    }
}

macro_rules! carried {
    ($($($field:ident).+),* $(,)?) => {
        /// How many counters a checkpoint carries.
        const COUNTERS: usize = [$(stringify!($($field).+)),*].len();

        fn read_counters(s: &SigF4Statistics) -> Vec<u64> {
            vec![$(Counter::get(&s.$($field).+)),*]
        }

        fn write_counters(s: &mut SigF4Statistics, values: &[u64]) {
            let mut values = values.iter().copied();
            $(Counter::put(&mut s.$($field).+, values.next().expect("checked on reading"));)*
        }
    };
}

// Every count that accumulates over the batches. Clocks, the final interreduction's figures and
// the test traces describe the call that produced them.
carried!(
    common.batches,
    common.elements_added,
    common.max_matrix_rows,
    common.max_matrix_columns,
    pairs_created,
    pairs_singular,
    rejected_product,
    rejected_koszul,
    rejected_zero_row,
    rejected_rewrite,
    rejected_duplicate,
    targets,
    promoted_reducers,
    claim_promotion_fallbacks,
    claim_promotion_kept,
    claim_promotion_ranked,
    claim_discarded_products,
    matrix_entries,
    small_team_batches,
    reducer_rows,
    reductions_to_zero,
    zero_rows,
    singular_rows,
    rows_adding_no_rank,
    coefficient_products,
    products_on_zero_rows,
    products_on_singular_rows,
    lane_batches,
    band_rows,
    symbolic_pieces,
    scan_batches,
    coprime_stop_checks,
    coprime_stop_products,
    pairs_team_blocks,
    peak_pending,
    claim_announcement_waits,
    claim_final_waits,
    claim_peak_live_bytes,
    claim_peak_scratch_bytes,
    pair_work.visited,
    pair_work.koszul.calls,
    pair_work.koszul.covering.calls,
    pair_work.koszul.covering.masks,
    pair_work.koszul.covering.divisibility,
    pair_work.koszul.covering.hits,
    pair_work.koszul.sweep.calls,
    pair_work.koszul.sweep.masks,
    pair_work.koszul.sweep.divisibility,
    pair_work.koszul.sweep.hits,
    pair_work.koszul.kept,
    pair_work.koszul.dropped,
    pair_work.koszul_skipped,
    pair_work.zero_row.calls,
    pair_work.zero_row.covering.calls,
    pair_work.zero_row.covering.masks,
    pair_work.zero_row.covering.divisibility,
    pair_work.zero_row.covering.hits,
    pair_work.zero_row.sweep.calls,
    pair_work.zero_row.sweep.masks,
    pair_work.zero_row.sweep.divisibility,
    pair_work.zero_row.sweep.hits,
    pair_work.zero_row.kept,
    pair_work.zero_row.dropped,
    pair_work.creation_queries.calls,
    pair_work.creation_queries.masks,
    pair_work.creation_queries.divisibility,
    pair_work.creation_queries.hits,
    pair_work.selection_queries.calls,
    pair_work.selection_queries.masks,
    pair_work.selection_queries.divisibility,
    pair_work.selection_queries.hits,
    pair_work.pushed,
    pair_work.rewriter_calls,
    pair_work.rewriter_scanned,
    pair_work.rewriter_divisibility,
);

/// What a pending signature reduces, as the file stores it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Queued {
    Input(u32),
    Pair { element: u32, other: u32 },
}

impl From<Source> for Queued {
    fn from(source: Source) -> Self {
        match source {
            Source::Input(i) => Self::Input(i),
            Source::Pair { element, other } => Self::Pair { element, other },
        }
    }
}

impl From<Queued> for Source {
    fn from(queued: Queued) -> Self {
        match queued {
            Queued::Input(i) => Self::Input(i),
            Queued::Pair { element, other } => Self::Pair { element, other },
        }
    }
}

/// The loop's scalar state beside the basis, the queue and the store.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Scalars {
    new_leads: usize,
    work: u64,
    lane: [u64; 3],
    lead_ideal: (u64, usize),
    coprime: usize,
}

/// The signature engine's state at the start of a selection round.
#[derive(Clone, Debug, PartialEq)]
pub struct SigF4Checkpoint<const N: usize, F: FiniteField> {
    pub(crate) identity: StepCheckpointIdentity,
    order: String,
    limits: String,
    counters: Vec<u64>,
    scalars: Scalars,
    /// Each element's signature and terms: monic, descending in the order.
    basis: Vec<(Signature<N>, Vec<(Monomial<N>, F)>)>,
    /// In queue order: by signature degree, then arrival.
    queue: Vec<(Signature<N>, Queued)>,
    /// By index, then insertion order.
    syzygies: Vec<(Signature<N>, SyzygySource)>,
}

impl<const N: usize, F: FiniteField> SigF4Checkpoint<N, F> {
    /// What this checkpoint belongs to. Its `configuration` is the options that fix the run.
    pub fn identity(&self) -> &StepCheckpointIdentity {
        &self.identity
    }

    /// Batches reduced before the checkpoint, counted from the start of the computation.
    pub fn batches(&self) -> usize {
        self.counters[0] as usize
    }

    /// Elements of the signature basis held.
    pub fn basis_len(&self) -> usize {
        self.basis.len()
    }

    /// Signatures still queued.
    pub fn pending_signatures(&self) -> usize {
        self.queue.len()
    }

    /// Minimal syzygy signatures held.
    pub fn syzygy_signatures(&self) -> usize {
        self.syzygies.len()
    }

    /// The limits of the call that wrote it, as `Debug` writes them. Recorded, not compared.
    pub fn limits(&self) -> &str {
        &self.limits
    }

    /// The checkpoint in its versioned binary format: the step checkpoints' header, then this
    /// engine's body, then SHA-256 over everything before it.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = step_checkpoint::begin(MAGIC, &self.identity);
        put_u32(&mut out, BODY_VERSION);
        put_str(&mut out, &self.order);
        put_str(&mut out, &self.limits);
        put_u64(&mut out, self.counters.len() as u64);
        for &value in &self.counters {
            put_u64(&mut out, value);
        }
        let s = &self.scalars;
        for value in [
            s.new_leads as u64,
            s.work,
            s.lane[0],
            s.lane[1],
            s.lane[2],
            s.lead_ideal.0,
            s.lead_ideal.1 as u64,
            s.coprime as u64,
        ] {
            put_u64(&mut out, value);
        }
        put_u64(&mut out, self.basis.len() as u64);
        for (sig, terms) in &self.basis {
            put_signature(&mut out, sig);
            put_u64(&mut out, terms.len() as u64);
            for (monomial, coefficient) in terms {
                put_monomial(&mut out, monomial);
                put_str(&mut out, &coefficient.to_string());
            }
        }
        put_u64(&mut out, self.queue.len() as u64);
        for (sig, source) in &self.queue {
            put_signature(&mut out, sig);
            match *source {
                Queued::Input(i) => {
                    out.push(0);
                    put_u32(&mut out, i);
                }
                Queued::Pair { element, other } => {
                    out.push(1);
                    put_u32(&mut out, element);
                    put_u32(&mut out, other);
                }
            }
        }
        put_u64(&mut out, self.syzygies.len() as u64);
        for (sig, source) in &self.syzygies {
            put_signature(&mut out, sig);
            out.push(match source {
                SyzygySource::Koszul => 0,
                SyzygySource::ZeroRow => 1,
            });
        }
        step_checkpoint::seal(out)
    }

    /// Read a checkpoint written by [`SigF4Checkpoint::to_bytes`] over this field and ring.
    ///
    /// Checks the format, not the computation: whether it belongs to a call is decided when it is
    /// resumed.
    ///
    /// # Errors
    /// [`CheckpointError::Malformed`] for a torn, corrupted or inconsistent file,
    /// [`CheckpointError::Version`] for another format version, and
    /// [`CheckpointError::Mismatch`] if it was written over another field or variable count.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let (identity, mut reader) = step_checkpoint::open::<N, F>(MAGIC, bytes)?;
        let body = reader.u32()?;
        if body != BODY_VERSION {
            return Err(CheckpointError::Version {
                found: body,
                expected: BODY_VERSION,
            });
        }
        let order = reader.string()?;
        let limits = reader.string()?;
        let count = reader.count(8)?;
        if count != COUNTERS {
            return Err(malformed("the counters are not this build's"));
        }
        let counters = (0..count)
            .map(|_| reader.u64())
            .collect::<Result<Vec<_>, _>>()?;
        let mut words = [0u64; 8];
        for word in &mut words {
            *word = reader.u64()?;
        }
        let small = |value: u64| usize::try_from(value).map_err(|_| malformed("a count overflows"));
        let scalars = Scalars {
            new_leads: small(words[0])?,
            work: words[1],
            lane: [words[2], words[3], words[4]],
            lead_ideal: (words[5], small(words[6])?),
            coprime: small(words[7])?,
        };
        let elements = reader.count(4 * N + 12)?;
        let mut basis = Vec::with_capacity(elements);
        for _ in 0..elements {
            let sig = signature(&mut reader)?;
            let count = reader.count(4 * N + 8)?;
            let mut terms = Vec::with_capacity(count);
            for _ in 0..count {
                let monomial = monomial(&mut reader)?;
                let coefficient = F::from_str(&reader.string()?)
                    .map_err(|_| malformed("a coefficient does not parse"))?;
                if coefficient.is_zero() {
                    return Err(malformed("a stored term has a zero coefficient"));
                }
                terms.push((monomial, coefficient));
            }
            if terms.is_empty() {
                return Err(malformed("a basis element is zero"));
            }
            basis.push((sig, terms));
        }
        let entries = reader.count(4 * N + 9)?;
        let mut queue = Vec::with_capacity(entries);
        for _ in 0..entries {
            let sig = signature(&mut reader)?;
            let source = match reader.take(1)?[0] {
                0 => Queued::Input(reader.u32()?),
                1 => {
                    let (element, other) = (reader.u32()?, reader.u32()?);
                    if element as usize >= elements || other as usize >= elements {
                        return Err(malformed("a pair names an element past the basis"));
                    }
                    Queued::Pair { element, other }
                }
                _ => return Err(malformed("a pending source is neither an input nor a pair")),
            };
            queue.push((sig, source));
        }
        let stored = reader.count(4 * N + 5)?;
        let mut syzygies = Vec::with_capacity(stored);
        for _ in 0..stored {
            let sig = signature(&mut reader)?;
            let source = match reader.take(1)?[0] {
                0 => SyzygySource::Koszul,
                1 => SyzygySource::ZeroRow,
                _ => return Err(malformed("a syzygy source is unknown")),
            };
            syzygies.push((sig, source));
        }
        step_checkpoint::finish(&reader)?;
        Ok(Self {
            identity,
            order,
            limits,
            counters,
            scalars,
            basis,
            queue,
            syzygies,
        })
    }

    /// Write the checkpoint to `path` atomically, as the F4 checkpoint is written.
    ///
    /// # Errors
    /// Any I/O error; the previous file at `path` is then intact.
    pub fn write_atomic(&self, path: &Path) -> io::Result<()> {
        write_bytes_atomic(path, &self.to_bytes())
    }

    /// Read a checkpoint written by [`SigF4Checkpoint::write_atomic`].
    ///
    /// # Errors
    /// [`CheckpointError::Io`] if the file cannot be read, otherwise as
    /// [`SigF4Checkpoint::from_bytes`].
    pub fn read(path: &Path) -> Result<Self, CheckpointError> {
        let bytes = fs::read(path).map_err(|error| CheckpointError::Io(error.to_string()))?;
        Self::from_bytes(&bytes)
    }

    /// Refuse a checkpoint that does not belong to the call described by `identity` and `order`,
    /// or that does not fit its `inputs` distinct generators.
    fn validate(
        &self,
        identity: &StepCheckpointIdentity,
        order: MonomialOrder,
        inputs: usize,
    ) -> Result<(), CheckpointError> {
        identity.accept(&self.identity)?;
        let expected = format!("{order:?}");
        if self.order != expected {
            return Err(CheckpointError::Mismatch {
                what: "monomial order",
                expected,
                found: self.order.clone(),
            });
        }
        let index = |sig: &Signature<N>| (sig.index as usize) < inputs;
        for (sig, terms) in &self.basis {
            if !index(sig) {
                return Err(malformed("a signature names an input past the system"));
            }
            if !terms[0].1.is_one() {
                return Err(malformed("a basis element is not monic"));
            }
            if terms
                .windows(2)
                .any(|pair| order.cmp(&pair[0].0, &pair[1].0) != std::cmp::Ordering::Greater)
            {
                return Err(malformed("terms are not in strictly descending order"));
            }
        }
        for (sig, source) in &self.queue {
            let input = matches!(source, Queued::Input(i) if *i as usize >= inputs);
            if !index(sig) || input {
                return Err(malformed(
                    "a pending signature names an input past the system",
                ));
            }
        }
        if !self.syzygies.iter().all(|(sig, _)| index(sig)) {
            return Err(malformed("a syzygy names an input past the system"));
        }
        Ok(())
    }
}

fn put_monomial<const N: usize>(out: &mut Vec<u8>, monomial: &Monomial<N>) {
    for &exponent in &monomial.exponents {
        put_u32(out, exponent);
    }
}

fn put_signature<const N: usize>(out: &mut Vec<u8>, sig: &Signature<N>) {
    put_monomial(out, &sig.mono);
    put_u32(out, sig.index);
}

fn monomial<const N: usize>(reader: &mut Reader<'_>) -> Result<Monomial<N>, CheckpointError> {
    let mut exponents = [0u32; N];
    for exponent in &mut exponents {
        *exponent = reader.u32()?;
    }
    Ok(Monomial { exponents })
}

fn signature<const N: usize>(reader: &mut Reader<'_>) -> Result<Signature<N>, CheckpointError> {
    let mono = monomial(reader)?;
    Ok(Signature::new(mono, reader.u32()?))
}

/// How a resumable signature run ended without a basis.
#[derive(Clone, Debug)]
pub enum SigF4ResumableError<const N: usize, F: FiniteField> {
    /// Stopped with resumable state: pass the checkpoint back to continue.
    Stopped {
        /// What stopped the run.
        error: SigF4Error,
        /// The state to resume from.
        checkpoint: Box<SigF4Checkpoint<N, F>>,
    },
    /// Failed with nothing to resume: an unsupported order, a failed certificate, or a stop
    /// before the first selection round.
    Failed(SigF4Error),
    /// The checkpoint passed in, or found on disk, was refused.
    Resume(CheckpointError),
    /// [`sig_f4_checkpointed`] could not write a checkpoint, so it stopped rather than run
    /// unprotected.
    Write {
        /// The I/O error.
        error: String,
        /// The state it was writing, which resumes like any other.
        checkpoint: Box<SigF4Checkpoint<N, F>>,
    },
}

/// The outcome of a resumable signature run, with the call's statistics.
pub type SigF4Resumed<const N: usize, F> = (
    Result<Vec<MultivariatePolynomial<N, F>>, SigF4ResumableError<N, F>>,
    SigF4Statistics,
);

/// The signature engine, resumable after a stop (#1228).
///
/// With `resume` set, the run continues from that checkpoint, which must come from the same
/// generators, order and options. A stop on `max_batches`, which counts batches from the start of
/// the whole computation, or on any of `options`' budgets returns [`SigF4ResumableError::Stopped`]
/// with a checkpoint. Resuming it returns the uninterrupted run's reduced basis, through the same
/// batches; the counters in [`SigF4Statistics`] continue from the checkpoint's, while its clocks
/// cover this call. A stop inside a round resumes from that round's start, and a stop in the final
/// interreduction from the end of the last batch when a wall budget or memory ceiling is set.
///
/// Limits, the worker count, certification and stage measurement may change between calls; every
/// other option is part of the checkpoint's identity. The Monte Carlo zero test is refused with
/// [`CheckpointError::Unsupported`].
///
/// ```
/// use zeebra::{fields::Zp2147483647, grobner::{f4, sig_f4_resumable, SigF4Options,
///     SigF4ResumableError}, MonomialOrder, MultivariatePolynomial};
///
/// let names = ["x", "y", "z"];
/// let system: Vec<MultivariatePolynomial<3, Zp2147483647>> =
///     ["x^2 + y*z - 1", "y^2 + x*z - 2", "z^2 + x*y - 3"]
///         .iter().map(|s| MultivariatePolynomial::parse(s, names).unwrap()).collect();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let options = SigF4Options::default();
/// let Err(SigF4ResumableError::Stopped { checkpoint, .. }) =
///     sig_f4_resumable(&system, order, &options, Some(1), None).0
/// else { panic!("one batch does not finish this system") };
/// let resumed = sig_f4_resumable(&system, order, &options, None, Some(&checkpoint)).0;
/// assert_eq!(resumed.unwrap(), f4(&system, order).unwrap());
/// ```
pub fn sig_f4_resumable<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    max_batches: Option<usize>,
    resume: Option<&SigF4Checkpoint<N, F>>,
) -> SigF4Resumed<N, F> {
    run(generators, order, options, max_batches, resume, None, None)
}

/// [`sig_f4_resumable`] with its checkpoint on disk, so a run killed at any moment resumes.
///
/// If `schedule.path` holds a checkpoint the run resumes from it; a file that is not a checkpoint
/// of this computation is refused with [`SigF4ResumableError::Resume`] and left in place. The file
/// is rewritten atomically before a round once a batch has been reduced since the last write and
/// the schedule's interval or batch count has passed. A stop writes it before
/// [`SigF4ResumableError::Stopped`] is returned, and a finished run removes it. A failed write
/// stops the run with [`SigF4ResumableError::Write`]. Calling again with the same arguments
/// continues from the last write, losing at most the work since it.
pub fn sig_f4_checkpointed<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    schedule: &CheckpointSchedule,
) -> SigF4Resumed<N, F> {
    checkpointed(generators, order, options, schedule, None, None)
}

/// [`sig_f4_checkpointed`] with a batch limit and an observer, for the tests.
pub(crate) fn checkpointed<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    schedule: &CheckpointSchedule,
    max_batches: Option<usize>,
    observer: Option<&mut dyn SignatureBatchObserver>,
) -> SigF4Resumed<N, F> {
    let statistics = SigF4Statistics::default();
    if let Some(reason) = unsupported(options) {
        let refusal = CheckpointError::Unsupported { reason };
        return (Err(SigF4ResumableError::Resume(refusal)), statistics);
    }
    let resume = match step_checkpoint::read_existing(&schedule.path) {
        Ok(None) => None,
        Ok(Some(bytes)) => match SigF4Checkpoint::from_bytes(&bytes) {
            Ok(checkpoint) => Some(checkpoint),
            Err(error) => return (Err(SigF4ResumableError::Resume(error)), statistics),
        },
        Err(error) => return (Err(SigF4ResumableError::Resume(error)), statistics),
    };
    let steps = StepCheckpointSchedule {
        path: schedule.path.clone(),
        every: schedule.every,
        every_steps: schedule.every_batches,
    };
    let pace = Pace::new(&steps, resume.as_ref().map_or(0, SigF4Checkpoint::batches));
    let (result, statistics) = run(
        generators,
        order,
        options,
        max_batches,
        resume.as_ref(),
        Some((&schedule.path, pace)),
        observer,
    );
    let result = match result {
        Ok(basis) => {
            // Done; a stale file would only be resumed to the same answer.
            let _ = fs::remove_file(&schedule.path);
            Ok(basis)
        }
        Err(SigF4ResumableError::Stopped { error, checkpoint }) => {
            match checkpoint.write_atomic(&schedule.path) {
                Ok(()) => Err(SigF4ResumableError::Stopped { error, checkpoint }),
                Err(io) => Err(SigF4ResumableError::Write {
                    error: io.to_string(),
                    checkpoint,
                }),
            }
        }
        Err(other) => Err(other),
    };
    (result, statistics)
}

fn run<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &SigF4Options,
    max_batches: Option<usize>,
    resume: Option<&SigF4Checkpoint<N, F>>,
    periodic: Option<(&Path, Pace)>,
    observer: Option<&mut dyn SignatureBatchObserver>,
) -> SigF4Resumed<N, F> {
    let mut statistics = SigF4Statistics::default();
    if let Some(reason) = unsupported(options) {
        let refusal = CheckpointError::Unsupported { reason };
        return (Err(SigF4ResumableError::Resume(refusal)), statistics);
    }
    let identity = StepCheckpointIdentity::of(generators, configuration(options));
    if let Some(checkpoint) = resume {
        if let Err(error) = checkpoint.validate(&identity, order, inputs(generators, order)) {
            return (Err(SigF4ResumableError::Resume(error)), statistics);
        }
    }
    let mut session = Session {
        identity,
        order: format!("{order:?}"),
        limits: limits(options),
        resume,
        max_batches,
        hold_final: options.max_wall_time.is_some() || options.memory_ceiling.is_some(),
        before: None,
        captured: None,
        held: None,
        periodic,
        failure: None,
    };
    let result = super::run_session(
        generators,
        order,
        options,
        &mut statistics,
        None,
        false,
        None,
        observer,
        Some(&mut session),
    )
    .map(Output::into_polynomials);
    let result = match (result, session.failure.take()) {
        (Ok(basis), _) => Ok(basis),
        (Err(_), Some(error)) => Err(SigF4ResumableError::Write {
            error,
            checkpoint: Box::new(
                session
                    .captured
                    .take()
                    .expect("a failed write keeps the checkpoint it was writing"),
            ),
        }),
        (Err(error), None) => {
            let failed = matches!(
                error,
                SigF4Error::Unsupported { .. }
                    | SigF4Error::Budget(F4Error::CertificationFailed { .. })
            );
            let checkpoint = session.captured.take().or(session.held.take());
            match checkpoint.filter(|_| !failed) {
                Some(checkpoint) => Err(SigF4ResumableError::Stopped {
                    error,
                    checkpoint: Box::new(checkpoint),
                }),
                None => Err(SigF4ResumableError::Failed(error)),
            }
        }
    };
    (result, statistics)
}

/// The option that makes a run non-resumable, if any.
fn unsupported(options: &SigF4Options) -> Option<&'static str> {
    if options.sketch_zeros.is_some() {
        return Some("the Monte Carlo zero test draws randomness the checkpoint does not record");
    }
    #[cfg(feature = "research-sigf4")]
    if options.research.carry.is_some() {
        return Some("the research carry hands the run to conventional F4 mid-computation");
    }
    None
}

/// The options that fix the run's trajectory: all but the limits, the workers, certification and
/// stage measurement, none of which changes a batch.
fn configuration(options: &SigF4Options) -> String {
    let mut fixed = options.clone();
    fixed.max_wall_time = None;
    fixed.max_basis_elements = None;
    fixed.max_matrix_rows = 0;
    fixed.max_matrix_columns = 0;
    fixed.memory_ceiling = None;
    fixed.max_live_bytes = None;
    fixed.certify = false;
    fixed.max_certify_time = None;
    fixed.workers = 0;
    fixed.measure_stages = false;
    format!("{fixed:?}")
}

fn limits(options: &SigF4Options) -> String {
    format!(
        "max_wall_time={:?} max_basis_elements={:?} max_matrix_rows={} max_matrix_columns={} \
         memory_ceiling={:?} max_live_bytes={:?}",
        options.max_wall_time,
        options.max_basis_elements,
        options.max_matrix_rows,
        options.max_matrix_columns,
        options.memory_ceiling,
        options.max_live_bytes,
    )
}

/// The engine's input count: distinct nonzero generators made monic, as it dedupes them.
fn inputs<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> usize {
    let mut inputs: Vec<Vec<(Monomial<N>, F)>> = Vec::new();
    for p in generators.iter().filter(|p| !p.is_zero()) {
        let terms = sorted_monic(p, order);
        if !inputs.contains(&terms) {
            inputs.push(terms);
        }
    }
    inputs.len()
}

/// A round's starting state, kept cheaply: the basis and each queued degree as lengths, since a
/// round only appends to them, and the round's own entries, which it removes.
struct Before<const N: usize> {
    basis: usize,
    lengths: Vec<(u64, usize)>,
    first: Vec<Pending<N>>,
    syzygies: Vec<(Signature<N>, SyzygySource)>,
    counters: Vec<u64>,
    scalars: Scalars,
}

impl<const N: usize> Before<N> {
    fn take<F: FiniteField>(
        engine: &Engine<'_, N, F>,
        stop: &LeadIdealStop,
        coprime: &CoprimeStop,
    ) -> Self {
        let lane = engine.lane_reuse;
        Self {
            basis: engine.basis.len(),
            lengths: engine.queue.iter().map(|(&k, v)| (k, v.len())).collect(),
            first: engine.queue.values().next().cloned().unwrap_or_default(),
            syzygies: engine.syzygies.entries().collect(),
            counters: read_counters(&*engine.stats),
            scalars: Scalars {
                new_leads: engine.new_leads,
                work: engine.work,
                lane: [lane.products, lane.targets, lane.entries],
                lead_ideal: (stop.degree, stop.degree_start),
                coprime: coprime.checked,
            },
        }
    }
}

/// What a resumable run threads through the main loop.
pub(crate) struct Session<'a, const N: usize, F: FiniteField> {
    identity: StepCheckpointIdentity,
    order: String,
    limits: String,
    resume: Option<&'a SigF4Checkpoint<N, F>>,
    max_batches: Option<usize>,
    /// Capture the state after the last batch, which an interreduction stop resumes from.
    hold_final: bool,
    before: Option<Before<N>>,
    captured: Option<SigF4Checkpoint<N, F>>,
    held: Option<SigF4Checkpoint<N, F>>,
    periodic: Option<(&'a Path, Pace)>,
    failure: Option<String>,
}

impl<const N: usize, F: FiniteField> Session<'_, N, F> {
    /// Replace the fresh engine's state by the checkpoint's, if resuming.
    pub(super) fn restore(
        &self,
        engine: &mut Engine<'_, N, F>,
        stop: &mut LeadIdealStop,
        coprime: &mut CoprimeStop,
    ) {
        let Some(checkpoint) = self.resume else {
            return;
        };
        engine.queue.clear();
        engine.pending = 0;
        for (sig, terms) in &checkpoint.basis {
            let lead = terms[0].0;
            let terms = if engine.options.id_terms {
                let table = &mut engine.table;
                Terms::Ids {
                    ids: terms
                        .iter()
                        .map(|(m, _)| table.find_or_insert(*m, hash(m)))
                        .collect(),
                    coeffs: terms.iter().map(|&(_, c)| c).collect(),
                }
            } else {
                Terms::Full {
                    terms: terms.clone(),
                    hashes: Vec::new(),
                }
            };
            engine.rank(sig, &lead);
            // A lowered basis limit stops the run at its next insert, not here.
            let _ = engine.enroll(*sig, lead, mask(&lead), terms);
        }
        let inputs = engine.inputs.len();
        engine.syzygies = if engine.options.syzygy_levels {
            SyzygyStore::with_levels(inputs)
        } else {
            SyzygyStore::new(inputs)
        };
        let mut work = InsertWork::default();
        for &(sig, source) in &checkpoint.syzygies {
            engine.syzygies.insert_counted(sig, source, &mut work);
        }
        for &(sig, source) in &checkpoint.queue {
            let pending = Pending {
                sig,
                source: source.into(),
            };
            engine.queue.entry(sig.degree()).or_default().push(pending);
            engine.pending += 1;
        }
        write_counters(engine.stats, &checkpoint.counters);
        let s = checkpoint.scalars;
        engine.new_leads = s.new_leads;
        engine.work = s.work;
        engine.lane_reuse = LaneReuse {
            products: s.lane[0],
            targets: s.lane[1],
            entries: s.lane[2],
        };
        (stop.degree, stop.degree_start) = s.lead_ideal;
        coprime.checked = s.coprime;
        engine.resumed_batches = engine.stats.batches;
    }

    /// At the start of a round: stop on the batch limit or write when due, both from the state
    /// now, and keep that state for a stop later in the round.
    pub(super) fn boundary(
        &mut self,
        engine: &Engine<'_, N, F>,
        stop: &LeadIdealStop,
        coprime: &CoprimeStop,
    ) -> Result<(), SigF4Error> {
        let before = Before::take(engine, stop, coprime);
        let batches = engine.stats.batches;
        if let Some(limit) = self.max_batches.filter(|&limit| batches >= limit) {
            self.captured = Some(self.checkpoint(engine, &before));
            return Err(SigF4Error::Budget(F4Error::TooManyBatches { limit }));
        }
        if let Some((path, pace)) = self.periodic.as_mut() {
            if pace.due(batches) {
                let checkpoint =
                    Self::build(&self.identity, &self.order, &self.limits, engine, &before);
                match checkpoint.write_atomic(path) {
                    Ok(()) => pace.wrote(batches),
                    Err(error) => {
                        // The error surfaced is the write's; this one only ends the loop.
                        self.failure = Some(error.to_string());
                        self.captured = Some(checkpoint);
                        return Err(SigF4Error::Budget(F4Error::StoppedByObserver));
                    }
                }
            }
        }
        self.before = Some(before);
        Ok(())
    }

    /// After the main loop, under a budget the interreduction can cross: the state it resumes from.
    pub(super) fn finish_loop(
        &mut self,
        engine: &Engine<'_, N, F>,
        stop: &LeadIdealStop,
        coprime: &CoprimeStop,
    ) {
        if self.hold_final {
            let before = Before::take(engine, stop, coprime);
            self.held = Some(self.checkpoint(engine, &before));
        }
    }

    fn checkpoint(&self, engine: &Engine<'_, N, F>, before: &Before<N>) -> SigF4Checkpoint<N, F> {
        Self::build(&self.identity, &self.order, &self.limits, engine, before)
    }

    fn build(
        identity: &StepCheckpointIdentity,
        order: &str,
        limits: &str,
        engine: &Engine<'_, N, F>,
        before: &Before<N>,
    ) -> SigF4Checkpoint<N, F> {
        let basis = engine.basis[..before.basis]
            .iter()
            .map(|e| (e.sig, e.terms.pairs(&engine.table).into_owned()))
            .collect();
        let mut queue = Vec::new();
        for (i, &(key, len)) in before.lengths.iter().enumerate() {
            let entries = if i == 0 {
                &before.first[..]
            } else {
                &engine.queue[&key][..len]
            };
            queue.extend(entries.iter().map(|p| (p.sig, Queued::from(p.source))));
        }
        SigF4Checkpoint {
            identity: identity.clone(),
            order: order.to_string(),
            limits: limits.to_string(),
            counters: before.counters.clone(),
            scalars: before.scalars,
            basis,
            queue,
            syzygies: before.syzygies.clone(),
        }
    }
}

/// On a stop in the main loop, capture the state at the round's start. Returns `error`.
pub(super) fn stopped<const N: usize, F: FiniteField>(
    session: &mut Option<&mut Session<'_, N, F>>,
    engine: &Engine<'_, N, F>,
    error: SigF4Error,
) -> SigF4Error {
    if let Some(session) = session.as_deref_mut() {
        if session.captured.is_none() {
            if let Some(before) = session.before.take() {
                session.captured = Some(session.checkpoint(engine, &before));
            }
        }
    }
    error
}

#[cfg(test)]
#[path = "checkpoint_tests.rs"]
mod tests;
