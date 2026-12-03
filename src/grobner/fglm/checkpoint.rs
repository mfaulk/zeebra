//! Checkpoints of the scalar Wiedemann conversion's Krylov sequence (#1228, stage 4).
//!
//! The quotient algebra is rebuilt from the source basis on resume, and the projections are drawn
//! from a fixed seed, so a checkpoint holds only the current attempt's vector, sequence and
//! moments: at most `(N + 3) D` elements. The classical walk is not covered, because its state is
//! dense in `D^2`.

use std::{fs, io, path::Path};

use super::{
    conversion::convert_reported, wiedemann::MAX_ATTEMPTS, ConversionStrategy, FglmControl,
    FglmError, FglmOptions, FglmStage, FglmStatistics,
};
use crate::{
    grobner::{
        f4::checkpoint::{malformed, put_u64, write_bytes_atomic, CheckpointError},
        step_checkpoint::{
            begin, elements, finish, open, put_elements, read_existing, seal, Pace,
            StepCheckpointIdentity, StepCheckpointSchedule,
        },
    },
    FiniteField, MonomialOrder, MultivariatePolynomial,
};

const MAGIC: &[u8; 8] = b"ZBWDCKPT";

/// One attempt's state at the top of Krylov step `k`.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Krylov<F> {
    /// The projection times the last operator's `k`-th power.
    pub(super) projection: Vec<F>,
    /// The first `k` terms of the scalar sequence.
    pub(super) sequence: Vec<F>,
    /// The first `min(k, D)` moments of every variable but the last.
    pub(super) moments: Vec<Vec<F>>,
    /// The last prefix recurrence whose closure test failed.
    pub(super) tested: Vec<F>,
}

impl<F> Krylov<F> {
    /// Step zero of an attempt over `N` variables.
    pub(super) fn new<const N: usize>(projection: Vec<F>) -> Self {
        let d = projection.len();
        Self {
            projection,
            sequence: Vec::with_capacity(2 * d),
            moments: (1..N).map(|_| Vec::with_capacity(d)).collect(),
            tested: Vec::new(),
        }
    }
}

/// A Wiedemann conversion stopped in, or after, an attempt's Krylov sequence.
#[derive(Clone, Debug, PartialEq)]
pub struct WiedemannCheckpoint<const N: usize, F: FiniteField> {
    identity: StepCheckpointIdentity,
    /// The attempt's index. The attempts before it were rejected.
    pub(super) attempt: usize,
    /// Terms of the sequence computed.
    pub(super) step: usize,
    /// [`FglmStatistics::wiedemann_products`] here.
    products: usize,
    /// [`FglmStatistics::wiedemann_prefix_recurrences`] here.
    prefix_recurrences: usize,
    pub(super) krylov: Krylov<F>,
}

impl<const N: usize, F: FiniteField> WiedemannCheckpoint<N, F> {
    /// What this checkpoint belongs to.
    pub fn identity(&self) -> &StepCheckpointIdentity {
        &self.identity
    }

    /// The quotient dimension `D`.
    pub fn quotient_dimension(&self) -> usize {
        self.krylov.projection.len()
    }

    /// Terms computed of the current attempt's `2 D`-term sequence.
    pub fn sequence_terms(&self) -> usize {
        self.step
    }

    /// [`FglmStatistics::wiedemann_products`] when the checkpoint was taken.
    pub fn products(&self) -> usize {
        self.products
    }

    /// Put the counters back as they were when `self.attempt` had not yet been counted.
    pub(super) fn restore_counters(&self, stats: &mut FglmStatistics) {
        stats.wiedemann_attempts = self.attempt;
        stats.wiedemann_products = self.products;
        stats.wiedemann_prefix_recurrences = self.prefix_recurrences;
    }

    /// The checkpoint in the versioned binary format, SHA-256 last.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = begin(MAGIC, &self.identity);
        for value in [
            self.attempt,
            self.step,
            self.products,
            self.prefix_recurrences,
        ] {
            put_u64(&mut out, value as u64);
        }
        let krylov = &self.krylov;
        put_elements(&mut out, &krylov.projection);
        put_elements(&mut out, &krylov.sequence);
        for moments in &krylov.moments {
            put_elements(&mut out, moments);
        }
        put_elements(&mut out, &krylov.tested);
        seal(out)
    }

    /// Read a checkpoint written by [`Self::to_bytes`] over this field and ring.
    ///
    /// Whether it belongs to a given conversion is decided when it is resumed.
    ///
    /// # Errors
    /// [`CheckpointError::Malformed`], [`CheckpointError::Version`] or
    /// [`CheckpointError::Mismatch`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let (identity, mut reader) = open::<N, F>(MAGIC, bytes)?;
        let attempt = reader.usize()?;
        let step = reader.usize()?;
        let products = reader.usize()?;
        let prefix_recurrences = reader.usize()?;
        let krylov = Krylov {
            projection: elements(&mut reader)?,
            sequence: elements(&mut reader)?,
            moments: (1..N)
                .map(|_| elements(&mut reader))
                .collect::<Result<Vec<_>, _>>()?,
            tested: elements(&mut reader)?,
        };
        finish(&reader)?;
        let d = krylov.projection.len();
        if attempt >= MAX_ATTEMPTS
            || d == 0
            || step > 2 * d
            || krylov.sequence.len() != step
            || krylov.moments.iter().any(|m| m.len() != step.min(d))
            || krylov.tested.len() > d
        {
            return Err(malformed("the Krylov state's lengths are inconsistent"));
        }
        Ok(Self {
            identity,
            attempt,
            step,
            products,
            prefix_recurrences,
            krylov,
        })
    }

    /// Write the checkpoint to `path` atomically: a temporary file beside it, fsync, rename.
    ///
    /// # Errors
    /// Any I/O error.
    pub fn write_atomic(&self, path: &Path) -> io::Result<()> {
        write_bytes_atomic(path, &self.to_bytes())
    }

    /// Read a checkpoint written by [`Self::write_atomic`].
    ///
    /// # Errors
    /// [`CheckpointError::Io`] if the file cannot be read, otherwise as [`Self::from_bytes`].
    pub fn read(path: &Path) -> Result<Self, CheckpointError> {
        let bytes = fs::read(path).map_err(|error| CheckpointError::Io(error.to_string()))?;
        Self::from_bytes(&bytes)
    }
}

/// How a resumable conversion ended without a basis.
#[derive(Clone, Debug)]
pub enum FglmResumableError<const N: usize, F: FiniteField> {
    /// Stopped with resumable state: pass the checkpoint back to continue.
    Stopped {
        /// The deadline, cancellation or limit that stopped the conversion.
        error: FglmError,
        /// The state to resume from.
        checkpoint: Box<WiedemannCheckpoint<N, F>>,
    },
    /// Failed before this call had any Krylov state, so there is nothing new to resume. A
    /// checkpoint passed in, or on disk, is still good.
    Failed(FglmError),
    /// The checkpoint was refused.
    Resume(CheckpointError),
    /// [`fglm_to_lex_checkpointed`] could not write a checkpoint, so it stopped.
    Write {
        /// The I/O error.
        error: String,
        /// The state it was writing, which resumes like any other.
        checkpoint: Box<WiedemannCheckpoint<N, F>>,
    },
}

type Conversion<const N: usize, F> = (
    Result<Vec<MultivariatePolynomial<N, F>>, FglmResumableError<N, F>>,
    FglmStatistics,
);

/// Where a scheduled checkpoint goes: the file, or a test's recorder.
type Sink<'a, const N: usize, F> =
    &'a mut (dyn FnMut(&WiedemannCheckpoint<N, F>) -> io::Result<()> + 'a);

/// What a resumable conversion threads through the Wiedemann attempts.
pub(super) struct Session<'a, const N: usize, F: FiniteField> {
    identity: StepCheckpointIdentity,
    resume: Option<&'a WiedemannCheckpoint<N, F>>,
    /// The newest state captured, which is what a stop anywhere after it returns.
    captured: Option<WiedemannCheckpoint<N, F>>,
    periodic: Option<(Pace, Sink<'a, N, F>)>,
    /// A checkpoint of another quotient, which ended the conversion.
    refusal: Option<CheckpointError>,
    /// The write error that ended the conversion.
    failure: Option<String>,
}

/// Unwinds the conversion after a refusal or a failed write. Never returned to the caller.
const ABORTED: FglmError = FglmError::Cancelled {
    stage: FglmStage::Wiedemann,
};

impl<'a, const N: usize, F: FiniteField> Session<'a, N, F> {
    /// The checkpoint to start from, if any, refused unless it is of a `d`-dimensional quotient.
    pub(super) fn resume_point(
        &mut self,
        d: usize,
    ) -> Result<Option<&'a WiedemannCheckpoint<N, F>>, FglmError> {
        match self.resume {
            Some(checkpoint) if checkpoint.quotient_dimension() != d => {
                self.refusal = Some(CheckpointError::Mismatch {
                    what: "quotient dimension",
                    expected: d.to_string(),
                    found: checkpoint.quotient_dimension().to_string(),
                });
                Err(ABORTED)
            }
            resume => Ok(resume),
        }
    }

    /// Record the state at the top of step `step`, or after the sequence when `step` is `2 D`.
    pub(super) fn capture(&mut self, step: usize, krylov: &Krylov<F>, stats: &FglmStatistics) {
        self.captured = Some(WiedemannCheckpoint {
            identity: self.identity.clone(),
            attempt: stats.wiedemann_attempts - 1,
            step,
            products: stats.wiedemann_products,
            prefix_recurrences: stats.wiedemann_prefix_recurrences,
            krylov: krylov.clone(),
        });
    }

    /// The scheduled write, if one is due.
    pub(super) fn write_if_due(
        &mut self,
        step: usize,
        krylov: &Krylov<F>,
        stats: &FglmStatistics,
    ) -> Result<(), FglmError> {
        let products = stats.wiedemann_products;
        let due = |(pace, _): &(Pace, _)| pace.due(products);
        if !self.periodic.as_ref().is_some_and(due) {
            return Ok(());
        }
        self.capture(step, krylov, stats);
        if let (Some((pace, write)), Some(checkpoint)) = (&mut self.periodic, &self.captured) {
            if let Err(error) = write(checkpoint) {
                self.failure = Some(error.to_string());
                return Err(ABORTED);
            }
            pace.wrote(products);
        }
        Ok(())
    }
}

/// [`fglm_to_lex_with_control`](super::fglm_to_lex_with_control), resumable from inside a Wiedemann
/// attempt.
///
/// A conversion that ends in an error after its first Krylov steps — the control's deadline or
/// cancellation, or a limit the classical fallback crosses — returns
/// [`FglmResumableError::Stopped`] with a checkpoint. Passing it back with the same source, order,
/// strategy and operator storage continues the sequence. The basis and, timings apart, the
/// statistics are then those of the uninterrupted conversion. Budgets and the control may change.
///
/// Only the Krylov sequence is saved. A resumed call rebuilds the quotient algebra, and repeats the
/// reconstruction, certificate or classical walk it was stopped in, so its deadline has to cover
/// those. [`ConversionStrategy::Classical`] never runs a sequence and is refused with
/// [`CheckpointError::Unsupported`]. A conversion that [`ConversionStrategy::Adaptive`] sends
/// straight to the classical walk runs, but leaves no checkpoint.
///
/// ```
/// use std::sync::atomic::AtomicBool;
/// use zeebra::{
///     fields::Zp2147483647 as F,
///     grobner::{f4, fglm_to_lex, fglm_to_lex_resumable, ConversionStrategy, FglmControl,
///         FglmOptions, FglmResumableError},
///     MonomialOrder, MultivariatePolynomial,
/// };
///
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let system: Vec<MultivariatePolynomial<2, F>> = ["x - y^2", "y^9 - y - 1"]
///     .iter()
///     .map(|s| MultivariatePolynomial::parse(s, ["x", "y"]).unwrap())
///     .collect();
/// let source = f4(&system, order).unwrap();
/// let options = FglmOptions {
///     conversion_strategy: ConversionStrategy::Wiedemann,
///     ..FglmOptions::default()
/// };
/// let cancel = AtomicBool::new(false);
/// let control = FglmControl::unlimited().with_cancellation(&cancel);
/// let mut resume = None;
/// let basis = loop {
///     match fglm_to_lex_resumable(&source, order, &options, &control, resume.as_deref()).0 {
///         Ok(basis) => break basis,
///         Err(FglmResumableError::Stopped { checkpoint, .. }) => resume = Some(checkpoint),
///         Err(other) => panic!("{other:?}"),
///     }
/// };
/// assert_eq!(basis, fglm_to_lex(&source, order).unwrap());
/// ```
pub fn fglm_to_lex_resumable<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    resume: Option<&WiedemannCheckpoint<N, F>>,
) -> Conversion<N, F> {
    run(source_basis, source_order, options, control, resume, None)
}

/// [`fglm_to_lex_resumable`] with its checkpoint on disk, so a conversion killed in its Krylov
/// sequence resumes.
///
/// If `schedule.path` holds a checkpoint of this conversion, the call resumes from it, and any
/// other file is refused with [`FglmResumableError::Resume`] and left in place. The file is
/// rewritten atomically on the schedule, where a step is one operator product, and before
/// [`FglmResumableError::Stopped`] is returned. A conversion that finishes removes it. A write that
/// fails stops the conversion with [`FglmResumableError::Write`].
pub fn fglm_to_lex_checkpointed<const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    schedule: &StepCheckpointSchedule,
) -> Conversion<N, F> {
    let parse = |bytes: Vec<u8>| WiedemannCheckpoint::from_bytes(&bytes);
    let resume = match read_existing(&schedule.path).and_then(|b| b.map(parse).transpose()) {
        Ok(resume) => resume,
        Err(error) => return refused(error),
    };
    let mut write =
        |checkpoint: &WiedemannCheckpoint<N, F>| checkpoint.write_atomic(&schedule.path);
    let done = resume.as_ref().map_or(0, WiedemannCheckpoint::products);
    let (result, statistics) = run(
        source_basis,
        source_order,
        options,
        control,
        resume.as_ref(),
        Some((Pace::new(schedule, done), &mut write)),
    );
    let result = match result {
        Ok(basis) => {
            let _ = fs::remove_file(&schedule.path);
            Ok(basis)
        }
        Err(FglmResumableError::Stopped { error, checkpoint }) => {
            match checkpoint.write_atomic(&schedule.path) {
                Ok(()) => Err(FglmResumableError::Stopped { error, checkpoint }),
                Err(io) => Err(FglmResumableError::Write {
                    error: io.to_string(),
                    checkpoint,
                }),
            }
        }
        Err(other) => Err(other),
    };
    (result, statistics)
}

fn refused<const N: usize, F: FiniteField>(error: CheckpointError) -> Conversion<N, F> {
    (
        Err(FglmResumableError::Resume(error)),
        FglmStatistics::default(),
    )
}

fn run<'a, const N: usize, F: FiniteField>(
    source_basis: &[MultivariatePolynomial<N, F>],
    source_order: MonomialOrder,
    options: &FglmOptions,
    control: &FglmControl<'_>,
    resume: Option<&'a WiedemannCheckpoint<N, F>>,
    periodic: Option<(Pace, Sink<'a, N, F>)>,
) -> Conversion<N, F> {
    if options.conversion_strategy == ConversionStrategy::Classical {
        return refused(CheckpointError::Unsupported {
            reason: "the classical walk keeps state the checkpoint does not record",
        });
    }
    // The storage sets an operator's cell count, which decides adaptive selection and which
    // prefixes are tested; every construction strategy builds the same operators.
    let identity = StepCheckpointIdentity::of(
        source_basis,
        format!(
            "order={source_order:?} strategy={:?} storage={:?}",
            options.conversion_strategy, options.operator_storage
        ),
    );
    if let Some(checkpoint) = resume {
        if let Err(error) = identity.accept(&checkpoint.identity) {
            return refused(error);
        }
    }
    let mut session = Session {
        identity,
        resume,
        captured: None,
        periodic,
        refusal: None,
        failure: None,
    };
    let (result, mut statistics) = convert_reported(
        source_basis,
        source_order,
        options,
        control,
        Some(&mut session),
    );
    if session.refusal.is_some() || session.failure.is_some() {
        statistics.stopped_at = None;
    }
    let result = result.map_err(|error| {
        if let Some(refusal) = session.refusal.take() {
            return FglmResumableError::Resume(refusal);
        }
        let Some(checkpoint) = session.captured.take().map(Box::new) else {
            return FglmResumableError::Failed(error);
        };
        match session.failure.take() {
            Some(error) => FglmResumableError::Write { error, checkpoint },
            None => FglmResumableError::Stopped { error, checkpoint },
        }
    });
    (result, statistics)
}

#[cfg(test)]
#[path = "checkpoint_tests.rs"]
mod tests;
