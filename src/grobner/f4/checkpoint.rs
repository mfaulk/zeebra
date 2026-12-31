//! Stop-and-resume for conventional F4 at batch boundaries (#1228).
//!
//! A run under [`f4_resumable`] that stops on a limit hands back an [`F4Checkpoint`]: the basis
//! so far, the pair set still pending, the chain criterion's handled set and the cumulative
//! counters. Passing it to another call resumes the computation where it stopped, typically under a
//! larger limit. The result is the same reduced basis the uninterrupted run returns, element for
//! element, because a reduced Gröbner basis is unique for its ideal and order and the checkpoint
//! preserves the loop's invariant: every pair not pending has a standard representation modulo
//! the basis. A stop at a batch boundary resumes on the *same trajectory* as well, batch for batch.
//!
//! The file format is versioned, self-describing and checksummed. Resume refuses, with a typed
//! [`CheckpointError`], a checkpoint written by another format or crate version, or for another
//! field, ring, monomial order, input or pair configuration. Limits and instrumentation are free
//! to change between runs, since raising a limit is the point.
//!
//! [`f4_checkpointed`] keeps the checkpoint in a file on a [`CheckpointSchedule`], so a process
//! killed at any moment restarts from its last write. See `docs/research/f4-checkpoint-resume.md`.

use std::{
    fmt,
    fs::{self, File},
    io::{self, Write},
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use crate::{
    grobner::{
        f4::{F4Error, F4Options, F4Statistics},
        pairs::CriterionCounts,
    },
    poly::MonomialOrder,
    util::Sha256,
    FiniteField, Monomial, MultivariatePolynomial,
};

/// The on-disk format's version. Bumped on any change to the layout below.
pub const CHECKPOINT_FORMAT_VERSION: u32 = 2;

const MAGIC: &[u8; 8] = b"ZBF4CKPT";

/// The commit stamped at build time through `ZEEBRA_GIT_COMMIT`, if the builder set it.
pub(crate) const BUILD_COMMIT: Option<&str> = option_env!("ZEEBRA_GIT_COMMIT");

/// What a checkpoint belongs to. Two runs with equal identities compute the same thing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointIdentity {
    /// `CARGO_PKG_VERSION` of the writer.
    pub crate_version: String,
    /// The writer's commit when it was built with `ZEEBRA_GIT_COMMIT`, otherwise empty.
    pub commit: String,
    /// The coefficient field: its Rust type name and its `-1`, which is what tells two moduli of
    /// [`RuntimePrimeField`](crate::fields::RuntimePrimeField) apart.
    pub field: String,
    /// The number of variables.
    pub variables: u32,
    /// The monomial order, as `Debug` writes it.
    pub order: String,
    /// The pair criteria and schedule, which define the pair set the checkpoint stores.
    pub pairs: String,
    /// SHA-256 over the generators as given, terms in a fixed order.
    pub input_digest: [u8; 32],
}

pub(crate) fn field_identity<F: FiniteField>() -> String {
    format!("{} (-1 = {})", std::any::type_name::<F>(), -F::one())
}

impl CheckpointIdentity {
    /// The identity of `generators` under `order` and `options`, written by this build.
    pub fn of<const N: usize, F: FiniteField>(
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
        options: &F4Options,
    ) -> Self {
        Self {
            crate_version: env!("CARGO_PKG_VERSION").to_string(),
            commit: BUILD_COMMIT.unwrap_or("").to_string(),
            field: field_identity::<F>(),
            variables: N as u32,
            order: format!("{order:?}"),
            pairs: format!(
                "{:?} schedule={}",
                options.pairs.criteria,
                options.pairs.schedule.name()
            ),
            input_digest: input_digest(generators),
        }
    }

    /// The first field that differs, as `(name, expected, found)`.
    fn first_difference(&self, found: &Self) -> Option<(&'static str, String, String)> {
        let pairs: [(&'static str, String, String); 6] = [
            (
                "crate version",
                self.crate_version.clone(),
                found.crate_version.clone(),
            ),
            ("field", self.field.clone(), found.field.clone()),
            (
                "variables",
                self.variables.to_string(),
                found.variables.to_string(),
            ),
            ("monomial order", self.order.clone(), found.order.clone()),
            (
                "pair configuration",
                self.pairs.clone(),
                found.pairs.clone(),
            ),
            (
                "input digest",
                hex(&self.input_digest),
                hex(&found.input_digest),
            ),
        ];
        // A commit is compared only when both sides recorded one: an unstamped build cannot
        // know its own, and refusing on that would refuse every checkpoint it wrote.
        if !self.commit.is_empty() && !found.commit.is_empty() && self.commit != found.commit {
            return Some(("commit", self.commit.clone(), found.commit.clone()));
        }
        pairs
            .into_iter()
            .find(|(_, expected, found)| expected != found)
    }
}

/// The counters a resumed run continues from, so its statistics describe the whole computation.
///
/// Every other [`F4Statistics`] field covers the resumed segment only.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CarriedCounters {
    /// [`F4Work::batches`](crate::grobner::F4Work::batches).
    pub batches: usize,
    /// [`F4Statistics::pairs_considered`].
    pub pairs_considered: usize,
    /// [`F4Statistics::pairs_reduced`].
    pub pairs_reduced: usize,
    /// [`F4Work::elements_added`](crate::grobner::F4Work::elements_added).
    pub elements_added: usize,
    /// [`F4Statistics::criteria`].
    pub criteria: CriterionCounts,
    /// [`F4Statistics::max_pair_degree`].
    pub max_pair_degree: u64,
    /// [`F4Statistics::max_terms`].
    pub max_terms: usize,
    /// [`F4Statistics::row_operations`].
    pub row_operations: usize,
    /// [`F4Statistics::zero_rows`].
    pub zero_rows: usize,
    /// [`F4Statistics::reducer_rows`].
    pub reducer_rows: usize,
    /// [`F4Work::max_matrix_rows`](crate::grobner::F4Work::max_matrix_rows).
    pub max_matrix_rows: usize,
    /// [`F4Work::max_matrix_columns`](crate::grobner::F4Work::max_matrix_columns).
    pub max_matrix_columns: usize,
    /// [`F4Statistics::step_degrees`].
    pub step_degrees: Vec<u64>,
}

impl CarriedCounters {
    pub(crate) fn from_statistics(statistics: &F4Statistics, criteria: CriterionCounts) -> Self {
        Self {
            batches: statistics.batches,
            pairs_considered: statistics.pairs_considered,
            pairs_reduced: statistics.pairs_reduced,
            elements_added: statistics.elements_added,
            criteria,
            max_pair_degree: statistics.max_pair_degree,
            max_terms: statistics.max_terms,
            row_operations: statistics.row_operations,
            zero_rows: statistics.zero_rows,
            reducer_rows: statistics.reducer_rows,
            max_matrix_rows: statistics.max_matrix_rows,
            max_matrix_columns: statistics.max_matrix_columns,
            step_degrees: statistics.step_degrees.clone(),
        }
    }

    pub(crate) fn restore_into(&self, statistics: &mut F4Statistics) {
        statistics.batches = self.batches;
        statistics.pairs_considered = self.pairs_considered;
        statistics.pairs_reduced = self.pairs_reduced;
        statistics.elements_added = self.elements_added;
        statistics.max_pair_degree = self.max_pair_degree;
        statistics.max_terms = self.max_terms;
        statistics.row_operations = self.row_operations;
        statistics.zero_rows = self.zero_rows;
        statistics.reducer_rows = self.reducer_rows;
        statistics.max_matrix_rows = self.max_matrix_rows;
        statistics.max_matrix_columns = self.max_matrix_columns;
        statistics.step_degrees = self.step_degrees.clone();
    }
}

/// The state of a stopped F4 run at a batch boundary.
#[derive(Clone, Debug, PartialEq)]
pub struct F4Checkpoint<const N: usize, F: FiniteField> {
    pub(crate) identity: CheckpointIdentity,
    /// Monic, in index order; pair keys index into it.
    pub(crate) basis: Vec<MultivariatePolynomial<N, F>>,
    pub(crate) pending: Vec<(usize, usize)>,
    pub(crate) handled: Vec<(usize, usize)>,
    pub(crate) track_handled: bool,
    pub(crate) counters: CarriedCounters,
}

impl<const N: usize, F: FiniteField> F4Checkpoint<N, F> {
    /// What this checkpoint belongs to.
    pub fn identity(&self) -> &CheckpointIdentity {
        &self.identity
    }

    /// The basis elements held, generators included.
    pub fn basis_len(&self) -> usize {
        self.basis.len()
    }

    /// Pairs still to be processed.
    pub fn pending_pairs(&self) -> usize {
        self.pending.len()
    }

    /// Pairs in the chain criterion's handled set.
    pub fn handled_pairs(&self) -> usize {
        self.handled.len()
    }

    /// Terms across the basis, which is what the checkpoint's size is mostly made of.
    pub fn basis_terms(&self) -> usize {
        self.basis.iter().map(|element| element.terms().len()).sum()
    }

    /// The counters the resumed run continues from.
    pub fn counters(&self) -> &CarriedCounters {
        &self.counters
    }

    /// The checkpoint in the versioned binary format.
    ///
    /// Little-endian throughout. Coefficients are written as the text [`Display`](fmt::Display)
    /// gives, which [`FiniteField::from_str`] reads back exactly for every field in the crate. The
    /// last 32 bytes are SHA-256 over everything before them.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(MAGIC);
        put_u32(&mut out, CHECKPOINT_FORMAT_VERSION);
        let identity = &self.identity;
        for text in [
            &identity.crate_version,
            &identity.commit,
            &identity.field,
            &identity.order,
            &identity.pairs,
        ] {
            put_str(&mut out, text);
        }
        put_u32(&mut out, identity.variables);
        out.extend_from_slice(&identity.input_digest);

        let counters = &self.counters;
        for value in [
            counters.batches,
            counters.pairs_considered,
            counters.pairs_reduced,
            counters.elements_added,
            counters.criteria.product,
            counters.criteria.chain,
            counters.criteria.gebauer_moller,
            counters.criteria.gebauer_moller_b,
            counters.criteria.gebauer_moller_m,
            counters.criteria.gebauer_moller_f,
            counters.max_terms,
            counters.row_operations,
            counters.zero_rows,
            counters.reducer_rows,
            counters.max_matrix_rows,
            counters.max_matrix_columns,
        ] {
            put_u64(&mut out, value as u64);
        }
        put_u64(&mut out, counters.max_pair_degree);
        put_u64(&mut out, counters.step_degrees.len() as u64);
        for &degree in &counters.step_degrees {
            put_u64(&mut out, degree);
        }

        put_u64(&mut out, self.basis.len() as u64);
        for polynomial in &self.basis {
            let terms = sorted_terms(polynomial);
            put_u64(&mut out, terms.len() as u64);
            for (monomial, coefficient) in terms {
                for &exponent in &monomial.exponents {
                    put_u32(&mut out, exponent);
                }
                put_str(&mut out, &coefficient.to_string());
            }
        }
        for keys in [&self.pending, &self.handled] {
            put_u64(&mut out, keys.len() as u64);
            for &(left, right) in keys {
                put_u64(&mut out, left as u64);
                put_u64(&mut out, right as u64);
            }
        }
        out.push(u8::from(self.track_handled));

        let mut hasher = Sha256::new();
        hasher.update(&out);
        out.extend_from_slice(&hasher.finalize());
        out
    }

    /// Read a checkpoint written by [`F4Checkpoint::to_bytes`] over this field and ring.
    ///
    /// Checks the format, not the computation: whether it belongs to a given call is decided when
    /// it is resumed, against that call's identity.
    ///
    /// # Errors
    /// [`CheckpointError::Malformed`] for a torn, corrupted or structurally invalid file,
    /// [`CheckpointError::Version`] for another format version, and
    /// [`CheckpointError::Mismatch`] if it was written over another field or variable count.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        if bytes.len() < MAGIC.len() + 4 + 32 || &bytes[..MAGIC.len()] != MAGIC {
            return Err(malformed("not an F4 checkpoint"));
        }
        let (body, checksum) = bytes.split_at(bytes.len() - 32);
        let mut reader = Reader {
            bytes: body,
            at: MAGIC.len(),
        };
        let version = reader.u32()?;
        if version != CHECKPOINT_FORMAT_VERSION {
            return Err(CheckpointError::Version {
                found: version,
                expected: CHECKPOINT_FORMAT_VERSION,
            });
        }
        let mut hasher = Sha256::new();
        hasher.update(body);
        if hasher.finalize()[..] != checksum[..] {
            return Err(malformed(
                "checksum does not match: the file is torn or corrupted",
            ));
        }

        let crate_version = reader.string()?;
        let commit = reader.string()?;
        let field = reader.string()?;
        let order = reader.string()?;
        let pairs = reader.string()?;
        let variables = reader.u32()?;
        let mut input_digest = [0u8; 32];
        input_digest.copy_from_slice(reader.take(32)?);
        let identity = CheckpointIdentity {
            crate_version,
            commit,
            field,
            variables,
            order,
            pairs,
            input_digest,
        };
        // Refused here, before any coefficient is parsed in the wrong field.
        let here = field_identity::<F>();
        if identity.field != here {
            return Err(CheckpointError::Mismatch {
                what: "field",
                expected: here.to_string(),
                found: identity.field,
            });
        }
        if identity.variables as usize != N {
            return Err(CheckpointError::Mismatch {
                what: "variables",
                expected: N.to_string(),
                found: identity.variables.to_string(),
            });
        }

        let mut words = [0usize; 16];
        for word in &mut words {
            *word = reader.usize()?;
        }
        let max_pair_degree = reader.u64()?;
        let steps = reader.count(8)?;
        let step_degrees = (0..steps)
            .map(|_| reader.u64())
            .collect::<Result<Vec<_>, _>>()?;
        let counters = CarriedCounters {
            batches: words[0],
            pairs_considered: words[1],
            pairs_reduced: words[2],
            elements_added: words[3],
            criteria: CriterionCounts {
                product: words[4],
                chain: words[5],
                gebauer_moller: words[6],
                gebauer_moller_b: words[7],
                gebauer_moller_m: words[8],
                gebauer_moller_f: words[9],
            },
            max_terms: words[10],
            row_operations: words[11],
            zero_rows: words[12],
            reducer_rows: words[13],
            max_matrix_rows: words[14],
            max_matrix_columns: words[15],
            max_pair_degree,
            step_degrees,
        };

        let elements = reader.count(8)?;
        let mut basis = Vec::with_capacity(elements);
        for _ in 0..elements {
            let count = reader.count(4 * N + 8)?;
            let mut terms = Vec::with_capacity(count);
            for _ in 0..count {
                let mut exponents = [0u32; N];
                for exponent in &mut exponents {
                    *exponent = reader.u32()?;
                }
                let text = reader.string()?;
                let coefficient =
                    F::from_str(&text).map_err(|_| malformed("a coefficient does not parse"))?;
                if coefficient.is_zero() {
                    return Err(malformed("a stored term has a zero coefficient"));
                }
                terms.push((Monomial { exponents }, coefficient));
            }
            if terms.is_empty() {
                return Err(malformed("a basis element is zero"));
            }
            if terms.windows(2).any(|pair| pair[0].0 <= pair[1].0) {
                return Err(malformed("terms are not in strictly descending order"));
            }
            basis.push(MultivariatePolynomial::new(&terms));
        }
        let keys = |reader: &mut Reader| -> Result<Vec<(usize, usize)>, CheckpointError> {
            let count = reader.count(16)?;
            let mut keys = Vec::with_capacity(count);
            for _ in 0..count {
                let (left, right) = (reader.usize()?, reader.usize()?);
                if left >= right || right >= elements {
                    return Err(malformed("a pair index is out of range"));
                }
                keys.push((left, right));
            }
            if keys.windows(2).any(|pair| pair[0] >= pair[1]) {
                return Err(malformed("pair keys are not sorted and distinct"));
            }
            Ok(keys)
        };
        let pending = keys(&mut reader)?;
        let handled = keys(&mut reader)?;
        let track_handled = match reader.take(1)?[0] {
            0 => false,
            1 => true,
            _ => return Err(malformed("a flag is neither 0 nor 1")),
        };
        if reader.at != body.len() {
            return Err(malformed("trailing bytes after the checkpoint"));
        }
        Ok(Self {
            identity,
            basis,
            pending,
            handled,
            track_handled,
            counters,
        })
    }

    /// Write the checkpoint to `path` atomically: a temporary file beside it, fsync, rename.
    ///
    /// A crash during the write leaves the previous file at `path` intact, which is what a
    /// checkpoint taken to survive that crash needs.
    ///
    /// # Errors
    /// Any I/O error; the temporary file is removed on failure where possible.
    pub fn write_atomic(&self, path: &Path) -> io::Result<()> {
        write_bytes_atomic(path, &self.to_bytes())
    }

    /// Read a checkpoint written by [`F4Checkpoint::write_atomic`].
    ///
    /// # Errors
    /// [`CheckpointError::Io`] if the file cannot be read, otherwise as
    /// [`F4Checkpoint::from_bytes`].
    pub fn read(path: &Path) -> Result<Self, CheckpointError> {
        let bytes = fs::read(path).map_err(|error| CheckpointError::Io(error.to_string()))?;
        Self::from_bytes(&bytes)
    }

    /// Refuse a checkpoint that does not belong to the call identified by `expected`, or whose
    /// basis does not start with that call's generators.
    pub(crate) fn validate(
        &self,
        expected: &CheckpointIdentity,
        generators: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> Result<(), CheckpointError> {
        if let Some((what, expected, found)) = expected.first_difference(&self.identity) {
            return Err(CheckpointError::Mismatch {
                what,
                expected,
                found,
            });
        }
        if generators.len() > self.basis.len() || self.basis[..generators.len()] != *generators {
            return Err(malformed(
                "the basis does not start with the call's generators",
            ));
        }
        if self
            .basis
            .iter()
            .any(|element| !element.leading_coefficient(order).is_one())
        {
            return Err(malformed("a basis element is not monic"));
        }
        Ok(())
    }
}

/// Replace `path` by `bytes`: a temporary file beside it, fsync, rename, fsync of the directory.
pub(crate) fn write_bytes_atomic(path: &Path, bytes: &[u8]) -> io::Result<()> {
    // A killed process can leave a file behind, and threads share a PID.
    // Only clean up a path that this call created and has not yet renamed.
    let mut base = path.as_os_str().to_owned();
    base.push(format!(".tmp-{}", std::process::id()));
    let mut temporary = PathBuf::from(&base);
    let mut retry = 0_u64;
    let mut file = loop {
        match File::create_new(&temporary) {
            Ok(file) => break file,
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {
                retry += 1;
                let mut name = base.clone();
                name.push(format!("-{retry}"));
                temporary = PathBuf::from(name);
            }
            Err(error) => return Err(error),
        }
    };
    let written = (|| {
        file.write_all(bytes)?;
        file.sync_all()?;
        drop(file);
        fs::rename(&temporary, path)
    })();
    if let Err(error) = written {
        let _ = fs::remove_file(&temporary);
        return Err(error);
    }

    // A bare filename has an empty parent. Its directory entry also needs syncing.
    #[cfg(unix)]
    {
        let directory = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        File::open(directory)?.sync_all()?;
    }
    Ok(())
}

/// Why a checkpoint could not be read or resumed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckpointError {
    /// The file could not be read.
    Io(String),
    /// Not a valid checkpoint: torn, corrupted, or structurally inconsistent.
    Malformed {
        /// What was wrong.
        reason: &'static str,
    },
    /// Written by another format version.
    Version {
        /// The version in the file.
        found: u32,
        /// The version this build reads.
        expected: u32,
    },
    /// Written for another computation, or by another build.
    Mismatch {
        /// Which part of the identity differs.
        what: &'static str,
        /// This call's value.
        expected: String,
        /// The checkpoint's value.
        found: String,
    },
    /// The options select a stage that keeps state a checkpoint does not record.
    Unsupported {
        /// Which option.
        reason: &'static str,
    },
}

impl fmt::Display for CheckpointError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(error) => write!(f, "cannot read the checkpoint: {error}"),
            Self::Malformed { reason } => write!(f, "malformed checkpoint: {reason}"),
            Self::Version { found, expected } => write!(
                f,
                "checkpoint format version {found}, this build reads version {expected}"
            ),
            Self::Mismatch {
                what,
                expected,
                found,
            } => write!(
                f,
                "checkpoint belongs to another computation: {what} is {found}, expected {expected}"
            ),
            Self::Unsupported { reason } => write!(f, "not resumable: {reason}"),
        }
    }
}

impl std::error::Error for CheckpointError {}

/// How a resumable run ended without a basis.
#[derive(Clone, Debug)]
pub enum ResumableError<const N: usize, F: FiniteField> {
    /// Stopped on a limit with resumable state: pass the checkpoint back to continue.
    Stopped {
        /// The limit that stopped the run.
        error: F4Error,
        /// The state to resume from.
        checkpoint: Box<F4Checkpoint<N, F>>,
    },
    /// Failed with nothing to resume, such as a failed certificate or invalid options.
    Failed(F4Error),
    /// The checkpoint passed in was refused.
    Resume(CheckpointError),
    /// [`f4_checkpointed`] could not write a checkpoint, so it stopped rather than run unprotected.
    Write {
        /// The I/O error.
        error: String,
        /// The state it was writing, which resumes like any other.
        checkpoint: Box<F4Checkpoint<N, F>>,
    },
}

/// When and where [`f4_checkpointed`] writes its checkpoint.
///
/// A write is due before a batch is reduced, once at least one batch has been reduced since the
/// last write and either `every` has elapsed since it or `every_batches` batches have been reduced
/// since it. With both `None`, only a stop writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointSchedule {
    /// The checkpoint file, replaced atomically on each write.
    pub path: PathBuf,
    /// Write once this much time has passed since the last write, or since the call began.
    pub every: Option<Duration>,
    /// Write once this many batches have been reduced since the last write.
    pub every_batches: Option<usize>,
}

impl CheckpointSchedule {
    /// The default interval: five minutes, so that a write of the largest checkpoints measured
    /// costs well under 2% of the run (`docs/research/f4-checkpoint-resume.md` §3).
    pub const DEFAULT_INTERVAL: Duration = Duration::from_secs(300);

    /// Every [`Self::DEFAULT_INTERVAL`] to `path`, with no batch-count trigger.
    pub fn new(path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            every: Some(Self::DEFAULT_INTERVAL),
            every_batches: None,
        }
    }
}

/// [`f4_resumable`] with its checkpoint on disk, so a run killed at any moment resumes.
///
/// If `schedule.path` holds a checkpoint, the run resumes from it, and a file that is not a
/// checkpoint of this computation is refused with [`ResumableError::Resume`] and left in place.
/// During the run the checkpoint is rewritten atomically on the schedule, and at a stop on a limit
/// it is written before [`ResumableError::Stopped`] is returned. Calling again with the same
/// arguments therefore continues from the last write, whether the previous process stopped on a
/// limit or was killed; a kill loses at most the work since that write. A run that finishes
/// removes the file. A write that fails stops the run with [`ResumableError::Write`].
///
/// The resumed basis is the uninterrupted run's, element for element, for the reasons given on
/// [`f4_resumable`]; periodic writes are taken between batches, so they do not change the
/// trajectory either. Each write holds a second copy of the basis while it is serialized.
pub fn f4_checkpointed<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    schedule: &CheckpointSchedule,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, ResumableError<N, F>>,
    F4Statistics,
) {
    checkpointed_observed(
        generators,
        order,
        options,
        schedule,
        &mut super::observer::Ignore,
    )
}

/// [`f4_checkpointed`] under an observer, which the tests use to look at the file between batches.
pub(crate) fn checkpointed_observed<
    const N: usize,
    F: FiniteField,
    O: super::observer::BatchObserver<N, F>,
>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    schedule: &CheckpointSchedule,
    observer: &mut O,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, ResumableError<N, F>>,
    F4Statistics,
) {
    let statistics = super::new_statistics::<F>();
    if let Some(reason) = unsupported(options) {
        let refusal = CheckpointError::Unsupported { reason };
        return (Err(ResumableError::Resume(refusal)), statistics);
    }
    let resume = if schedule.path.exists() {
        match F4Checkpoint::read(&schedule.path) {
            Ok(checkpoint) => Some(checkpoint),
            Err(error) => return (Err(ResumableError::Resume(error)), statistics),
        }
    } else {
        None
    };
    let periodic = Periodic {
        schedule,
        batches: resume
            .as_ref()
            .map_or(0, |checkpoint| checkpoint.counters.batches),
        at: Instant::now(),
        failure: None,
    };
    let (result, statistics) = run(
        generators,
        order,
        options,
        resume.as_ref(),
        Some(periodic),
        observer,
    );
    let result = match result {
        Ok(basis) => {
            // The computation is done, and a stale file would only be resumed to the same answer.
            let _ = fs::remove_file(&schedule.path);
            Ok(basis)
        }
        Err(ResumableError::Stopped { error, checkpoint }) => {
            match checkpoint.write_atomic(&schedule.path) {
                Ok(()) => Err(ResumableError::Stopped { error, checkpoint }),
                Err(io) => Err(ResumableError::Write {
                    error: io.to_string(),
                    checkpoint,
                }),
            }
        }
        Err(other) => Err(other),
    };
    (result, statistics)
}

/// As [`f4_reported`](super::f4_reported) for conventional F4, resumable after a limit stops it.
///
/// With `resume` set, the run continues from that checkpoint instead of from the generators, which
/// must be the ones it was taken from. A stop on a batch, time, matrix or basis-size limit returns
/// [`ResumableError::Stopped`] with a new checkpoint; resuming it, under limits that let the run
/// finish, returns exactly the basis an uninterrupted run returns. The batch limit counts from the
/// start of the whole computation, not of the call.
///
/// Conventional F4 whatever [`F4Reduction::graded_engine`] says. Options whose stages keep state
/// the checkpoint does not record — Hilbert-driven selection, the count route and Monte Carlo zero
/// skipping — are refused with [`CheckpointError::Unsupported`].
///
/// ```
/// use zeebra::{fields::Zp2147483647, grobner::{f4, f4_resumable, F4Limits, F4Options, ResumableError},
///     MonomialOrder, MultivariatePolynomial};
///
/// let names = ["x", "y", "z"];
/// let system: Vec<MultivariatePolynomial<3, Zp2147483647>> =
///     ["x^2 + y*z - 1", "y^2 + x*z - 2", "z^2 + x*y - 3"]
///         .iter().map(|s| MultivariatePolynomial::parse(s, names).unwrap()).collect();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let short = F4Options::default().configured(|options| {
///     options.limits = F4Limits { max_batches: Some(1), ..F4Limits::default() };
/// });
/// let Err(ResumableError::Stopped { checkpoint, .. }) = f4_resumable(&system, order, &short, None).0
/// else { panic!("one batch does not finish this system") };
/// let resumed = f4_resumable(&system, order, &F4Options::default(), Some(&checkpoint)).0;
/// assert_eq!(resumed.unwrap(), f4(&system, order).unwrap());
/// ```
///
/// [`F4Reduction::graded_engine`]: crate::grobner::F4Reduction::graded_engine
pub fn f4_resumable<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    resume: Option<&F4Checkpoint<N, F>>,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, ResumableError<N, F>>,
    F4Statistics,
) {
    run(
        generators,
        order,
        options,
        resume,
        None,
        &mut super::observer::Ignore,
    )
}

/// The resumable run, with periodic writes when `periodic` is `Some`.
fn run<const N: usize, F: FiniteField, O: super::observer::BatchObserver<N, F>>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &F4Options,
    resume: Option<&F4Checkpoint<N, F>>,
    periodic: Option<Periodic<'_>>,
    observer: &mut O,
) -> (
    Result<Vec<MultivariatePolynomial<N, F>>, ResumableError<N, F>>,
    F4Statistics,
) {
    let mut statistics = super::new_statistics::<F>();
    if let Some(reason) = unsupported(options) {
        return (
            Err(ResumableError::Resume(CheckpointError::Unsupported {
                reason,
            })),
            statistics,
        );
    }
    let identity = CheckpointIdentity::of(generators, order, options);
    if let Some(checkpoint) = resume {
        let normalized = super::normalized_generators(generators, order);
        if let Err(error) = checkpoint.validate(&identity, &normalized, order) {
            return (Err(ResumableError::Resume(error)), statistics);
        }
    }
    let mut session = Session {
        identity,
        resume,
        captured: None,
        periodic,
    };
    let result = super::f4_run(
        generators,
        order,
        options,
        observer,
        &mut statistics,
        Some(&mut session),
    );
    let failure = session
        .periodic
        .as_mut()
        .and_then(|periodic| periodic.failure.take());
    let result = match (result, failure) {
        (Ok(basis), _) => Ok(basis),
        (Err(_), Some(error)) => Err(ResumableError::Write {
            error,
            checkpoint: Box::new(
                session
                    .captured
                    .take()
                    .expect("a failed write keeps the checkpoint it was writing"),
            ),
        }),
        (Err(error), None) => match session.captured.take() {
            Some(checkpoint) => Err(ResumableError::Stopped {
                error,
                checkpoint: Box::new(checkpoint),
            }),
            None => Err(ResumableError::Failed(error)),
        },
    };
    (result, statistics)
}

/// The option that makes a run non-resumable, if any.
fn unsupported(options: &F4Options) -> Option<&'static str> {
    if options.verification.monte_carlo.is_some() {
        Some("Monte Carlo zero skipping derives per-batch seeds the checkpoint does not record")
    } else if options.pairs.hilbert.is_active() {
        Some("Hilbert-driven selection and the count route keep state the checkpoint does not record")
    } else {
        None
    }
}

/// What [`f4_resumable`] threads through the main loop.
pub(crate) struct Session<'a, const N: usize, F: FiniteField> {
    pub(crate) identity: CheckpointIdentity,
    pub(crate) resume: Option<&'a F4Checkpoint<N, F>>,
    pub(crate) captured: Option<F4Checkpoint<N, F>>,
    /// [`f4_checkpointed`]'s schedule and its progress through it; `None` for [`f4_resumable`].
    periodic: Option<Periodic<'a>>,
}

/// Where a scheduled run is in its schedule.
struct Periodic<'a> {
    schedule: &'a CheckpointSchedule,
    /// [`F4Work::batches`](crate::grobner::F4Work::batches) at the last write, or at the start of the call.
    batches: usize,
    /// When the last write finished, or when the call began.
    at: Instant,
    /// The error of a write that failed, which stopped the run.
    failure: Option<String>,
}

impl<const N: usize, F: FiniteField> Session<'_, N, F> {
    /// Whether a periodic write is due before the next batch, with `batches` reduced so far.
    pub(crate) fn write_due(&self, batches: usize) -> bool {
        let Some(periodic) = &self.periodic else {
            return false;
        };
        let since = batches.saturating_sub(periodic.batches);
        since > 0
            && (periodic
                .schedule
                .every_batches
                .is_some_and(|every| since >= every)
                || periodic
                    .schedule
                    .every
                    .is_some_and(|every| periodic.at.elapsed() >= every))
    }

    /// Write the checkpoint just captured. On failure it is kept, the error recorded, and `false`
    /// returned, so the caller stops the run.
    pub(crate) fn write_captured(&mut self, batches: usize) -> bool {
        let (Some(periodic), Some(checkpoint)) = (self.periodic.as_mut(), self.captured.as_ref())
        else {
            return true;
        };
        match checkpoint.write_atomic(&periodic.schedule.path) {
            Ok(()) => {
                periodic.batches = batches;
                periodic.at = Instant::now();
                // Not a stop: dropped, so a later failure with nothing to resume stays `Failed`.
                self.captured = None;
                true
            }
            Err(error) => {
                periodic.failure = Some(error.to_string());
                false
            }
        }
    }

    /// Record the state at a stop.
    pub(crate) fn capture(
        &mut self,
        basis: Vec<MultivariatePolynomial<N, F>>,
        pending: Vec<(usize, usize)>,
        handled: Vec<(usize, usize)>,
        track_handled: bool,
        counters: CarriedCounters,
    ) {
        self.captured = Some(F4Checkpoint {
            identity: self.identity.clone(),
            basis,
            pending,
            handled,
            track_handled,
            counters,
        });
    }
}

/// Terms in descending derived-`Ord` order, which is fixed for a ring and needs no monomial order.
fn sorted_terms<const N: usize, F: FiniteField>(
    polynomial: &MultivariatePolynomial<N, F>,
) -> Vec<(Monomial<N>, F)> {
    let mut terms: Vec<(Monomial<N>, F)> = polynomial
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, *coefficient))
        .collect();
    terms.sort_unstable_by_key(|term| std::cmp::Reverse(term.0));
    terms
}

pub(crate) fn input_digest<const N: usize, F: FiniteField>(
    generators: &[MultivariatePolynomial<N, F>],
) -> [u8; 32] {
    let mut hasher = Sha256::new();
    let mut buffer = Vec::new();
    put_u64(&mut buffer, generators.len() as u64);
    for generator in generators {
        let terms = sorted_terms(generator);
        put_u64(&mut buffer, terms.len() as u64);
        for (monomial, coefficient) in terms {
            for &exponent in &monomial.exponents {
                put_u32(&mut buffer, exponent);
            }
            put_str(&mut buffer, &coefficient.to_string());
        }
        hasher.update(&buffer);
        buffer.clear();
    }
    hasher.update(&buffer);
    hasher.finalize()
}

pub(crate) fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

pub(crate) fn malformed(reason: &'static str) -> CheckpointError {
    CheckpointError::Malformed { reason }
}

pub(crate) fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

pub(crate) fn put_str(out: &mut Vec<u8>, text: &str) {
    put_u64(out, text.len() as u64);
    out.extend_from_slice(text.as_bytes());
}

/// A bounds-checked cursor: every read past the end is [`CheckpointError::Malformed`].
pub(crate) struct Reader<'a> {
    pub(crate) bytes: &'a [u8],
    pub(crate) at: usize,
}

impl<'a> Reader<'a> {
    pub(crate) fn take(&mut self, length: usize) -> Result<&'a [u8], CheckpointError> {
        let end = self
            .at
            .checked_add(length)
            .filter(|&end| end <= self.bytes.len())
            .ok_or_else(|| malformed("truncated"))?;
        let slice = &self.bytes[self.at..end];
        self.at = end;
        Ok(slice)
    }

    pub(crate) fn u32(&mut self) -> Result<u32, CheckpointError> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("four bytes"),
        ))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, CheckpointError> {
        Ok(u64::from_le_bytes(
            self.take(8)?.try_into().expect("eight bytes"),
        ))
    }

    pub(crate) fn usize(&mut self) -> Result<usize, CheckpointError> {
        usize::try_from(self.u64()?).map_err(|_| malformed("a count does not fit in usize"))
    }

    /// A length prefix, checked against the bytes left so a corrupt count cannot allocate.
    pub(crate) fn count(&mut self, minimum_item_bytes: usize) -> Result<usize, CheckpointError> {
        let count = self.usize()?;
        if count.saturating_mul(minimum_item_bytes.max(1)) > self.bytes.len() - self.at {
            return Err(malformed("a count exceeds the bytes left"));
        }
        Ok(count)
    }

    pub(crate) fn string(&mut self) -> Result<String, CheckpointError> {
        let length = self.count(1)?;
        String::from_utf8(self.take(length)?.to_vec()).map_err(|_| malformed("text is not UTF-8"))
    }
}

#[cfg(test)]
#[path = "checkpoint_tests.rs"]
mod tests;
