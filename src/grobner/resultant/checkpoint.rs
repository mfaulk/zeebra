//! Checkpoints of the resultant route's completed sample determinants (#1228, stage 4).
//!
//! The state is a prefix: `det Syl(f, g)` at the abscissae `0, 1, …, k − 1`. Each value is a
//! function of the input and its abscissa alone, so a resumed run computes the missing ones and
//! interpolates the same sequence.

use std::{
    fs, io,
    path::Path,
    time::{Duration, Instant},
};

use super::{
    agrees_off_domain, consecutive_abscissae, sample_determinants, sylvester_setup, DegreeSource,
    ResultantError, ResultantOptions, ResultantRoute, ResultantStages,
};
use crate::{
    grobner::{
        f4::checkpoint::{malformed, write_bytes_atomic, CheckpointError},
        step_checkpoint::{
            begin, elements, finish, open, put_elements, read_existing, seal, Pace,
            StepCheckpointIdentity, StepCheckpointSchedule,
        },
    },
    poly::{lagrange_interpolate, UnivariatePolynomial},
    FiniteField, MultivariatePolynomial,
};

const MAGIC: &[u8; 8] = b"ZBRSCKPT";

/// The sample determinants a resultant run has completed.
#[derive(Clone, Debug, PartialEq)]
pub struct ResultantCheckpoint<F: FiniteField> {
    identity: StepCheckpointIdentity,
    /// `det Syl(f, g)` at `0, 1, 2, …`.
    values: Vec<F>,
}

impl<F: FiniteField> ResultantCheckpoint<F> {
    /// What this checkpoint belongs to.
    pub fn identity(&self) -> &StepCheckpointIdentity {
        &self.identity
    }

    /// Determinants held.
    pub fn samples(&self) -> usize {
        self.values.len()
    }

    /// The checkpoint in the versioned binary format, SHA-256 last.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = begin(MAGIC, &self.identity);
        put_elements(&mut out, &self.values);
        seal(out)
    }

    /// Read a checkpoint written by [`Self::to_bytes`] over this field.
    ///
    /// Whether it belongs to a given resultant is decided when it is resumed.
    ///
    /// # Errors
    /// [`CheckpointError::Malformed`], [`CheckpointError::Version`] or
    /// [`CheckpointError::Mismatch`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CheckpointError> {
        let (identity, mut reader) = open::<2, F>(MAGIC, bytes)?;
        let values = elements(&mut reader)?;
        finish(&reader)?;
        Ok(Self { identity, values })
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

/// How [`bivariate_resultant_checkpointed`] ended without a resultant.
#[derive(Clone, Debug)]
pub enum ResultantResumableError<F: FiniteField> {
    /// The resultant cannot be formed.
    Failed(ResultantError),
    /// The checkpoint file was refused, and left in place.
    Resume(CheckpointError),
    /// A checkpoint could not be written, so the run stopped.
    Write {
        /// The I/O error.
        error: String,
        /// The state it was writing. Written elsewhere, it resumes like any other.
        checkpoint: Box<ResultantCheckpoint<F>>,
    },
}

impl<F: FiniteField> From<ResultantError> for ResultantResumableError<F> {
    fn from(error: ResultantError) -> Self {
        Self::Failed(error)
    }
}

/// `Res_{x_eliminate}(f, g)` with its completed sample determinants kept in a file, so a run killed
/// while sampling resumes.
///
/// With `predicted_degree` set this is
/// [`bivariate_resultant_predicted`](super::bivariate_resultant_predicted), off-domain validation
/// and proven-bound fallback included, and otherwise
/// [`bivariate_resultant_reference_with`](super::bivariate_resultant_reference_with). The
/// polynomial is theirs, coefficient for coefficient. A falsified prediction's samples are the
/// first of the proven route's, so the fallback keeps them.
///
/// If `schedule.path` holds a checkpoint of this resultant the call resumes from it, and any other
/// file is refused with [`ResultantResumableError::Resume`] and left in place. The file is
/// rewritten atomically on the schedule, where a step is one determinant, and a run that finishes
/// removes it. The kernel may not change between calls. The concurrency, the number of off-domain
/// checks and the predicted degree may, because no stored determinant depends on them.
///
/// The samples are taken in chunks that double until one lasts over a quarter of `schedule.every`,
/// so a kill loses at most about one and a half intervals, or one chunk of `concurrency` samples if
/// that is longer. The returned [`ResultantStages`]' durations cover this call only.
///
/// The subgroup route, [`bivariate_resultant_ntt`](super::bivariate_resultant_ntt), has no
/// checkpoints.
///
/// # Errors
/// [`ResultantResumableError`].
pub fn bivariate_resultant_checkpointed<F: FiniteField + Send + Sync>(
    f: &MultivariatePolynomial<2, F>,
    g: &MultivariatePolynomial<2, F>,
    eliminate: usize,
    predicted_degree: Option<usize>,
    options: ResultantOptions,
    schedule: &StepCheckpointSchedule,
) -> Result<(UnivariatePolynomial<F>, ResultantStages), ResultantResumableError<F>> {
    let parse = |bytes: Vec<u8>| ResultantCheckpoint::from_bytes(&bytes);
    let resume = read_existing(&schedule.path)
        .and_then(|bytes| bytes.map(parse).transpose())
        .map_err(ResultantResumableError::Resume)?;
    let finished = run(
        (f, g, eliminate),
        predicted_degree,
        options,
        resume,
        schedule,
        &mut |checkpoint| checkpoint.write_atomic(&schedule.path),
    )?;
    let _ = fs::remove_file(&schedule.path);
    Ok(finished)
}

/// Where a scheduled checkpoint goes: the file, or a test's recorder.
type Sink<'a, F> = &'a mut dyn FnMut(&ResultantCheckpoint<F>) -> io::Result<()>;

fn run<F: FiniteField + Send + Sync>(
    (f, g, eliminate): (
        &MultivariatePolynomial<2, F>,
        &MultivariatePolynomial<2, F>,
        usize,
    ),
    predicted_degree: Option<usize>,
    options: ResultantOptions,
    resume: Option<ResultantCheckpoint<F>>,
    schedule: &StepCheckpointSchedule,
    write: Sink<'_, F>,
) -> Result<(UnivariatePolynomial<F>, ResultantStages), ResultantResumableError<F>> {
    let (fc, gc, degree_bound) = sylvester_setup(f, g, eliminate)?;
    let identity = StepCheckpointIdentity::of(
        &[f.clone(), g.clone()],
        format!("eliminate={eliminate} kernel={}", options.kernel),
    );
    let checkpoint = match resume {
        Some(checkpoint) => {
            identity
                .accept(&checkpoint.identity)
                .map_err(ResultantResumableError::Resume)?;
            if checkpoint.values.len() > degree_bound + 1 {
                return Err(ResultantResumableError::Resume(malformed(
                    "more determinants than the resultant's degree bound needs",
                )));
            }
            checkpoint
        }
        None => ResultantCheckpoint {
            identity,
            values: Vec::new(),
        },
    };
    let mut sampler = Sampler {
        fc: &fc,
        gc: &gc,
        options,
        pace: Pace::new(schedule, checkpoint.values.len()),
        chunk: options.concurrency.max(1),
        checkpoint,
        write,
    };
    let mut stages = ResultantStages {
        route: ResultantRoute::Lagrange { points: 0 },
        degree_bound,
        matrix_order: fc.len() + gc.len() - 2,
        samples: 0,
        concurrency: options.concurrency,
        sampling: Duration::ZERO,
        interpolation: Duration::ZERO,
        degree_source: DegreeSource::Proven,
        off_domain_checks: 0,
        validation: Duration::ZERO,
    };

    if let Some(degree) = predicted_degree.filter(|&degree| degree < degree_bound) {
        let candidate = sampler.recover(degree + 1, &mut stages)?;
        let at = Instant::now();
        let held = agrees_off_domain(
            &fc,
            &gc,
            &candidate,
            degree + 1,
            options.off_domain_checks,
            options.concurrency,
        )?;
        stages.validation = at.elapsed();
        stages.off_domain_checks = options.off_domain_checks;
        if held {
            stages.degree_source = DegreeSource::PredictionHeld { degree };
            return Ok((candidate, stages));
        }
        stages.degree_source = DegreeSource::PredictionFalsified { degree };
        stages.validation += stages.sampling + stages.interpolation;
    }
    let resultant = sampler.recover(degree_bound + 1, &mut stages)?;
    Ok((resultant, stages))
}

/// The growing prefix of determinants and when it is written.
struct Sampler<'a, F: FiniteField> {
    fc: &'a [UnivariatePolynomial<F>],
    gc: &'a [UnivariatePolynomial<F>],
    options: ResultantOptions,
    pace: Pace,
    /// Samples between two looks at the clock.
    chunk: usize,
    checkpoint: ResultantCheckpoint<F>,
    write: Sink<'a, F>,
}

impl<F: FiniteField + Send + Sync> Sampler<'_, F> {
    /// The polynomial of degree below `points` through the first `points` determinants.
    fn recover(
        &mut self,
        points: usize,
        stages: &mut ResultantStages,
    ) -> Result<UnivariatePolynomial<F>, ResultantResumableError<F>> {
        let abscissae = consecutive_abscissae::<F>(points)?;
        let at = Instant::now();
        while self.checkpoint.values.len() < points {
            self.extend(&abscissae)?;
        }
        stages.sampling = at.elapsed();
        stages.samples = points;
        stages.route = ResultantRoute::Lagrange { points };

        let at = Instant::now();
        let values = self.checkpoint.values[..points].iter().copied();
        let resultant = lagrange_interpolate(abscissae.into_iter().zip(values).collect::<Vec<_>>());
        stages.interpolation = at.elapsed();
        Ok(resultant)
    }

    /// One chunk more of `abscissae`, and the write that falls due after it.
    ///
    /// A chunk doubles rather than staying short because each one rebuilds the difference tables
    /// that make specialization cheap, and those need a run longer than the input's degree.
    fn extend(&mut self, abscissae: &[F]) -> Result<(), ResultantResumableError<F>> {
        let done = self.checkpoint.values.len();
        let mut length = abscissae.len() - done;
        if self.pace.every.is_some() {
            length = length.min(self.chunk);
        }
        if let Some(every) = self.pace.every_steps {
            length = length.min(every.saturating_sub(self.pace.since(done)).max(1));
        }
        let started = Instant::now();
        self.checkpoint.values.extend(sample_determinants(
            self.fc,
            self.gc,
            &abscissae[done..done + length],
            self.options.concurrency,
            self.options.kernel,
        ));
        let short = |every| started.elapsed() <= every / 4;
        if length == self.chunk && self.pace.every.is_some_and(short) {
            self.chunk = self.chunk.saturating_mul(2);
        }
        let done = done + length;
        if self.pace.due(done) {
            if let Err(error) = (self.write)(&self.checkpoint) {
                return Err(ResultantResumableError::Write {
                    error: error.to_string(),
                    checkpoint: Box::new(self.checkpoint.clone()),
                });
            }
            self.pace.wrote(done);
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "checkpoint_tests.rs"]
mod tests;
