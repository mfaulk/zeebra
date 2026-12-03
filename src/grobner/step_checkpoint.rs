//! What the step-counted checkpoints share (#1228): the resultant route's determinants and the
//! Wiedemann conversion's Krylov products. The format follows `f4::checkpoint`'s.

use std::{
    io,
    path::{Path, PathBuf},
    time::{Duration, Instant},
};

use crate::{
    grobner::f4::checkpoint::{
        hex, input_digest, malformed, put_str, put_u32, put_u64, CheckpointError,
        CheckpointSchedule, Reader, BUILD_COMMIT,
    },
    util::Sha256,
    FiniteField, MultivariatePolynomial,
};

/// The format version of a resultant or Wiedemann checkpoint file.
pub const STEP_CHECKPOINT_FORMAT_VERSION: u32 = 1;

/// When and where a step-counted run writes its checkpoint.
///
/// A step is one Sylvester determinant on the resultant route and one operator product in a
/// Wiedemann conversion. A write is due once at least one step has been done since the last write
/// and either `every` has elapsed or `every_steps` steps have been done since it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCheckpointSchedule {
    /// The checkpoint file, replaced atomically on each write.
    pub path: PathBuf,
    /// Write once this much time has passed since the last write, or since the call began.
    pub every: Option<Duration>,
    /// Write once this many steps have been done since the last write.
    pub every_steps: Option<usize>,
}

impl StepCheckpointSchedule {
    /// Every [`CheckpointSchedule::DEFAULT_INTERVAL`] to `path`, with no step-count trigger.
    pub fn new(path: impl Into<PathBuf>) -> Self {
        Self {
            path: path.into(),
            every: Some(CheckpointSchedule::DEFAULT_INTERVAL),
            every_steps: None,
        }
    }
}

/// Where a run is in its [`StepCheckpointSchedule`].
pub(crate) struct Pace {
    pub(crate) every: Option<Duration>,
    pub(crate) every_steps: Option<usize>,
    steps: usize,
    at: Instant,
}

impl Pace {
    /// A run that starts with `steps` steps already done.
    pub(crate) fn new(schedule: &StepCheckpointSchedule, steps: usize) -> Self {
        Self {
            every: schedule.every,
            every_steps: schedule.every_steps,
            steps,
            at: Instant::now(),
        }
    }

    /// Steps done since the last write, with `steps` done in all.
    pub(crate) fn since(&self, steps: usize) -> usize {
        steps.saturating_sub(self.steps)
    }

    pub(crate) fn due(&self, steps: usize) -> bool {
        let since = self.since(steps);
        since > 0
            && (self.every_steps.is_some_and(|every| since >= every)
                || self.every.is_some_and(|every| self.at.elapsed() >= every))
    }

    pub(crate) fn wrote(&mut self, steps: usize) {
        self.steps = steps;
        self.at = Instant::now();
    }
}

/// What a resultant or Wiedemann checkpoint belongs to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepCheckpointIdentity {
    /// `CARGO_PKG_VERSION` of the writer.
    pub crate_version: String,
    /// The writer's commit when it was built with `ZEEBRA_GIT_COMMIT`, otherwise empty.
    pub commit: String,
    /// The coefficient field: its Rust type name and its `-1`, which is what tells two moduli of
    /// [`RuntimePrimeField`](crate::fields::RuntimePrimeField) apart.
    pub field: String,
    /// The number of variables.
    pub variables: u32,
    /// The options that fix the computation's trajectory.
    pub configuration: String,
    /// SHA-256 over the input polynomials as given.
    pub input_digest: [u8; 32],
}

impl StepCheckpointIdentity {
    pub(crate) fn of<const N: usize, F: FiniteField>(
        input: &[MultivariatePolynomial<N, F>],
        configuration: String,
    ) -> Self {
        Self {
            crate_version: env!("CARGO_PKG_VERSION").to_string(),
            commit: BUILD_COMMIT.unwrap_or("").to_string(),
            field: field_identity::<F>(),
            variables: N as u32,
            configuration,
            input_digest: input_digest(input),
        }
    }

    /// Refuse `found` unless it belongs to the computation `self` describes.
    pub(crate) fn accept(&self, found: &Self) -> Result<(), CheckpointError> {
        let differs = |what, expected: &str, found: &str| {
            if expected == found {
                Ok(())
            } else {
                Err(mismatch(what, expected, found))
            }
        };
        differs("crate version", &self.crate_version, &found.crate_version)?;
        // An unstamped build cannot know its own commit, so only two stamped ones are compared.
        if !self.commit.is_empty() && !found.commit.is_empty() {
            differs("commit", &self.commit, &found.commit)?;
        }
        differs("field", &self.field, &found.field)?;
        differs(
            "variables",
            &self.variables.to_string(),
            &found.variables.to_string(),
        )?;
        differs("configuration", &self.configuration, &found.configuration)?;
        differs(
            "input digest",
            &hex(&self.input_digest),
            &hex(&found.input_digest),
        )
    }
}

fn field_identity<F: FiniteField>() -> String {
    format!("{} (-1 = {})", std::any::type_name::<F>(), -F::one())
}

fn mismatch(what: &'static str, expected: &str, found: &str) -> CheckpointError {
    CheckpointError::Mismatch {
        what,
        expected: expected.to_string(),
        found: found.to_string(),
    }
}

/// Magic, format version and identity: the head of every step-counted checkpoint.
pub(crate) fn begin(magic: &[u8; 8], identity: &StepCheckpointIdentity) -> Vec<u8> {
    let mut out = magic.to_vec();
    put_u32(&mut out, STEP_CHECKPOINT_FORMAT_VERSION);
    for text in [
        &identity.crate_version,
        &identity.commit,
        &identity.field,
        &identity.configuration,
    ] {
        put_str(&mut out, text);
    }
    put_u32(&mut out, identity.variables);
    out.extend_from_slice(&identity.input_digest);
    out
}

/// Append SHA-256 over everything before it.
pub(crate) fn seal(mut out: Vec<u8>) -> Vec<u8> {
    let mut hasher = Sha256::new();
    hasher.update(&out);
    out.extend_from_slice(&hasher.finalize());
    out
}

/// Check magic, version, checksum, field and variable count, and return the identity with a reader
/// at the body. The field is checked here, before any element is parsed in the wrong one.
pub(crate) fn open<'a, const N: usize, F: FiniteField>(
    magic: &[u8; 8],
    bytes: &'a [u8],
) -> Result<(StepCheckpointIdentity, Reader<'a>), CheckpointError> {
    if bytes.len() < magic.len() + 4 + 32 || &bytes[..magic.len()] != magic {
        return Err(malformed("not a checkpoint of this kind"));
    }
    let (body, checksum) = bytes.split_at(bytes.len() - 32);
    let mut reader = Reader {
        bytes: body,
        at: magic.len(),
    };
    let version = reader.u32()?;
    if version != STEP_CHECKPOINT_FORMAT_VERSION {
        return Err(CheckpointError::Version {
            found: version,
            expected: STEP_CHECKPOINT_FORMAT_VERSION,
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
    let configuration = reader.string()?;
    let variables = reader.u32()?;
    let mut input_digest = [0u8; 32];
    input_digest.copy_from_slice(reader.take(32)?);
    let here = field_identity::<F>();
    if field != here {
        return Err(mismatch("field", &here, &field));
    }
    if variables as usize != N {
        return Err(mismatch(
            "variables",
            &N.to_string(),
            &variables.to_string(),
        ));
    }
    let identity = StepCheckpointIdentity {
        crate_version,
        commit,
        field,
        variables,
        configuration,
        input_digest,
    };
    Ok((identity, reader))
}

pub(crate) fn finish(reader: &Reader<'_>) -> Result<(), CheckpointError> {
    if reader.at == reader.bytes.len() {
        Ok(())
    } else {
        Err(malformed("trailing bytes after the checkpoint"))
    }
}

/// Length-prefixed elements as their `Display` text, which `FiniteField::from_str` reads back.
pub(crate) fn put_elements<F: FiniteField>(out: &mut Vec<u8>, elements: &[F]) {
    put_u64(out, elements.len() as u64);
    for element in elements {
        put_str(out, &element.to_string());
    }
}

pub(crate) fn elements<F: FiniteField>(reader: &mut Reader<'_>) -> Result<Vec<F>, CheckpointError> {
    let count = reader.count(8)?;
    (0..count)
        .map(|_| F::from_str(&reader.string()?).map_err(|_| malformed("an element does not parse")))
        .collect()
}

/// The file's bytes, or `None` if there is no file. Any other failure to read it is an error, so an
/// unreadable checkpoint is never replaced by a run that starts over.
pub(crate) fn read_existing(path: &Path) -> Result<Option<Vec<u8>>, CheckpointError> {
    match std::fs::read(path) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
        Err(error) => Err(CheckpointError::Io(error.to_string())),
    }
}

/// Feed `read` the ways a file can be wrong, starting from a good one: cut at every length, a byte
/// flipped at every offset, another version, another kind, and an overlong body.
#[cfg(test)]
pub(crate) fn assert_bad_files_are_refused<T: std::fmt::Debug>(
    good: &[u8],
    read: impl Fn(&[u8]) -> Result<T, CheckpointError>,
) {
    let is_malformed = |bytes: &[u8]| matches!(read(bytes), Err(CheckpointError::Malformed { .. }));
    read(good).unwrap();
    for length in 0..good.len() {
        assert!(is_malformed(&good[..length]), "cut to {length} bytes");
    }
    for at in 0..good.len() {
        let mut bytes = good.to_vec();
        bytes[at] ^= 0x10;
        if (8..12).contains(&at) {
            let refused = matches!(read(&bytes), Err(CheckpointError::Version { .. }));
            assert!(refused, "version byte {at}");
        } else {
            assert!(is_malformed(&bytes), "byte {at} flipped");
        }
    }
    // A valid checksum does not excuse a body that is too long, or too short.
    let body = &good[..good.len() - 32];
    assert!(is_malformed(&seal([body, b"x"].concat())));
    assert!(is_malformed(&seal(body[..body.len() - 1].to_vec())));
}

/// A fresh directory for one test's files.
#[cfg(test)]
pub(crate) fn scratch(name: &str) -> PathBuf {
    let directory =
        std::env::temp_dir().join(format!("zeebra-step-ckpt-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&directory);
    std::fs::create_dir_all(&directory).unwrap();
    directory
}

/// Run `test` of this binary in a child with `variable` set to `path`, and SIGKILL it once `ready`.
#[cfg(test)]
pub(crate) fn kill_child_once(test: &str, variable: &str, path: &Path, ready: impl Fn() -> bool) {
    use std::process::{Command, Stdio};
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([test, "--exact", "--test-threads=1"])
        .env(variable, path)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(120);
    while !ready() {
        assert!(child.try_wait().unwrap().is_none(), "the child ended early");
        assert!(Instant::now() < deadline, "no checkpoint to kill at");
        std::thread::sleep(Duration::from_millis(2));
    }
    child.kill().unwrap();
    let status = child.wait().unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(status.signal(), Some(9), "killed by SIGKILL");
    }
    assert!(!status.success());
}

#[cfg(test)]
mod tests {
    use super::{field_identity, Pace, StepCheckpointIdentity, StepCheckpointSchedule};
    use crate::{
        fields::{Zp13, Zp2147483647},
        grobner::f4::checkpoint::CheckpointError,
        MultivariatePolynomial,
    };
    use std::time::Duration;

    // The type name alone does not identify a field whose modulus is set at run time.
    #[test]
    fn test_the_field_identity_names_the_modulus() {
        assert!(field_identity::<Zp13>().ends_with("(-1 = 12)"));
        assert!(field_identity::<Zp2147483647>().ends_with("(-1 = 2147483646)"));
    }

    #[test]
    fn test_every_identity_field_is_compared() {
        let input = [MultivariatePolynomial::<2, Zp13>::parse("x + y", ["x", "y"]).unwrap()];
        let mut here = StepCheckpointIdentity::of(&input, "a".to_string());
        here.commit = "1".to_string();
        assert_eq!(here.accept(&here), Ok(()));
        type Edit = fn(&mut StepCheckpointIdentity);
        let edits: [(&str, Edit); 6] = [
            ("crate version", |i| i.crate_version.push('x')),
            ("commit", |i| i.commit.push('x')),
            ("field", |i| i.field.push('x')),
            ("variables", |i| i.variables += 1),
            ("configuration", |i| i.configuration.push('x')),
            ("input digest", |i| i.input_digest[0] ^= 1),
        ];
        for (name, edit) in edits {
            let mut other = here.clone();
            edit(&mut other);
            match here.accept(&other) {
                Err(CheckpointError::Mismatch { what, .. }) => assert_eq!(what, name),
                other => panic!("{name}: {other:?}"),
            }
        }
        let mut unstamped = here.clone();
        unstamped.commit.clear();
        assert_eq!(here.accept(&unstamped), Ok(()));
    }

    #[test]
    fn test_a_write_is_due_by_steps_or_by_time_but_never_without_a_step() {
        let schedule = |every, every_steps| StepCheckpointSchedule {
            every,
            every_steps,
            ..StepCheckpointSchedule::new("unused")
        };
        let mut by_steps = Pace::new(&schedule(None, Some(3)), 10);
        assert!(!by_steps.due(12) && by_steps.due(13));
        by_steps.wrote(13);
        assert!(!by_steps.due(15) && by_steps.due(16));
        let by_time = Pace::new(&schedule(Some(Duration::ZERO), None), 10);
        assert!(!by_time.due(10) && by_time.due(11));
        assert!(!Pace::new(&schedule(None, None), 0).due(1_000));
    }
}
