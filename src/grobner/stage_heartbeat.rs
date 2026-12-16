//! A stage heartbeat (#1907): the running basis call's stage clocks, written to a file at a fixed
//! interval, so an attempt killed from outside leaves its last split.
//!
//! One per process, started by the harness that owns the process ([`start`]); a library caller
//! that never starts one pays one atomic load at each stage boundary of a batch. The engines
//! publish their clocks at those boundaries, and a writer thread writes the last publication with
//! the time since it, so a batch that outlasts many intervals still shows which stage it is in
//! and for how long. Each write goes to `<path>.tmp` and is renamed over `<path>`: a reader, or a
//! kill, finds a whole beat or the one before it.

use std::{
    io,
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, Ordering},
        Mutex,
    },
    time::{Duration, Instant},
};

use super::sigf4::SignatureStages;
use crate::util::Json;

/// The `schema` of a beat.
pub const SCHEMA: &str = "zeebra-stage-heartbeat-v1";

/// What an engine publishes at a stage boundary.
pub(crate) struct Beat {
    /// `signature` or `f4`.
    pub(crate) engine: &'static str,
    /// The stage that begins now.
    pub(crate) stage: &'static str,
    pub(crate) counts: Vec<(&'static str, u64)>,
    /// The stage clocks so far, under the names the `--stages` reply gives them.
    pub(crate) stages: Vec<(&'static str, Duration)>,
    pub(crate) remainder: Option<SignatureStages>,
}

struct Writer {
    path: PathBuf,
    started: Instant,
    written: u64,
    beat: Option<(Beat, Instant)>,
    last: Option<String>,
}

static ON: AtomicBool = AtomicBool::new(false);
static WRITER: Mutex<Option<Writer>> = Mutex::new(None);

/// The reply's keys for a call's remainder stages, in its order: the [`REMAINDER_SPLIT`] stages
/// that divide the remainder, then the parts of the pair loop and of elimination.
pub fn remainder_fields(stages: &SignatureStages) -> [(&'static str, Duration); 10] {
    [
        ("selection_ns", stages.selection),
        ("pairs_ns", stages.pairs),
        ("criteria_ns", stages.criteria),
        ("extraction_ns", stages.extraction),
        ("update_ns", stages.update),
        ("setup_ns", stages.setup),
        ("pairs_team_ns", stages.pairs_team),
        ("elimination_setup_ns", stages.elimination_setup),
        ("elimination_settle_ns", stages.elimination_settle),
        ("setup_sort_ns", stages.setup_sort),
    ]
}

/// How many of [`remainder_fields`]' keys divide the remainder; the rest are parts of stages.
pub const REMAINDER_SPLIT: usize = 6;

fn clocks(fields: &[(&'static str, Duration)]) -> Json {
    Json::object(fields.iter().map(|&(name, d)| (name, Json::nanos(d))))
}

impl Writer {
    fn new(path: PathBuf) -> Self {
        Self {
            path,
            started: Instant::now(),
            written: 0,
            beat: None,
            last: None,
        }
    }

    fn text(&self) -> String {
        let mut fields = vec![
            ("schema", Json::string(SCHEMA)),
            ("pid", Json::int(std::process::id())),
            ("seq", Json::int(self.written)),
            ("elapsed_ns", Json::nanos(self.started.elapsed())),
        ];
        match &self.beat {
            None => fields.extend([("engine", Json::Null), ("open_stage", Json::Null)]),
            Some((beat, at)) => {
                fields.extend([
                    ("engine", Json::string(beat.engine)),
                    ("open_stage", Json::string(beat.stage)),
                    ("open_stage_ns", Json::nanos(at.elapsed())),
                    ("published_ns", Json::nanos(at.duration_since(self.started))),
                    (
                        "counts",
                        Json::object(beat.counts.iter().map(|&(name, n)| (name, Json::int(n)))),
                    ),
                    ("stages", clocks(&beat.stages)),
                ]);
                if let Some(remainder) = &beat.remainder {
                    fields.push(("remainder_stages", clocks(&remainder_fields(remainder))));
                }
            }
        }
        Json::object(fields).to_json().replace('\n', "")
    }

    /// Writes one beat: the whole text to a sibling file, then a rename over the path.
    fn write(&mut self) -> io::Result<()> {
        let text = self.text();
        let mut tmp = self.path.clone().into_os_string();
        tmp.push(".tmp");
        std::fs::write(&tmp, format!("{text}\n"))?;
        std::fs::rename(&tmp, &self.path)?;
        self.written += 1;
        self.last = Some(text);
        Ok(())
    }
}

/// Starts this process's heartbeat: a first beat at once, so the file exists before any work,
/// then one every `interval` until the process ends.
///
/// # Errors
/// If a heartbeat is already running, or the first beat cannot be written.
pub fn start(path: impl AsRef<Path>, interval: Duration) -> io::Result<()> {
    let mut slot = WRITER.lock().unwrap_or_else(|e| e.into_inner());
    if slot.is_some() {
        return Err(io::Error::new(
            io::ErrorKind::AlreadyExists,
            "this process already writes a stage heartbeat",
        ));
    }
    let mut writer = Writer::new(path.as_ref().to_path_buf());
    writer.write()?;
    *slot = Some(writer);
    drop(slot);
    ON.store(true, Ordering::Release);
    let interval = interval.max(Duration::from_millis(1));
    std::thread::Builder::new()
        .name("stage-heartbeat".to_string())
        .spawn(move || loop {
            std::thread::sleep(interval);
            let mut slot = WRITER.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(writer) = slot.as_mut() {
                // A failed write leaves the beat before it; the next interval tries again.
                let _ = writer.write();
            }
        })?;
    Ok(())
}

/// The last beat written by this process, as the file holds it.
pub fn last() -> Option<String> {
    let slot = WRITER.lock().unwrap_or_else(|e| e.into_inner());
    slot.as_ref().and_then(|writer| writer.last.clone())
}

/// Hands the writer an engine's clocks at a stage boundary. Without a heartbeat this is one
/// atomic load and `beat` is never called.
#[inline]
pub(crate) fn publish(beat: impl FnOnce() -> Beat) {
    if ON.load(Ordering::Relaxed) {
        publish_slow(beat());
    }
}

#[cold]
fn publish_slow(beat: Beat) {
    let mut slot = WRITER.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(writer) = slot.as_mut() {
        writer.beat = Some((beat, Instant::now()));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::Zp32003,
        grobner::{
            benchmark_systems::katsura,
            f4::{f4_reported, F4Diagnostics, F4Options},
        },
        poly::MonomialOrder,
    };

    const CHILD: &str = "ZEEBRA_STAGE_HEARTBEAT_TEST_FILE";

    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("zeebra-heartbeat-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        dir.join(name)
    }

    fn beat() -> Beat {
        Beat {
            engine: "signature",
            stage: "elimination",
            counts: vec![("batches", 3), ("basis_elements", 40)],
            stages: vec![("symbolic_ns", Duration::from_nanos(7))],
            remainder: Some(SignatureStages {
                pairs: Duration::from_nanos(11),
                ..SignatureStages::default()
            }),
        }
    }

    /// A beat before any publication names no engine, and one after it carries the published
    /// clocks, the open stage and the time since it began.
    #[test]
    fn test_a_beat_carries_the_last_publication_and_the_open_stage() {
        let path = scratch("fields.json");
        let mut writer = Writer::new(path.clone());
        writer.write().unwrap();
        let first = Json::parse(&std::fs::read_to_string(&path).unwrap()).unwrap();
        assert_eq!(first.get("schema").unwrap().as_str(), Some(SCHEMA));
        assert_eq!(first.get("seq").unwrap().as_int(), Some(0));
        assert_eq!(first.get("engine"), Some(&Json::Null));
        writer.beat = Some((beat(), Instant::now()));
        std::thread::sleep(Duration::from_millis(2));
        writer.write().unwrap();
        let text = std::fs::read_to_string(&path).unwrap();
        assert_eq!(writer.last.as_deref(), Some(text.trim_end()));
        let second = Json::parse(&text).unwrap();
        assert_eq!(second.get("seq").unwrap().as_int(), Some(1));
        assert_eq!(
            second.get("open_stage").unwrap().as_str(),
            Some("elimination")
        );
        assert!(second.get("open_stage_ns").unwrap().as_int().unwrap() >= 2_000_000);
        let counts = second.get("counts").unwrap();
        assert_eq!(counts.get("batches").unwrap().as_int(), Some(3));
        let stages = second.get("stages").unwrap();
        assert_eq!(stages.get("symbolic_ns").unwrap().as_int(), Some(7));
        let remainder = second.get("remainder_stages").unwrap();
        assert_eq!(remainder.get("pairs_ns").unwrap().as_int(), Some(11));
        assert_eq!(remainder.get("criteria_ns").unwrap().as_int(), Some(0));
    }

    /// A write replaces the file by a rename and leaves no temporary file beside it.
    #[test]
    fn test_a_write_is_a_rename_over_the_path() {
        let path = scratch("atomic.json");
        std::fs::write(&path, "not a beat").unwrap();
        let mut writer = Writer::new(path.clone());
        writer.write().unwrap();
        assert!(Json::parse(&std::fs::read_to_string(&path).unwrap()).is_ok());
        let mut tmp = path.into_os_string();
        tmp.push(".tmp");
        assert!(!Path::new(&tmp).exists());
    }

    /// Without a heartbeat an engine's publication is never built.
    #[test]
    fn test_nothing_is_published_without_a_heartbeat() {
        if std::env::var_os(CHILD).is_some() {
            return;
        }
        publish(|| panic!("no heartbeat is running in this process"));
    }

    /// The killed attempt's side: a heartbeat, then signature-route calls until the kill.
    #[test]
    fn test_child_runs_until_killed() {
        let Some(path) = std::env::var_os(CHILD) else {
            return;
        };
        start(PathBuf::from(path), Duration::from_millis(5)).unwrap();
        let options = F4Options {
            diagnostics: F4Diagnostics {
                measure_stages: true,
                ..F4Diagnostics::baseline()
            },
            ..F4Options::default()
        };
        loop {
            let system = katsura::<7, Zp32003>();
            let _ = f4_reported(&system, MonomialOrder::GradedReverseLexicographic, &options);
        }
    }

    /// An attempt killed mid-run leaves a parseable beat holding the signature call's split.
    #[test]
    fn test_a_killed_attempt_leaves_a_parseable_split() {
        if std::env::var_os(CHILD).is_some() {
            return;
        }
        let path = scratch("killed.json");
        let _ = std::fs::remove_file(&path);
        let mut child = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "grobner::stage_heartbeat::tests::test_child_runs_until_killed",
                "--exact",
                "--nocapture",
            ])
            .env(CHILD, &path)
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .spawn()
            .unwrap();
        let read = || {
            let text = std::fs::read_to_string(&path).ok()?;
            Some(Json::parse(&text).expect("a beat on disk is always whole"))
        };
        let deadline = Instant::now() + Duration::from_secs(120);
        let mut seen = None;
        while Instant::now() < deadline {
            if let Some(beat) = read() {
                let elimination = beat
                    .get("stages")
                    .and_then(|s| s.get("elimination_ns"))
                    .and_then(Json::as_int);
                if elimination.is_some_and(|ns| ns > 0) {
                    seen = beat.get("seq").and_then(Json::as_int);
                    break;
                }
            }
            std::thread::sleep(Duration::from_millis(2));
        }
        child.kill().unwrap();
        child.wait().unwrap();
        assert!(seen.is_some(), "the child published no elimination clock");
        let last = read().expect("the kill left the file");
        assert_eq!(last.get("schema").unwrap().as_str(), Some(SCHEMA));
        assert_eq!(last.get("engine").unwrap().as_str(), Some("signature"));
        assert!(last.get("seq").unwrap().as_int() >= seen);
        assert!(last.get("open_stage").unwrap().as_str().is_some());
        let remainder = last.get("remainder_stages").expect("the remainder's split");
        for name in [
            "selection_ns",
            "pairs_ns",
            "criteria_ns",
            "extraction_ns",
            "update_ns",
        ] {
            assert!(remainder.get(name).unwrap().as_int().is_some(), "{name}");
        }
    }
}
