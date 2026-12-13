"""Build the probe only in a private copy."""
import shutil
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
work.mkdir()
for name in ("src", "examples"):
    shutil.copytree(root / name, work / name)
for name in ("build.rs", "Cargo.toml", "Cargo.lock", "README.md"):
    shutil.copy(root / name, work)
for name in ("tools", "tests", "docs", "research", "benches", ".cargo"):
    (work / name).symlink_to(root / name)

subprocess.run([sys.executable, here.parent / "1943-forecast/driver.py", work], check=True)

path = work / "src/grobner/f4/mod.rs"
source = path.read_text()


def before(marker, code):
    global source
    assert source.count(marker) == 1, marker
    source = source.replace(marker, code + "\n" + marker)


before("    while pending.has_work() {", """
    let trace = std::env::var_os("PAIR_TRACE").is_some();
    let keys = |pairs: &[CriticalPair<N>]| {
        let mut digest = crate::util::Sha256::new();
        for p in pairs {
            digest.update(&p.left.to_le_bytes());
            digest.update(&p.right.to_le_bytes());
        }
        digest.hex()
    };""")
before("        let batch = pending.filter_batch(", """
        let raw = trace.then(|| keys(&selected));
        clock.lap();""")
before("        if batch.is_empty() {", """
        if let Some(raw) = raw {
            eprintln!("select {degree} {considered} {} {raw} {}", batch.len(), keys(&batch));
        }""")
before("        for candidate in outcome.candidates {", "        let frozen = leads.len();")
before("        // Sampled again here, and this is the sample that matters:",
       (here / "audit.rs.in").read_text())
path.write_text(source)

driver = (work / "examples/prefix.rs").read_text()
air = driver[driver.index("const WIDTH:"):driver.index("use std::{fs, path::Path}")]
fixture = driver[driver.index("fn fixture<const N:"):driver.index("fn main() {")]
rows = (here.parent / "1858-sparse-bilinear/rows.rs").read_text()
parallel = rows[rows.index("fn on(workers:"):rows.index("fn arm_options(")]
(work / "examples/frozen.rs").write_text(
    (here / "driver.rs.in").read_text() + air + fixture + parallel)
