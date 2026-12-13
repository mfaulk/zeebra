"""Reuse the #1944 private build and keep every completed matrix."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
prior = here.parent / "1944-prefix"
subprocess.run([sys.executable, prior / "prepare.py", work], check=True)


def replace(name, old, new):
    path = work / "src/grobner" / name
    source = path.read_text()
    assert source.count(old) == 1
    path.write_text(source.replace(old, new))


replace("sigf4/engine.rs", " && engine.stats.batches <= 5", "")
replace("f4/mod.rs", "if statistics.batches <= 5 {", "{")
replace("f4/mod.rs", "b.peak_live_bytes(), b.elimination.zero_rows",
        "b.estimated_bytes(), b.elimination.zero_rows")
