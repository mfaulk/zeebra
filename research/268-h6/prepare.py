"""Reuse the guarded private interner with the live H6 dispatch table."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, here.parent / '268-guarded/prepare.py', work], check=True)
source = (work / 'examples/m34_matrix.rs').read_text()
peak = source[source.index('#[cfg(target_os = "macos")]\nfn darwin_peak()'):]
(work / 'examples/f4_matrix_corpus.rs').write_text((here / 'probe.rs.in').read_text() + peak)
