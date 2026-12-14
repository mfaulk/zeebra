"""Build the three-arm private runner from the #1939 control template."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, here.parent / "1939-width/prepare.py", work, "--control"], check=True)
source = work / 'src/grobner/f4/symbolic.rs'
s = source.read_text()
s = s.replace("let mut examined: MonomialMap<N, MonomialHandle> = MonomialMap::default();",
              "let mut examined = Keys::<N>::new();", 1)
s = s.replace("examined: &mut MonomialMap<N, MonomialHandle>,", "examined: &mut Keys<N>,")
start = s.index("    match examined.entry(monomial) {")
end = s.index("\n}", start)
# Use the same handle assignment and FIFO order for both disjoint key domains.
body = s[start:end].replace("examined.entry(monomial)", "$entry")
source.write_text(s[:start] + """
    macro_rules! offer {
        ($entry:expr) => {
""" + body + """
        };
    }
    match pack(monomial.exponents(), examined.width) {
        Some(word) => offer!(examined.words.entry(word)),
        None => offer!(examined.full.entry(monomial)),
    }
""" + s[end:] + '\n' + (here / 'key.rs').read_text() + (here / 'interner.rs.in').read_text())
with (work / 'src/lib.rs').open('a') as lib:
    lib.write('\npub use grobner::f4::symbolic::{PACKED, SPILLED};\n')
example = work / 'examples/m34_matrix.rs'
s = example.read_text().replace('[7, 11, 12, 16],', '[7, 11, 16]')
s = s.replace('            "2013265921" => BabyBear: [314, 612, 910, 1208]', '')
start = s.index('    let scan = |polys:')
end = s.index('\n}', start)
example.write_text(s[:start] + (here / 'run.rs.in').read_text() + s[end:])

# Reuse the runner's Darwin rusage layout and checked system call. The first
# long after the timevals is ru_maxrss, in bytes on macOS.
s = example.read_text()
start = s.index('#[cfg(target_os = "macos")]\nfn process_cpu()')
end = s.index('    let time = |t: Timeval|', start)
peak = s[start:end].replace('process_cpu() -> Option<Duration>', 'darwin_peak() -> Option<u64>')
example.write_text(s + '\n' + peak + '    u64::try_from(usage.counts[0]).ok()\n}\n')
