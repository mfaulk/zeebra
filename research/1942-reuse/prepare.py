"""Install the hash counter in a new private copy of the #1939 control."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
subprocess.run([sys.executable, here.parent / "1939-width/prepare.py", work, "--control"], check=True)


def patch(filename, old, new):
    path = work / filename
    text = path.read_text()
    if text.count(old) != 1:
        raise ValueError(f"expected one {old!r} in {filename}")
    path.write_text(text.replace(old, new))


with (work / "src/lib.rs").open("a") as lib:
    lib.write("\npub mod reuse;\n")
(work / "src/reuse.rs").write_text((here / "probe.rs.in").read_text())
mono = "src/poly/multivariate/monomial.rs"
patch(mono, "Deserialize, Hash, Serialize", "Deserialize, Serialize")
with (work / mono).open("a") as out:
    out.write("""
impl<const N: usize> std::hash::Hash for Monomial<N> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        crate::reuse::record(&self.exponents);
        std::hash::Hash::hash(&self.exponents, state);
    }
}
""")
marker = "        statistics.pairs_reduced += batch.len();"
patch("src/grobner/f4/mod.rs", marker, "        let _batch = crate::reuse::begin(N, degree);\n" + marker)
reduction = "src/grobner/f4/reduction.rs"
start = "    let preprocessed = super::symbolic_intern::live("
end = "    stages.symbolic = clock.lap();"
patch(reduction, start, "    crate::reuse::symbolic(true);\n" + start)
patch(reduction, end, "    crate::reuse::symbolic(false);\n" + end)
runner = "examples/m34_matrix.rs"
patch(runner, "[7, 11, 12, 16]", "[11]")
patch(runner, "[314, 612, 910, 1208]", "[314, 612]")
patch(runner, "let (basis, _) = zeebra::grobner::f4_with_options",
      "let (basis, stats) = zeebra::grobner::f4_with_options")
patch(runner, '("input", input),', '("input", input), ("reuse", zeebra::reuse::report(stats.batches)),')
