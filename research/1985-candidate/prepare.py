"""Install measurement hooks in a disposable copy of this checkout."""
import shutil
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
sys.path.insert(0, str(root / "tools"))
import permutation_corpus

record = permutation_corpus.record("poseidon2-rf2-rp2-s0", "koalabear",
                                   permutation_corpus.head(), task="T-PT1")
with (work.parent / "data/poseidon").open("w") as out:
    for equation in record["equations"]:
        for term in equation:
            print(*term["coefficient"], *term["exponents"], file=out)
        print(file=out)

rows = (here.parent / "1858-sparse-bilinear/rows.rs").read_text()
mq = (root / "src/grobner/external/coprime_tests.rs").read_text()
driver = (here / "driver.rs.in").read_text()
driver += rows[rows.index("fn msolve"):rows.index("fn numbers")]
driver += mq[mq.index("fn dense_mq"):mq.index("/// On planted")].replace("crate::", "zeebra::")
(work / "examples/census.rs").write_text(driver)

engine = work / "src/grobner/sigf4/engine.rs"
source = engine.read_text()
for marker, code in [
    ("let mut inconsistent = false;", """
        let mut seen = 0;
        let mut linear: Vec<Vec<F>> = Vec::new();
        let mut supports = std::collections::BTreeSet::new();
        let mut round = 0;
    """),
    ("engine.batch(entries)?\n        };", (here / "trace.rs.in").read_text()),
]:
    assert source.count(marker) == 1
    source = source.replace(marker, marker + "\n" + code)
engine.write_text(source)
