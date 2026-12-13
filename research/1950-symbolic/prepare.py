"""Build the probe only in a private copy."""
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


def before(file, marker, hook):
    path = work / "src" / file
    s = path.read_text()
    assert s.count(marker) == 1, marker
    path.write_text(s.replace(marker, hook + "\n" + marker))


if sys.argv[2:] != ["--timing"]:
    engine = "grobner/sigf4/engine.rs"
    probe = "grobner/monomial_probe.rs"
    table = work / "src/grobner/sigf4/table.rs"
    marker = "    #[cfg(test)]\n    pub(super) fn len(&self)"
    assert table.read_text().count(marker) == 1
    table.write_text(table.read_text().replace(marker, "    pub(super) fn len(&self)"))
    before(probe, "    let mask = slots.len() - 1;", "    count(0);")
    before(probe, "        let entry = slots[slot];", "        count(1);")
    with (work / "src" / probe).open("a") as out:
        out.write("""
    thread_local! {
        static COUNTS: std::cell::Cell<[u64; 4]> = const { std::cell::Cell::new([0; 4]) };
    }
    pub(super) fn count(i: usize) {
        let mut counts = COUNTS.get();
        counts[i] += 1;
        COUNTS.set(counts);
    }
    pub(super) fn take() -> [u64; 4] { COUNTS.replace([0; 4]) }
    """)
    before(engine, "    basis: Vec<Element<N, F>>,", "    previous: HashSet<(u32, Monomial<N>)>,")
    before(engine, "        basis: Vec::new(),", "        previous: HashSet::new(),")
    before(engine, "        let cached = self.table.reducer(id);", "        crate::grobner::monomial_probe::count(2);")
    before(engine, "        let (visited, queries) = self.index_work;", "        crate::grobner::monomial_probe::count(3);")
    before(engine, '        self.beat("symbolic", degree);', """
            assert_eq!(self.options.workers, 1);
            assert!(!self.options.packed_keys && self.row_reuse.is_none());
            let old = self.table.len();
            crate::grobner::monomial_probe::take();""")
    before(engine, '        self.beat("elimination", degree);', (here / "batch.rs.in").read_text())

matrix = (work / "examples/m34_matrix.rs").read_text()
driver = (here / "driver.rs.in").read_text()
for name in ("json_string", "reduced_basis_digest", "sort_by_exponents", "digest_of_elements"):
    start = matrix.index("fn " + name)
    driver += "\n" + matrix[start:matrix.index("\n}", start)+2] + "\n"
source = (here.parent / "1858-sparse-bilinear/rows.rs").read_text()
driver += source[source.index("fn msolve("):source.index("fn numbers(")]
(work / "examples/count.rs").write_text(driver)
