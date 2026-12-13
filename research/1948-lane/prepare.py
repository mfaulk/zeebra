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


lane = "linalg/lane.rs"
with (work / "src" / lane).open("a") as out:
    out.write((here / "traffic.rs.in").read_text())
before(lane, "        let entries: Vec<(u32, W::Value)> = row",
       "        traffic::count(0, row.len().saturating_sub(1) as u64);")
before(lane, "        let mut row = Vec::with_capacity(self.nonzeros as usize + 1);",
       "        traffic::count(1, self.nonzeros);")
before(lane, "\n    (out, products)\n}\n\n#[inline]\nfn apply_shared", """
    traffic::count(2, entries.len() as u64);
    traffic::count(3, out.len() as u64);
    traffic::count(4, products);""")
engine = "grobner/sigf4/engine.rs"
before(engine, "        let new = self.eliminate(&columns, &rows, handles, reducer_count, targets.len());",
       """        let prior = self.stats.lane_batches;
        let start = Instant::now();""")
before(engine, "        self.stats.remainder.extraction += extracting", """
        let elapsed = start.elapsed().as_nanos();""")
before(engine, "        self.lane_reuse = reuse;", """
        let [pack, unpack, load, drain, products, setup] = crate::linalg::lane::traffic::take();
        let used = self.stats.lane_batches - prior;
        eprintln!("batch {degree} {} {} {} {} {} {used} {elapsed} {setup} {pack} {unpack} {load} {drain} {products}",
                  reuse.targets, rows.len(), columns.len(), reuse.entries, reuse.products);""")
before(engine, "        let lane_rows: Vec<LaneRow<F>> = match &lane {",
       "        let packing = Instant::now();")
before(engine, "        let block = ReducerBlock {", """
        crate::linalg::lane::traffic::setup(packing.elapsed().as_nanos() as u64);""")
source = (here.parent / "1858-sparse-bilinear/rows.rs").read_text()
parser = source[source.index("fn msolve("):source.index("fn numbers(")]
(work / "examples/traffic.rs").write_text((here / "driver.rs.in").read_text() + parser)
