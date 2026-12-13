"""Create a private, instrumented checkout subset from 571014c9."""
from pathlib import Path
import shutil
import sys

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
work.mkdir()
for name in ("src", "examples"):
    shutil.copytree(root / name, work / name)
for name in ("Cargo.toml", "Cargo.lock", "build.rs", "README.md"):
    shutil.copy(root / name, work)
for name in ("docs", "research", "tests", "benches", ".cargo"):
    (work / name).symlink_to(root / name)


def insert(file, anchor, code, occurrences=1):
    p = work / "src/grobner/sigf4" / (file + ".rs")
    s = p.read_text()
    assert s.count(anchor) == occurrences, anchor
    p.write_text(s.replace(anchor, code + "\n" + anchor, 1))


insert("mod", "    pub pairs_created: usize,", """
    pub trace_elements: Vec<(u64, u64)>,
    pub trace_discard: (u64, u64),
    pub trace_no_rank_ns: u64,
    pub trace_pivots: u64,
    pub trace_columns: usize,
""")
insert("engine", '        self.beat("elimination", degree);',
       '        self.stats.trace_columns += columns.len();')
insert("engine", "            let from_targets = match (targets.get(next), promoted.last())",
       "            let trace_start = Instant::now();", occurrences=2)
insert("engine", "                pivot\n            });\n            // #1607:",
       "                self.stats.trace_pivots += u64::from(pivot.is_some());")
insert("engine", "            finals.push((t, kind, out, earlier + later));", """
            let ns = trace_start.elapsed().as_nanos() as u64;
            if kind == Kind::Element {
                self.stats.trace_elements.push((ns, earlier + later));
            } else {
                self.stats.trace_no_rank_ns += ns;
            }
""")
insert("interreduce", "        let elements = seeds.len();", """
        let mut keep = vec![false; self.basis.len()];
        assert_eq!(keep.len(), self.stats.trace_elements.len());
        for &id in &seeds { keep[id as usize] = true; }
        for (&kept, &(ns, products)) in keep.iter().zip(&self.stats.trace_elements) {
            if !kept {
                self.stats.trace_discard.0 += ns;
                self.stats.trace_discard.1 += products;
            }
        }
""")
source = (work / "examples/m33_qualify.rs").read_text()
start = source.index("fn full_mq<")
generator = source[start:source.index("\n}", start)+2]
(work / "examples/trace1993.rs").write_text((here / "probe.rs").read_text() + generator)
