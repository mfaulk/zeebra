"""Private allocation probe for the two field/arity combinations in the live read."""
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

example = work / "examples/m34_matrix.rs"
s = example.read_text()
i = s.index('            "2" => Zp2:', s.index("macro_rules! full_shapes"))
j = s.index("\n        }", i)
s = s[:i] + '            "32003" => Zp32003: [6, 7]' + s[j:]
begin = "let (result, statistics) = if args.column_basis {"
end = 'if args.stages {\n                staged.push((\n                    "signature_batches",'
assert s.index(begin) < s.index(end) and s.count(end) == 1
s = s.replace(begin, "allocation_probe::begin();\n            " + begin, 1)
s = s.replace(end, "allocation_probe::finish();\n            " + end)
example.write_text(s + (here / "alloc.rs.in").read_text())

sig = work / "src/grobner/sigf4"
engine = sig / "engine.rs"
s = engine.read_text()
marker = "match &self.lane {\n            Some((lane, _)) => Workspace::with_lane"
assert s.count(marker) == 1
s = s.replace(marker, """
        if std::env::var_os("COUNT").is_some() {
            let actual = if self.lane.is_none() && self.scan {
                self.ncols * size_of::<F>()
            } else { self.workspace_bytes() };
            eprintln!("WORK {} {} {}", actual, Workspace::<F>::bytes_with_cells(self.ncols, self.charged_cell), self.lane.is_some() as u8);
        }
        """ + marker)
engine.write_text(s)
sweep = sig / "interreduce.rs"
s = sweep.read_text()
marker = "let mut lanes: Vec<Option<LaneRow<F>>>"
assert s.count(marker) == 1
sweep.write_text(s.replace(marker, 'eprintln!("SWEEP {}", lane.is_some() as u8); ' + marker))
