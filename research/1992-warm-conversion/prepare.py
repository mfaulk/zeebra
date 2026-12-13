"""Instrument a private source copy. Only the two exercised shapes are built."""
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

matrix = work / "examples/m34_matrix.rs"
text = matrix.read_text()
a = text.index("        $callback! {", text.index("macro_rules! full_shapes"))
b = text.index("    };", a)
matrix.write_text(text[:a] + """        $callback! {
            "2130706433" => KoalaBear: [21],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>: [11]
        }
""" + text[b:])

src = work / "src/grobner/fglm"


def replace(name, old, new):
    path = src / (name + ".rs")
    text = path.read_text()
    assert text.count(old) == 1, old
    path.write_text(text.replace(old, new))


replace("multiplication", "    pub fn dimension(&self) -> usize {", """
    pub(super) fn kinds(&self) -> Vec<u8> {
        self.columns.iter().map(|c| match c {
            Column::Standard(_) => b'U',
            Column::Sparse(_) => b'S',
            Column::Dense(_) => b'D',
        }).collect()
    }

    pub fn dimension(&self) -> usize {""")
replace("conversion", "    let scalar = walk.elapsed();",
        "    let scalar = walk.elapsed();\n" + (here / "snapshot.rs.in").read_text())
replace("wiedemann", "    let mut checkpoint = FIRST_CHECKPOINT;", """
    let mut prefix_ns = 0u128;
    let mut tests = 0;
    let mut checkpoint = FIRST_CHECKPOINT;""")
replace("wiedemann", "            let candidate = stable_prefix_recurrence", """
            let prefix_start = std::time::Instant::now();
            let candidate = stable_prefix_recurrence""")
replace("wiedemann", "            if closed {", """
            prefix_ns += prefix_start.elapsed().as_nanos();
            tests += 1;
            if closed {""")
replace("wiedemann", "    let p = berlekamp_massey(&sequence);", """
    let p = berlekamp_massey(&sequence);
    eprintln!("REC {} {} {} {}", p.len() - 1, sequence.len(), tests, prefix_ns);""")
