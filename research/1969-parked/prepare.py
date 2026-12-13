"""Instrument a private two-shape m34_matrix, leaving the checkout untouched."""
from pathlib import Path
import shutil
import sys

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

fglm = work / "src/grobner/fglm"
with (fglm / "mod.rs").open("a") as out:
    out.write((here / "clock.rs.in").read_text())


def patch(name, before, after, count=1):
    path = fglm / name
    text = path.read_text()
    assert text.count(before) == count
    path.write_text(text.replace(before, after))


patch("multiplication.rs", "let parts = crate::util::team::run(self.blocks.len(), |index| {",
      """super::probe::begin(self.blocks.len(), false);
        let parts = crate::util::team::run(self.blocks.len(), |index| {
            if index > 0 { super::probe::start(); }""", 2)
patch("product_team.rs", "let input: Arc<[F]> =", "super::probe::begin(self.blocks.len(), true); let input: Arc<[F]> =")
patch("product_team.rs", "let result = part(operator,", "super::probe::start(); let result = part(operator,")
patch("product_team.rs", "handles.push(team::spawn", "super::probe::spawn(); handles.push(team::spawn")
example = work / "examples/m34_matrix.rs"
text = example.read_text()
i = text.index('            "2" => Zp2:', text.index("macro_rules! full_shapes"))
j = text.index("\n        }", i)
text = text[:i] + '''
            "2130706433" => KoalaBear: [21],
            "18446744069414584321" => PrimeFieldElement64<18446744069414584321>: [11]''' + text[j:]
marker = '    staged.push(("fglm_ns",'
assert text.count(marker) == 1
example.write_text(text.replace(marker, (here / "trials.rs.in").read_text() + marker))
