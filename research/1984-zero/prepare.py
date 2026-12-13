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
source = (root / "examples/air_chain.rs").read_text()
air = source[source.index("const WIDTH:"):source.index("    if measure {")]
air = air.replace(", measure: bool) {", ") -> Basis<N, BabyBear> {") + "    polynomials\n}\n"
driver = (here / "driver.rs.in").read_text()
(work / "examples/zero.rs").write_text(driver + air)
