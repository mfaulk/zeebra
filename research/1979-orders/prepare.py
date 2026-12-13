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
driver = (here / "driver.rs.in").read_text()
blocks = (here.parent / "1976-blocks/driver.rs.in").read_text()
driver += blocks[blocks.index("#[derive(Default)]"):blocks.index("fn run<")]
driver += blocks[blocks.index("fn digest<"):blocks.index("fn main()")]
driver += blocks[blocks.index("fn fixture<"):]
for path, fn in [(here.parent / "1858-sparse-bilinear/rows.rs", "msolve"),
                 (work / "examples/m33_qualify.rs", "full_mq")]:
    text = path.read_text()
    start = text.index("fn " + fn)
    driver += "\n" + text[start:text.index("\n}", start)+2] + "\n"
(work / "examples/orders.rs").write_text(driver)
