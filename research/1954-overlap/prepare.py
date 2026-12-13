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


engine = work / "src/grobner/sigf4/engine.rs"
source = engine.read_text()


def before(marker, code):
    global source
    assert source.count(marker) == 1, marker
    source = source.replace(marker, code + "\n" + marker)


before("    basis: Vec<Element<N, F>>,", "    previous: usize,")
before("        basis: Vec::new(),", "        previous: 0,")
before("        sort_pending(&mut entries, order);", """
        let cutoff = self.previous as u32;
        let mut early = Vec::new();
        let old = |a: u32, b: u32| a.max(b) < cutoff;
        let mut pairs = 0usize;
        let mut queued = 0usize;
        for entry in &entries {
            if let Source::Pair { element, other } = entry.source {
                pairs += 1;
                queued += usize::from(old(element, other));
            }
        }""")
before("                targets.push(Row {\n                    sig: t,\n                    mult: Monomial::one(),",
       "                early.push(false);")
before("                    kept = Some(element);", "                    early.push(old(element, other));")
before('        self.beat("elimination", degree);', (here / "census.rs.in").read_text())
engine.write_text(source)

# Reuse the fixture and digest code of #1961, substituting square full MQ.
driver = (here.parent / "1961-launch/driver.rs.in").read_text()
driver = driver.replace("    team::report();", "").replace("sha256_hex, team", "sha256_hex")
driver = driver.replace("BabyBear, Zp2147483647", "BabyBear").replace("        external::corpus,", "")
start = driver.index('        "mq" =>')
end = driver.index('        "eco" =>')
driver = driver[:start] + '        "mq" => run(full_mq::<14, BabyBear>(0), workers),\n' + driver[end:]
gen = (work / "examples/m33_qualify.rs").read_text()
start = gen.index("fn full_mq<")
driver += "\nuse rand::{rngs::StdRng, SeedableRng};\n" + gen[start:gen.index("\n}", start)+2]
(work / "examples/overlap.rs").write_text(driver)
