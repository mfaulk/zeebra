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
(work / "examples/wide.rs").write_text(driver + air)

sig = work / "src/grobner/sigf4"


def patch(name, replacements):
    path = sig / name
    text = path.read_text()
    for old, new in replacements:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    path.write_text(text)


patch("lead_index.rs", [
    ("visited: 0,", "visited: 0, entered: 0,"),
    ("visited: u64,", "visited: u64, entered: u64,"),
    ("let bound = self.bounds[level];", "self.entered += 1; let bound = self.bounds[level];"),
    ("(query.best, query.visited)", """
        ENTERED.fetch_add(query.entered, std::sync::atomic::Ordering::Relaxed);
        (query.best, query.visited)"""),
])
with (sig / "lead_index.rs").open("a") as out:
    out.write("""
pub(super) static ENTERED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
impl<const N:usize> LeadIndex<N> {
    pub(super) fn bytes(&self) -> usize {
        self.nodes.capacity()*size_of::<Node>() + self.leaves.capacity()*size_of::<Leaf<N>>()
        + self.nodes.iter().map(|n| n.children.capacity()*size_of::<Child>()).sum::<usize>()
    }
}
""")
with (sig / "signature.rs").open("a") as out:
    out.write("""
impl<const N:usize> SyzygyStore<N> {
    pub(super) fn bytes(&self) -> usize {
        self.buckets.capacity()*size_of::<Bucket<N>>() + self.buckets.iter().map(|b| {
            assert!(b.levels.is_none());
            b.masks.capacity()*8 + b.monos.capacity()*size_of::<Monomial<N>>()
            + b.sources.capacity()*size_of::<SyzygySource>() + b.slots.capacity()*4 + b.dead.capacity()*8
        }).sum::<usize>()
    }
}
""")
patch("table.rs", [("#[cfg(test)]\n    pub(super) fn len(", "pub(super) fn len(")])

engine = sig / "engine.rs"
source = engine.read_text()
a = source.index("    fn symbolic(")
b = source.index("    fn symbolic_on_team(", a)
body = source[a:b]


def insert(marker, code):
    global body
    assert body.count(marker) == 1
    body = body.replace(marker, marker + "\n" + code)


insert("self.table.begin_batch();", """
    let details = std::env::var_os("DETAILS").is_some();
    let mut lookup = Duration::ZERO;
    let mut intern = Duration::ZERO;
    let mut scan = 0u64;
    let mut high = 0u64;
    let mut blind = 0u64;
    let mut cached = 0u64;
    let initial = self.index_work;
    let nodes = lead_index::ENTERED.load(std::sync::atomic::Ordering::Relaxed);
""")
for line in body.splitlines():
    if "terms.intern_times(" in line:
        body = body.replace(line, "let before = Instant::now();\n" + line + "\nintern += before.elapsed();")
insert("next += 1;", """
    let before = Instant::now();
    let old = self.index_work.1;
    let prior = self.table.reducer(column).1;
""")
insert("let id = self.reducer(column);", """
    lookup += before.elapsed();
    if prior as usize == self.basis.len() { cached += 1; }
    else if old == self.index_work.1 { scan += 1; }
    if details {
        let m = self.table.mono(column);
        if m.exponents()[64..].iter().any(|&x| x != 0) {
            high += 1;
            if mask(m) == 0 { blind += 1; }
        }
    }
""")
insert("let ids = work;", "let before_order = Instant::now();")
insert("self.stats.symbolic += clock.elapsed();", (here / "snapshot.rs.in").read_text())
engine.write_text(source[:a] + body + source[b:])
