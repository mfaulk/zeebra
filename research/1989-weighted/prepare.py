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


def patch(file, replacements):
    path = work / "src/grobner" / file
    text = path.read_text()
    for old, new in replacements:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    path.write_text(text)


# Leave the actual total degree intact for divisibility filters and reporting.
patch("pairs.rs", [
    ("struct ScheduledPair<const N: usize> {",
     "struct ScheduledPair<const N: usize> {\n    key: u64,"),
    ("mine.degree\n            .cmp(&theirs.degree)", "self.key.cmp(&other.key)"),
    ("self.pending.push(Reverse(ScheduledPair {", """
        static WEIGHTED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let key = match self.order {
            MonomialOrder::Weighted(w) if *WEIGHTED.get_or_init(|| std::env::var_os("WEIGHTED_KEY").is_some()) =>
                w.weighted_degree(&pair.lcm),
            _ => pair.degree,
        };
        self.pending.push(Reverse(ScheduledPair {
            key,"""),
    ("self.pending.peek().map(|Reverse(entry)| entry.pair.degree)",
     "self.pending.peek().map(|Reverse(entry)| entry.key)"),
    ("let Some(first) = self.pop() else {", "let Some(degree) = self.next_degree() else {"),
    ("let degree = first.degree;", 'let first = self.pop().unwrap();'),
    ("next.pair.degree == degree => {\n                    batch.push",
     "next.key == degree => {\n                    batch.push"),
])
patch("f4/statistics.rs", [
    ("pub fn record(&mut self, batch: &BatchStatistics) {", """
    pub fn record(&mut self, batch: &BatchStatistics) {
        static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        if *TRACE.get_or_init(|| std::env::var_os("TRACE_MATRIX").is_some()) {
            eprintln!("matrix {} {}", batch.rows, batch.columns);
        }"""),
])

study = (root / "examples/weight_detector_study.rs").read_text()
chain = study[study.index("fn names<"):study.index("/// A textbook iterated")]
(work / "examples/weighted.rs").write_text((here / "driver.rs.in").read_text() + chain)
