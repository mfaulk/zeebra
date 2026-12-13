"""Restore the final pre-retirement screen in a private build directory."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
work.mkdir()
pin = "cba048d423fb322a234dbb75ef39e47148c18353"
subprocess.run(["git", "archive", pin, "-o", work / "source.tar", "src", "examples",
                "Cargo.toml", "Cargo.lock", "README.md", "build.rs", ".cargo"], cwd=root, check=True)
subprocess.run(["tar", "-xf", "source.tar"], cwd=work, check=True)
for name in ("tools", "tests", "docs", "research", "benches"):
    (work / name).symlink_to(root / name)
sig = work / "src/grobner/sigf4"


def edit(path, marker, replacement):
    text = path.read_text()
    assert text.count(marker) == 1, marker
    path.write_text(text.replace(marker, replacement))


def before(path, marker, code):
    edit(path, marker, code + "\n" + marker)


if sys.argv[2] == "capture":
    engine = sig / "engine.rs"
    before(engine, "        let (columns, rows, handles, reducer_count) = self.symbolic(&targets)?;", """
        assert_eq!(self.options.workers, 1);
        record([self.basis.len() as u32]);
        for (element, rank) in self.basis.iter().zip(&self.ratio_rank) {
            record(element.lead.exponents().iter().copied());
            record(element.sig.mono.exponents().iter().copied());
            record([element.sig.index, *rank]);
        }""")
    before(engine, "        let cached = self.table.reducer(id);", "        record([id]);")
    before(engine, "            return cached.0;", "            record([cached.0, cached.1, 0, cached.0]);")
    before(engine, "        self.table.set_reducer(id, (best, total));",
           "        record([cached.0, cached.1, 1 + u32::from(indexed), best]);")
    with engine.open("a") as out:
        out.write("""
thread_local! {
    static SEARCH: std::cell::RefCell<Vec<u8>> = const { std::cell::RefCell::new(Vec::new()) };
}
fn record(words: impl IntoIterator<Item=u32>) {
    SEARCH.with_borrow_mut(|v| v.extend(words.into_iter().flat_map(u32::to_le_bytes)));
}
pub(super) fn envelope(trace: Vec<u8>) -> Vec<u8> {
    let mut out = b"ZB1669T2".to_vec();
    out.extend((trace.len() as u64).to_le_bytes());
    out.extend(trace);
    SEARCH.with_borrow_mut(|v| out.append(v));
    out
}
""")
    edit(sig / "table_trace.rs", "std::fs::write(path, trace.to_bytes())",
         "std::fs::write(path, super::super::engine::envelope(trace.to_bytes()))")
    edit(work / "examples/m34_matrix.rs", '''"2147483647" => Zp2147483647: [9, 11, 12, 13],
            "2013265921" => BabyBear: [9, 11, 12, 13],
            "18446744073709551557" => Zp18446744073709551557: [9, 11, 12, 13]''',
         '"2147483647" => Zp2147483647: [9, 12, 13]')
elif sys.argv[2] == "replay":
    rounds = sig / "table_rounds.rs"
    edit(sig / "engine.rs", "mod lead_index;", "pub(super) mod lead_index;")
    index = sig / "lead_index.rs"
    index.write_text(index.read_text().replace("pub(super)", "pub(in crate::grobner::sigf4)"))
    before(rounds, "    rows: Vec<Row<N>>,", "    queries: Vec<Query>,")
    before(rounds, "    rounds: Vec<Round<N>>,", "    snapshot: Snapshot<N>,")
    for begins in ("true", "false"):
        before(rounds, f"                    begins: {begins},", "                    snapshot: Snapshot::default(),")
    before(rounds, "                    batch.rounds[round].counts.searches += 1;",
           "                    batch.rounds[round].queries.push(Query { id, ..Query::default() });")
    before(rounds, "    pub rows_ns: u64,", "    pub searches: [u64; 3],")
    before(rounds, "    Fix,", "    Search,")
    before(rounds, "    built: Vec<usize>,", "    searches: [u64; 3],\n    wrong: u64,")
    before(rounds, "                Phase::Fix => self.fix(worker),", "                Phase::Search => self.search(worker),")
    before(rounds, "                replay.rounds += 1;", """
                if !round.queries.is_empty() {
                    *team.job.write().unwrap() = Job { phase: Phase::Search, batch: b, round: r,
                                                       ..Job::default() };
                    team.signal.start(workers - 1);
                    team.search(0);
                    team.signal.wait();
                }""")
    before(rounds, "        let seat = seat.lock().expect(\"a seat\").tally;", """
        {
            let seat = seat.lock().unwrap();
            assert_eq!(seat.wrong, 0, "reducer choice differs");
            for (n, done) in replay.searches.iter_mut().zip(seat.searches) { *n += done; }
        }""")
    with rounds.open("a") as out:
        out.write((here / "search.rs.in").read_text())
    (work / "examples/search.rs").write_text((here / "driver.rs.in").read_text())
else:
    raise ValueError("expected capture or replay")
