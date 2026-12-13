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


def patch(name, old, new):
    path = work / "src" / name
    source = path.read_text()
    assert source.count(old) == 1, old
    path.write_text(source.replace(old, new))


patch("util/mod.rs", "pub(crate) mod team;", "pub mod team;")
patch("util/team.rs", "    scope.spawn(f)", """
    let (group, slot) = {
        let mut groups = GROUPS.lock().unwrap();
        let group = groups.len().checked_sub(1).expect("missing dispatch");
        let samples = &mut groups[group].1;
        samples.push((0, 0));
        (group, samples.len()-1)
    };
    let start = Instant::now();
    let handle = scope.spawn(move || {
        let delay = start.elapsed().as_nanos();
        let result = f();
        GROUPS.lock().unwrap()[group].1[slot].1 = delay;
        result
    });
    let cost = start.elapsed().as_nanos();
    GROUPS.lock().unwrap()[group].1[slot].0 = cost;
    handle""")
with (work / "src/util/team.rs").open("a") as out:
    out.write((here / "probe.rs.in").read_text())
for file, marker, stage in [
    ("engine", "for worker in 1..team.workers() {", "symbolic"),
    ("engine", "for _ in 0..workers {", "prereduce"),
    ("claim", "let members: Vec<_> = (1..workers)", "cascade"),
    ("pairs_team", "let claimed = crate::util::team::run(team,", "pairs"),
    ("symbolic_team", "let outcomes = crate::util::team::run(workers.min(cut.len()),", "renumber"),
    ("interreduce", "let claimed = crate::util::team::run(self.workers.min(n),", "interreduce"),
]:
    patch(f"grobner/sigf4/{file}.rs", marker, f'crate::util::team::begin("{stage}"); ' + marker)
shutil.copy(here / "driver.rs.in", work / "examples/launch.rs")
