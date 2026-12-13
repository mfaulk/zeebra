"""Time whole rounds in the disposable #1943 runner."""
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
work = Path(sys.argv[1]).resolve()
(work.parent / "data").mkdir(exist_ok=True)
for script in ("prepare.py", "driver.py"):
    subprocess.run([sys.executable, here.parent / "1943-forecast" / script, work], check=True)


def replace(file, marker, code):
    path = work / file
    source = path.read_text()
    assert source.count(marker) == 1, marker
    path.write_text(source.replace(marker, code))


replace("examples/prefix.rs", "o.parallel_cascade = workers > 1;",
        "o.parallel_cascade = workers > 1; o.max_matrix_columns = 600_000;")
engine = "src/grobner/sigf4/engine.rs"


def before(marker, code):
    replace(engine, marker, code + "\n" + marker)


before("        let shape = symbolic_team::shape();", """
        let mut build_ns = 0u128;
        let mut search_ns = 0u128;
        let mut team_ns = 0u128;""")
before("                terms.clear();", "                let start_round = Instant::now();")
before("                    for range in symbolic_team::pieces(&terms, shape) {",
       "                    let team_start = Instant::now();")
replace(engine, "                        pieces += 1;\n                    }",
        """                        pieces += 1;
                    }
                    team_ns += team_start.elapsed().as_nanos();""")
before("                round.clear();", """
                build_ns += start_round.elapsed().as_nanos();
                let search = Instant::now();""")
before("                searched = end;", "                search_ns += search.elapsed().as_nanos();")
replace(engine, "join_all(helpers);\n        });\n        let ids = work;",
        "join_all(helpers);\n        });\n        let sort = Instant::now();\n        let ids = work;")
before("        self.stats.symbolic_pieces += pieces;", """
        let order_ns = sort.elapsed().as_nanos();
        let symbolic_ns = clock.elapsed().as_nanos();
        eprintln!("phase {} {} {} {} {pieces} {build_ns} {team_ns} {search_ns} {order_ns} {symbolic_ns}",
            targets.len(), reducers, columns.len(), handles.iter().map(Vec::len).sum::<usize>());""")
