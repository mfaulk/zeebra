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


def replace_once(marker, replacement):
    global source
    assert source.count(marker) == 1, marker
    source = source.replace(marker, replacement)


def before(marker, code):
    replace_once(marker, code + "\n" + marker)


driver = (here.parent / "1961-launch/driver.rs.in").read_text()
driver = driver.replace("    team::report();", "").replace("sha256_hex, team", "sha256_hex")
driver = driver.replace("{bilinear, eco, BilinearSpec}", "katsura").replace("        external::corpus,", "")
driver = driver.replace("s.pairs_team_blocks", "s.elimination_setup.as_nanos()")
driver = driver[:driver.index('        "bilinear" =>')] + """
        "mq14" => run(full_mq::<14, BabyBear>(0), workers),
        "mq12" => run(full_mq::<12, Zp2147483647>(0), workers),
        "k13" => run(katsura::<13, Zp2147483647>(), workers),
        _ => panic!("unknown row"),
    }
}
"""
gen = (work / "examples/m33_qualify.rs").read_text()
start = gen.index("fn full_mq<")
driver += "\nuse rand::{rngs::StdRng, SeedableRng};\n" + gen[start:gen.index("\n}", start)+2]
(work / "examples/setup.rs").write_text(driver)
before("        let mut handles = handles;\n        let reducer_columns:", """
        let mode = std::env::var("SETUP").unwrap();
        let check = mode == "check";
        let parallel = (check || mode == "team") && self.team > 1;
        let start = clock.elapsed();
        let move_targets = parallel && handles[..target_count].iter().map(Vec::len).sum::<usize>() >= 65536;""")
before("        let mut sparse_rows: Vec<Vec<(u32, F)>> = rows", """
        let columns_done = clock.elapsed();""")
replace_once("let mut sparse_rows: Vec<Vec<(u32, F)>> = rows", """
        let mut sparse_rows: Vec<Vec<(u32, F)>> = if move_targets {
            let input = rows.iter().zip(handles)
                .map(|(row, h)| Some((self.terms_of(row.source), h))).collect();
            F::run_concurrent(Targets(self.team, input, check)).ok().unwrap()
        } else { rows""")
before("        let mut reducer_at: Vec<u32> = vec![NONE; ncols];", """
        };
        let targets_done = clock.elapsed();""")
replace_once(".entries(handles, |h| h))\n            .collect();\n\n        };",
                        ".entries(handles, |h| h))\n            .collect()\n        };")
before("        let mut reducer_rows: Vec<Vec<(u32, F)>> = sparse_rows", "        let allocated = clock.elapsed();")
before("        debug_assert_eq!(reducer_rows.len() + reducer_columns.len()", "        let metadata = clock.elapsed();")
before("        // #945, #1183, #1408:", "        let pivots = clock.elapsed();")
before("        let lane_rows: Vec<LaneRow<F>> = match &lane {", """
        let lanes = clock.elapsed();
        let move_pack = parallel && self.team > 1 && lane.is_some() && !self.options.shared_lane_reducers
            && reducer_columns.iter().map(RowColumns::len).sum::<usize>() >= 65536;""")
before("            Some(lane) if !reducer_columns.is_empty() => reducer_columns", """
            Some(lane) if move_pack => {
                let input = reducer_columns.into_iter().zip(&rows[target_count..])
                    .map(|(c, row)| Some((self.terms_of(row.source), c.into_wide()))).collect();
                F::run_concurrent(Pack(self.team, input, lane, check)).ok().unwrap()
            }""")
before("        self.stats.elimination_setup += clock.elapsed();", """
        let end = clock.elapsed();
        let cuts = [Duration::ZERO, start, columns_done, targets_done, allocated, metadata, pivots, lanes, end];
        let times = cuts.windows(2).map(|w| (w[1]-w[0]).as_nanos().to_string()).collect::<Vec<_>>().join(" ");
        eprintln!("batch {entries} {target_count} {reducer_count} {} {} {} {times}",
            block.lane.is_some() as u8, move_targets as u8, move_pack as u8);""")
replace_once("self.stats.elimination_setup += clock.elapsed();", "self.stats.elimination_setup += end;")
source += (here / "jobs.rs.in").read_text()

if sys.argv[2:] == ["--allocator"]:
    source += (here / "allocator.rs.in").read_text()
    before("        let start = clock.elapsed();\n        let move_targets", """
        assert_eq!(mode, "alloc");
        allocation::start();""")
    before("        let cuts = [Duration::ZERO", """
        let allocator_ns = allocation::finish();
        eprintln!("allocator {allocator_ns}");""")

engine.write_text(source)
