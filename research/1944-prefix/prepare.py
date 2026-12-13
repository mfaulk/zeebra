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


def insert(file, marker, hook):
    path = work / "src/grobner" / file
    source = path.read_text()
    assert source.count(marker) == 1
    path.write_text(source.replace(marker, hook + marker))


insert("f4/mod.rs", "        // After the new elements' pairs are in,", """
        if statistics.batches <= 5 {
            let b = &outcome.statistics;
            eprintln!("cut {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} 0 0 0 0",
                wall_clock.as_ref().unwrap().elapsed().as_nanos(),
                crate::util::peak_resident_bytes().unwrap_or(0),
                degree, b.pairs, b.rows, b.columns, b.elimination.initial_nonzeros,
                b.peak_live_bytes(), b.elimination.zero_rows, pending.footprint().live,
                b.reducer_rows, b.reducer_rows_reused, b.candidates,
                pending.update_counts().lcms, criteria_counts.product, criteria_counts.chain,
                criteria_counts.gebauer_moller);
        }
""")
insert("sigf4/engine.rs", "            if options.measure_stages {\n                engine.stats.batch_series.push(batch);", """
            if batch.completed && batch.selected > 0 && engine.stats.batches <= 5 {
                let s = &engine.stats;
                eprintln!("cut {} {} {} {} {} {} {} {} {} {} {} 0 {} {} {} 0 0 {} {} {} {}",
                    started.elapsed().as_nanos(), crate::util::peak_resident_bytes().unwrap_or(0),
                    degree, batch.selected, batch.rows, batch.columns, batch.matrix_entries,
                    batch.peak_live_bytes, batch.zero_rows, batch.pending, batch.reducer_rows,
                    engine.new_leads, s.pairs_created, s.rejected_product, s.rejected_koszul,
                    s.rejected_zero_row, s.rejected_rewrite, s.rejected_duplicate);
            }
""")

# The crate's VmHWM reader is Linux-only. Darwin reports ru_maxrss in bytes.
manifest = work / "Cargo.toml"
manifest.write_text(manifest.read_text().replace("[dependencies]\n", '[dependencies]\nlibc = "0.2"\n'))
memory = work / "src/util/peak_memory.rs"
memory.write_text(memory.read_text().replace('    status_field_bytes("VmHWM:")', """
    #[cfg(target_os = "macos")]
    {
        let mut usage = std::mem::MaybeUninit::<libc::rusage>::uninit();
        // SAFETY: getrusage writes the whole struct on success.
        unsafe {
            assert_eq!(libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()), 0);
            Some(usage.assume_init().ru_maxrss as u64)
        }
    }
    #[cfg(not(target_os = "macos"))]
    status_field_bytes("VmHWM:")
"""))
