"""Build the driver from the same fixture generators as the reference studies."""
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "tools"))
import permutation_corpus

record = permutation_corpus.record("poseidon2-rf2-rp3-s0", "koalabear",
                                   permutation_corpus.head(), task="T-PT1")
with (work.parent / "data/poseidon").open("w") as out:
    for equation in record["equations"]:
        for term in equation:
            print(*term["coefficient"], *term["exponents"], file=out)
        print(file=out)

source = (here.parent / "1858-sparse-bilinear/rows.rs").read_text()
rows = source[source.index("use std::time"):source.index("#[allow(clippy::too_many_arguments)]\nfn row")]
rows = rows.replace("o.max_wall_time = Some(wall);", "o.measure_stages = true; o.max_live_bytes = Some(600_000_000); o.max_wall_time = Some(wall);")
rows = rows.replace("o.limits.max_wall_time", "o.diagnostics.measure_stages = true; o.limits.max_live_bytes = 600_000_000; o.limits.max_wall_time")
if "--wide" in sys.argv:
    rows = rows.replace("600_000_000", "3_000_000_000")
    rows = rows.replace("o.limits.max_wall_time", "o.limits.max_matrix_columns = 2_000_000; "
                        "o.limits.max_matrix_rows = 2_000_000; o.limits.max_wall_time")
source = (root / "examples/m33_qualify.rs").read_text()
mq = source[source.index("fn full_mq"):source.index("/// `katsura-N`")]
source = (root / "examples/air_chain.rs").read_text()
air = source[source.index("const WIDTH:"):source.index("    if measure {")]
air = air.replace(", measure: bool) {", ") -> Basis<N, BabyBear> {") + "    polynomials\n}\n"
driver = (here / "driver.rs.in").read_text()
(work / "examples/prefix.rs").write_text(rows + mq + air + driver)
