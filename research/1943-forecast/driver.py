"""Build an isolated fixture runner with the same forced arms and hashes as #1944."""
import json
import subprocess
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
root = here.parents[1]
work = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "tools"))
import permutation_corpus as corpus

subprocess.run([sys.executable, here.parent / "1944-prefix/driver.py", work], check=True)
runner = work / "examples/prefix.rs"
source = runner.read_text().split("fn main() {")[0]
source = source.replace("600_000_000", "live_limit()")
source = source.replace("KoalaBear, Mersenne31", "Zp18446744069414584321 as Gold, Mersenne31")
source = source.replace("cyclic, noon, reimer", "noon")
source = source.replace("        differential::{CaseField, GeneratedSystem, SystemShape},", "")
runner.write_text(source + (here / "fixtures.rs.in").read_text())


def export(name, record, n, p):
    assert len(record["variables"]) == n and int(record["field"]["characteristic"]) == p
    with (work.parent / "data" / name).open("w") as out:
        for equation in record["equations"]:
            for term in equation:
                assert len(term["coefficient"]) == 1
                print(*term["coefficient"], *term["exponents"], file=out)
            print(file=out)


for rounds in (2, 3):
    record = corpus.record(f"poseidon2-rf2-rp{rounds}-s0", "goldilocks", corpus.head(), task="T-PT1")
    export(f"rp{rounds}", record, 9 + rounds, 18446744069414584321)

with (root / "research/m34-public-corpus/catalog.json").open() as records:
    line = next(line for line in records if '"sd-ellipsoid-m2@p31"' in line)
    record = json.loads(line.rstrip(",\n"))
    assert record["id"] == "sd-ellipsoid-m2@p31"
    export("ellipsoid", record, 10, 2147483647)
