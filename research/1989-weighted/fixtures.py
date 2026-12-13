"""Export the catalog equations and the round model without reordering variables."""
import json
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tools"))
import permutation_corpus

data = Path(sys.argv[1])
data.mkdir()


def export(name, record, n):
    with (data / name).open("w") as out:
        for equation in record["equations"]:
            for term in equation:
                assert len(term["exponents"]) == n and len(term["coefficient"]) == 1
                print(*term["coefficient"], *term["exponents"], file=out)
            print(file=out)


names = {f"sd-ellipsoid-{suffix}@p31" for suffix in ("2", "4", "m2")}
with (root / "research/m34-public-corpus/catalog.json").open() as catalog:
    for line in catalog:
        if '"sd-ellipsoid-' in line:
            record = json.loads(line.rstrip(",\n"))
            if record["id"] in names:
                names.remove(record["id"])
                export(record["id"].split("@")[0], record, 10)
assert not names
export("mimc", permutation_corpus.record("feistel-mimc-r5", "w59", permutation_corpus.head()), 5)
