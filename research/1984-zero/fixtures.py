"""Export both permutation models without reordering variables."""
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "tools"))
import permutation_corpus

data = Path(sys.argv[1])


def export(name, record, n):
    with (data / name).open("w") as out:
        for equation in record["equations"]:
            for term in equation:
                assert len(term["exponents"]) == n and len(term["coefficient"]) == 1
                print(*term["coefficient"], *term["exponents"], file=out)
            print(file=out)


for tag, field, width in (("g", "goldilocks", 9), ("k", "koalabear", 18)):
    for rounds in (2, 3):
        shape = f"poseidon2-rf2-rp{rounds}-s0"
        record = permutation_corpus.record(shape, field, permutation_corpus.head(), task="T-PT1")
        export(f"{tag}{rounds}", record, width + rounds)

export("k2s6", permutation_corpus.record("poseidon2-rf2-rp2-s6", "koalabear",
                                         permutation_corpus.head(), task="T-PT1"), 20)
