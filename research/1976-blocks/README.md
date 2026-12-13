# Round boundaries in block orders (#1976)

[Research note](../../docs/research/round-block-orders.md) · [Tables](tables.md)

**Measured at:** `10e2dc885340fad15f0199b9b26c78f72c25b678`, Apple M4 Pro,
48 GiB, macOS 15.7.3 arm64, rustc 1.95.0, default features, release without LTO.
Unpinned laptop development measurements. Each call runs in a new process.

The first build uses the shipping library and an example copied from `driver.rs.in`.
`fixtures.py` preserves the campaign variable order. `collect.py` runs all splits
three times, reversing their order on the middle pass. `splits.jsonl.gz` uses
split 0 for the grevlex reference and otherwise the size of the dominant prefix.
An observer records the largest matrix by rows × columns before elimination,
and the maximum total degree of any matrix column. The pair degree is the
maximum LCM degree recorded by the engine. A run with no matrix records zeros.

The second build uses `rounds.py` in the disposable copy only. It adds a slice of
block ends to the internal order representation. Each block is compared in grevlex,
returning at the first difference. The comparator uses nonempty slices covering
the ring, so this is a lexicographic product of admissible monomial orders.
The larger order type can affect timings. `compare.py` reruns the references with
that same build and rotates the order of the arms. In `rounds.jsonl.gz`, split N
denotes one block per round and N+1 denotes the existing lex order. For MiMC the
driver checks the digest against the reference lex basis before direct extraction.
A split of 6 producing that same basis is a property of this fixture alone.

Times are in nanoseconds in the records. The tables take medians per stage and
of per-call sums independently. Digests, fixture construction, process startup
and the extra verification of any returned point are outside the clocks.
Replay committed results or rerun both stages from the checkout root.

```bash
set -euo pipefail
d=research/1976-blocks
python3 "$d/summarize.py" | diff - "$d/tables.md"
scratch=$(mktemp -d)
python3 "$d/fixtures.py" "$scratch/data"
python3 "$d/prepare.py" "$scratch/work"
export CARGO_TARGET_DIR="$scratch/work/target" CARGO_INCREMENTAL=0 CARGO_PROFILE_RELEASE_LTO=false
(cd "$scratch/work" && cargo build --locked --release --example blocks)
python3 "$d/collect.py" "$scratch/work" | gzip -n > "$scratch/splits.jsonl.gz"
python3 "$d/rounds.py" "$scratch/work"
(cd "$scratch/work" && cargo build --locked --release --example blocks)
python3 "$d/compare.py" "$scratch/work" | gzip -n > "$scratch/rounds.jsonl.gz"
python3 "$d/summarize.py" "$scratch"
```
