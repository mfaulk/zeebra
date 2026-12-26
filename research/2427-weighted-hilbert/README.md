# Weighted Hilbert series on weighted complete intersections (#2427)

[Note](../../docs/research/2427-weighted-hilbert.md) · [Tables](tables.md)

**Measured at:** `96a26a3f6b551839853265e4650e8bff10d2c61c`, Apple M4 Pro, 48 GiB, macOS 15.7.3
arm64, rustc 1.95.0, default features, `--release`. Singular 4.4.1 from Homebrew. Every figure
is a count; no timing or memory figure is recorded.

`examples/weighted_hilbert_study.rs` generates 60 instances over GF(2³¹ − 1): ten weight and
degree vectors, each as weighted-homogeneous forms and with all lower weighted degrees added,
three seeds each. On each it runs conventional F4 under grevlex and under the weighted order with
reverse lexicographic ties, converts both bases to lex, and asks Buchberger, the signature engine
and the adaptive dispatch for the weighted basis. Its output is a stream of JSON objects.

- `runs.json.gz` is that output with the polynomial texts removed by `compact.py`. The full
  output is 188 MB, nearly all of it bases as text.
- `summarize.py` checks each row's dimensions, numerators and engine agreements and prints
  `tables.md`.
- `check_singular.py` recomputes each instance in Singular under `wp(w)` and compares ideal
  membership, the leading ideal, `vdim` and the weighted numerator from `hilb(G, 1, w)`. It
  needs the full output. `singular.txt` is its result at the commit above: 60 of 60 agree.

From the repository root:

```bash
set -euo pipefail
d=research/2427-weighted-hilbert
python3 "$d/summarize.py" | diff - "$d/tables.md"
scratch=$(mktemp -d)
cargo run --release --example weighted_hilbert_study > "$scratch/full.json"
python3 "$d/compact.py" "$scratch/full.json" | gzip -9 | cmp - "$d/runs.json.gz" || echo "records differ"
python3 "$d/check_singular.py" "$scratch/full.json" | diff - "$d/singular.txt"
```
