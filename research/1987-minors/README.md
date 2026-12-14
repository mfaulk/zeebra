# Replaying the Jacobian-minor census

[Research note](../../docs/research/jacobian-minor-census.md) · [counts by degree](tables.md)

From the repository root, with Python 3.10+, NumPy (tested with 2.4.2) and Rust installed,
recompute the module pivots and tables from the compressed JSON traces.

```sh
D=research/1987-minors
T=$(mktemp -d)
rustc -O "$D/pivot.rs" -o "$T/pivot"
python3 -B "$D/test_minors.py" "$T/pivot"
python3 -B "$D/report.py" "$T/pivot" >"$T/tables.md"
diff -u "$D/tables.md" "$T/tables.md"
```

To regenerate inputs and traces as well, use the probe revision from the note.
The temporary copy receives one logging hook and an example with the #1850 generators.
The collector accepts additional fixture names to run a subset. Each child has a
300-second limit. A timeout produces no trace in a fresh directory.

```sh
mkdir "$T/probe"
git archive 4e73aef1 | tar -xf - -C "$T/probe"
python3 -B "$D/prepare.py" "$T/probe"
(cd "$T/probe" && CARGO_TARGET_DIR="$T/build" cargo build --locked --profile ci-release \
  --features research-sigf4 --example minor_census)
python3 -B "$D/collect.py" "$T/build/ci-release/examples/minor_census" "$T/fresh"
for f in "$D"/traces/*.json.gz; do
  gzip -dc "$f" >"$T/reference"
  gzip -dc "$T/fresh/${f##*/}" >"$T/replay"
  cmp "$T/reference" "$T/replay" || exit 1
done
```

A trace stores variable count `n`, first block length `k`, input polynomials as
lists of [coefficient, exponent vector], output basis size, total coefficient
products by shifted degree and `zeros` in settlement order. Each zero is
[zero-based generator index, coefficient products, shifted exponent vector].
For a vector e its shifted bidegree is (sum(e[:k]), sum(e[k:])). For MQ the split
is arbitrary. The `classify` function returns labels in the same order.
