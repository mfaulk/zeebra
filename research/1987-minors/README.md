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
python3 -B "$D/affine.py" "$T/pivot" >"$T/affine.md"
diff -u "$D/affine.md" "$T/affine.md"
python3 -B "$D/dense.py" "$T/pivot" >"$T/dense.md"
diff -u "$D/dense.md" "$T/dense.md"
python3 -B "$D/kernel.py" "$T/pivot" >"$T/kernel.md"
diff -u "$D/kernel.md" "$T/kernel.md"
python3 -B "$D/upper.py" "$T/pivot" >"$T/upper.md"
diff -u "$D/upper.md" "$T/upper.md"
python3 -B "$D/multiples.py" "$T/pivot" >"$T/multiples.md"
diff -u "$D/multiples.md" "$T/multiples.md"
VECLIB_MAXIMUM_THREADS=1 python3 -B "$D/linear.py" "$T/pivot" >"$T/linear.md"
diff -u "$D/linear.md" "$T/linear.md"
VECLIB_MAXIMUM_THREADS=1 python3 -B "$D/all_columns.py" "$T/pivot" >"$T/all-columns.md"
diff -u "$D/all-columns.md" "$T/all-columns.md"
VECLIB_MAXIMUM_THREADS=1 python3 -B "$D/triples.py" "$T/pivot" >"$T/triples.md"
diff -u "$D/triples.md" "$T/triples.md"
VECLIB_MAXIMUM_THREADS=1 python3 -B "$D/joint_triples.py" "$T/pivot" >"$T/joint-triples.md"
diff -u "$D/joint-triples.md" "$T/joint-triples.md"
```

The full-degree replay processes one histogram at a time. Its largest
linear block uses a 30,576 × 43,529 byte matrix. Allow at least 1.4 GB
of free space for the temporary file in Python’s temporary directory.
The analysis releases the matrix before the helper builds its pivot
basis. The 32,000-row limit applies only to linear multiples.
A second pass on unresolved constant blocks uses at most 26,000 rows
and 26,000 columns, within the same temporary space budget.

The [additional affine table](affine.md) uses all thirteen KS traces.
It includes only rows below both full-degree thresholds. The original
tables retain the full-degree results for comparison.

The [dense table](dense.md) compares both Jacobian orientations on
homogeneous 5×5 and 6×6 and affine 5×5 through the largest degree in
each trace. The largest matrix has 6,720 rows and 20,020 columns.
Allow 150 MB for the temporary matrix.

The [restricted maps](kernel.md) check all four dense affine traces.
The largest square matrix has 24,024 rows. Allow 600 MB of temporary
disk for that matrix. The full-degree witness check uses the same
helper and reads the original traces. Each rank list ends at full
rank, with the homogenizer removed first and the first ordinary
variable removed instead if needed.

The [KS upper bounds](upper.md) use the same GF(31) and binary-field
helper. Rebuild it for the sparse GF(31) affine pass, which accepts
up to 260,000 rows. Dense blocks retain the 41,000-row limit and
1.7 GB temporary matrix budget. The q column gives the
highest shifted y degree tested with the affine coefficients. Higher
degrees retain the first pass’s bound. The two smallest inputs
already have direct counts in the polynomial multiples table.
The degree tables group rows by shifted signature degree. Each uses
the trace’s final working bound. The two share columns use the
divisibility ceiling and the corresponding degree totals.

For six GF(31) inputs, `POINTS` in `upper.py` records solutions in trace
variable order. They were found by searching x assignments and solving
the resulting linear systems in y. The replay verifies each solution
from the original equations. On m7-n7-k4-r4, `all_columns.py` also
checks the upper bound against the constant pivots row by row.

The [polynomial multiples table](multiples.md) compares the degree of
each zero with the first nominal bound at which its signature appears.
Its totals for the two small inputs already include the earlier matches.
For the three kernel-column pairs, `joint.py` combines local bases in
module order. The optional second argument to `pivot.rs` names a file
for the coordinate columns. Each column uses one byte per basis vector
discovered through that column, including any new pivot. Allow 2 GB
of temporary disk for this pass, including the saved coordinates and
one local input matrix. The helper must be rebuilt for this option.

The [linear multiplier table](linear.md) uses m7-n7-k4-r5 seed 1.
Allow 2 GB of temporary disk for one set of coordinates and a projected
matrix of 1,738,222,080 bytes, plus several GB of RAM. The helper needs its optional
coordinate output for this replay too.

The [all-column table](all-columns.md) combines all equation histograms on
four GF(31) traces and one trace each over GF(16) and GF(256). Allow 3 GB of temporary disk for local coordinates and
the projected matrix. Each slice of the coordinate images uses at most
1.4 GB. For GF(31) the helper uses binary32 when the largest local rank times 900
fits within its exact integer range and binary64 otherwise. Each dot
product sums nonnegative products of residues from 0 through 30. The
reader converts each sum to an integer before combining blocks.

Rebuild `pivot.rs` before replaying the extension traces. The reader passes
`--binary 16` or `--binary 256` after the height and before the optional
coordinate path. The first q² bytes on standard input are the multiplication
table in row-major order. Columns follow in the same one-byte representation.
The projection also uses table products and XOR. These two full traces are
the slowest part of the replay.

The [five-column table](triples.md) replays just m6-n8-k5-r3 seed 2.
The ten triples run sequentially with the same per-pass disk
budget as the all-column table. Only the pivot sets are kept between
passes to bound the joint rank and deduplicate matches.

The [joint calculation](joint-triples.md) uses the same trace and baseline.
It recomputes each triple, retaining lower-degree coordinates across
passes. Allow 5 GB of temporary disk and several GB of RAM. The final
two commands above reproduce this table independently of the others.

To regenerate inputs and traces as well, use the probe revision from the note.
The temporary copy receives one logging hook and an example with the #1850 generators.
The collector accepts additional fixture names to run a subset. Each child has a
300-second limit. A timeout produces no trace in a fresh directory.

```sh
mkdir "$T/probe"
git archive 8cf91559 | tar -xf - -C "$T/probe"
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

The original traces default to GF(31). The two binary extension traces
carry a `field` tag matching the filename suffix. Their coefficients are
polynomial bit patterns, with bit i representing the coefficient of x^i.
The #1850 generator uses x⁴+x+1 for GF(16) and x⁸+x⁴+x³+x²+1 for GF(256).
The full-degree extension screen reads only support and shifted degrees.
The affine calculation uses `extension.py` for multiplication and column
elimination. Neither path sends binary coefficients to the GF(31) helper.

To replay only the two extension inputs, append
`ks-m6-n6-k5-r3-s1-gf16 ks-m6-n6-k5-r3-s1-gf256` to the collector
command and restrict the comparison loop to `"$D"/traces/*-gf*.json.gz`.
