# Multigraded census and Hilbert replay (#1986)

[Findings and model](../../docs/research/multigraded-hilbert-census.md).
The example at `1deaead3` uses conventional grevlex F4 over GF(32003). Each
block is a consecutive pair of variables. For each shape, every equation
uses all monomials of that multidegree with independent draws from 1 to
32002 using the locked rand version. There are k + 1 equations for k blocks.
Seeds 1, 2 and 3 are controls on coefficient sensitivity.

## Reproduce from the repository root

Set a private `CARGO_TARGET_DIR` outside the checkout. Only counts are compared.

```sh
set -e
mkdir -p "$CARGO_TARGET_DIR"
D=research/1986-multigraded
cargo run --locked --example multigraded_census > "$CARGO_TARGET_DIR/cases.jsonl"
cmp "$D/cases.jsonl" "$CARGO_TARGET_DIR/cases.jsonl"
python3 -B "$D/test_hilbert.py"
python3 -B "$D/report.py" > "$CARGO_TARGET_DIR/predictions.tsv" 2> "$CARGO_TARGET_DIR/tables.md"
diff -u "$D/predictions.tsv" "$CARGO_TARGET_DIR/predictions.tsv"
diff -u "$D/tables.md" "$CARGO_TARGET_DIR/tables.md"
```

The replay uses Python 3.10 or later and the standard library. An unsuccessful
report writes its error to stderr. Check the exit status before using the table.

## Records

- `cases.jsonl` holds the seed, generating multidegree, exponent vectors in
  coefficient order, coefficient rows, sorted final leading exponents and
  each block as `[batch, total_degree, rows, columns, ...multidegree]`.
- `predictions.tsv` has one row per queried multidegree. `before` counts
  standard monomials for leads of strictly lower total degree. `hilbert`
  counts them for the full leading ideal. `predicted` and `observed` count
  new minimal leading monomials. The grid includes all nonnegative shifts
  of the generating degree of total size at most six. Later rows cover
  every other multidegree represented by a minimal lead.
- [tables.md](tables.md) summarizes each run. An error means the forecast
  differs from the observed count. The later sample cannot measure false
  positives at multidegrees with no leads. The last column sums the
  forecast and observations over the queried rows.
