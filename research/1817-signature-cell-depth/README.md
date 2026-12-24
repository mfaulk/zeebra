# #1817, step 1: products per cell in the signature engine's field reducer

The note is
[`docs/research/1817-signature-cell-depth.md`](../../docs/research/1817-signature-cell-depth.md).

**Measured at:** `e89c67fd` (tag `measured/1817-signature-cell-depth`). Counts only: nothing here
is a time or a memory figure.

Apple M4 Pro laptop, macOS 15.7.3, rustc 1.95.0, the crate's `release` profile,
`--features research-cell-depth`. The machine was shared and loaded, which a count does not see.

| File | What |
|---|---|
| `records.jsonl.gz` | One line per run of `signature_cell_depth <system> <field> [--workers N]`, 15 in all: five rows at one worker over BN254 Fr and over BLS12-381 Fr, and the five at four workers over BN254 Fr |
| `table.py` | Prints `tables.md` from the records |
| `tables.md` | What `table.py records.jsonl.gz` prints; CI's `default` research set holds the two together |

## Row names

The instrument names Katsura as #1801's instrument does, by the classical index: `katsura-12` is
`katsura::<13, _>`, 13 variables. The corpus row called `katsura-12` elsewhere in the repository
is `katsura::<12, _>`, which is `katsura-11` here. Both are in the records. `eco-12` is
`eco::<12, _>`, and `mq-dense-12` is #1801's row: 24 quadratics in 12 variables with every
monomial of degree at most two, seed 12.

## A record

`batch_elimination`, `interreduction` and `field_reducer` (the two together) each carry
`products` (`P`), `reads` (`R`), `applications` (`A`), `lane_reductions` (`R + A`),
`keeps_one_reduction_in` (`P / (R + A)`, rounded down to two places) and the reads and products
of the cells that took 0, 1, 2 to 4, 5 to 16, 17 to 27, 28 to 64, 65 to 256 and over 256 products
(`band_lower_edges`). `workers` and `cascade` are what the default route's dispatch chose.

## Reproducing

```sh
cargo test --features research-cell-depth --lib grobner::sigf4::cell_depth
cargo test --features research-cell-depth --example signature_cell_depth
cargo build --release --features research-cell-depth --example signature_cell_depth
for field in bn254 bls12-381; do
  for system in katsura-12 katsura-11 eco-12 mq-dense-12 katsura-9; do
    "$CARGO_TARGET_DIR"/release/examples/signature_cell_depth "$system" "$field"
  done
done
for system in katsura-12 katsura-11 eco-12 mq-dense-12 katsura-9; do
  "$CARGO_TARGET_DIR"/release/examples/signature_cell_depth "$system" bn254 --workers 4
done
```

The counts repeat exactly: `katsura-12` at one worker and `eco-12` at four were each run twice
and printed the same line. `katsura-12` at one worker takes about three minutes with the
instrument compiled in; every other run takes seconds.
