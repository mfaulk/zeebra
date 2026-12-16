# #1850: route census for `bilinear_conventional` with the generator-count clause

The finding is
[`docs/research/1850-square-bilinear.md`](../../docs/research/1850-square-bilinear.md).

**Measured at:** Zeebra `3ea369766a1fac96588701d6ff56f755fb012334` (branch
`perf/1850-square-bilinear` on `main` `3a52110c`, tag `measured/1850-square-bilinear`), `examples/m34_matrix` built
`cargo build --release --locked --features research-sigf4 -j24` with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` in an empty target directory. AMD Threadripper PRO 5995WX,
Linux 7.3.3, 2026-12-16. Nothing is solved: `m34_matrix --route-only` prints the dispatcher's
decision and features, so every line is machine-independent.

## Files

| File | What |
|---|---|
| `routes.tsv` | `research/1878-frontier-routes/census.py` over every cached catalog row at 1 and 8 workers: the 484 rows of #1999's `routes-head.tsv` plus 26 cached since (13 overdetermined Kipnis-Shamir rows among them); 14 refused, as there |
| `r-routes.tsv` | the same script over #2067's extra rows (`research/1878-r-adoption/rows.py`: Poseidon2 at KoalaBear, `gen-phosphorylation-7@p31`, 14 Kipnis-Shamir rows) at 1, 8, 16 and 32 workers |

## Reproduce

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1850 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked --features research-sigf4 -j24 --example m34_matrix
T=$CARGO_TARGET_DIR/release/examples D=research/1850-square-bilinear
python3 research/1878-frontier-routes/census.py $T/m34_matrix \
  '/buildcache/bench-jobs/*/inputs/*/record/record.json' > $D/routes.tsv
python3 research/1878-r-adoption/rows.py $CARGO_TARGET_DIR/inputs <full commit> > /dev/null
python3 research/1878-frontier-routes/census.py $T/m34_matrix \
  "$CARGO_TARGET_DIR/inputs/*/record/record.json" --workers 1,8,16,32 > $D/r-routes.tsv
```
