# #2480: the bivariate resultant route re-costed per stage, beside the default route's counts

**Measured at:** `75501094` (`resultant_recost` release binary SHA-256 `8689cd2268c31804cfbb2b067ee2899c952b318509bbf60d5fa6092b6be7bc79`),
2026-12-26, on a macOS 15.7.3 arm64 laptop (Apple M4 Pro, 14 cores, 48 GB) shared with other
agents' builds, rustc 1.95.0, `--release --features research-work` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, one worker. **Counts are
the result.** Every `*_ns` and `process_wall_s` field is a development figure kept so a reader can
see which stage a count did not explain; no timing is quoted from them as a measurement.

The note is [`docs/research/2480-resultant-recost.md`](../../docs/research/2480-resultant-recost.md).

## What a row is

One process of `examples/resultant_recost` on one (field, degree, arm). The row is two random
bivariate polynomials of total degree `d` over the field, dense in that degree
(`random_bivariate_of_total_degree`), with one common point planted by moving the constant terms;
fields `m31` (`2^31 − 1`), `goldilocks` (`2^64 − 2^32 + 1`) and `p32003`; `d = 3, 9, 27, 81`,
standing in for one to four rounds of the `3^rounds` ladder in `resultant-elimination-findings.md` §3. The
corpus slices of #2478 were not available (#2496 records that the table is owed on them).

- **eliminant**: `bivariate_resultant_reference_with` for each `DeterminantKernel`, early
  termination off and on, with the stage times and the hand counts the example's doc comment
  describes.
- **points**: `resultant_points` once, Euclidean kernel with early termination on.
- **grobner**: `solve_zero_dimensional_with_options` under `linalg::work::measure`, the default
  direct-lex strategy and grevlex-then-FGLM, with a 600 s F4 wall limit and a process timeout of
  twice that.

## What was run

```bash
export CARGO_TARGET_DIR=... RUSTC_WRAPPER=""
CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16 \
  cargo build --release --features research-work --example resultant_recost
python3 research/2480-resultant-recost/run.py \
  --example $CARGO_TARGET_DIR/release/examples/resultant_recost \
  --output research/2480-resultant-recost/records.jsonl --wall-s 600
python3 research/2480-resultant-recost/tables.py research/2480-resultant-recost/records.jsonl \
  > research/2480-resultant-recost/tables.md
cargo test --release --features research-work --example resultant_recost
```

## Files

| file | what | SHA-256 |
|---|---|---|
| `records.jsonl` | one `resultant-recost-v1` record an arm, with `argv`, `exit` and the process wall | ``b951b329c228aa4966db8af2e4a4c017a97bae165622cef07013b6fbf032d88f`` |
| `tables.md` | the tables the note carries, from `tables.py` | — |
| `run.py`, `tables.py` | the runner and the table and fit script | — |

## What did not run as planned

- The binary was built from the tree of `75501094` before two edits that do not reach it: a
  `cargo fmt` pass and an import inside the example's `#[cfg(test)]` module.
- Direct lex at `d = 27` did not finish its 300 s smoke run (pair degree 570 reached, 2 368
  matrices, `8.1e10` products observed) and the 600 s run was stopped by hand at 224 s when its
  RSS passed 30 GB, above the session's 16 GB budget; both records are kept, the stopped one
  with `status: killed` and a note. Direct lex was not run above `d = 9` otherwise.
- The dense kernel was run to `d = 81` (21.6 s a row) and not at `d = 243` (a predicted
  21 minutes a row, three fields, two early-termination settings); the Euclidean kernel and the
  half-GCD kernel, which is the same kernel below its crossover, were run at `d = 243` on `m31`
  and Goldilocks as the prediction check. `p32003` has 32 003 elements and `d = 243` needs
  118 099 consecutive abscissae, so it stops at `d = 81`.
- `run.py` was given the `d = 243` work as separate invocations (`--only`), which is why its
  default ladder is `3, 9, 27, 81`.
