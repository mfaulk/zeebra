# Constraint structure census (#1977)

[Findings](../../docs/research/constraint-structure.md) and [55-row table](table.md).

**Measured at:** `e5f42cb2`, Apple M4 Pro, macOS arm64, rustc 1.95.0, Python 3.14.2.
One unpinned Python process. The exporter uses the default features and a debug library
without debug symbols. Export binary SHA-256
`952f7da97a24fb8d45772e3ba5f7a16fa63ddcb51319db34985784ff8c2acc01`.
Sparse text SHA-256 `4257c5c049e5065a1e7472d860c90c4b7a34fc0cbe2fb268bb2785958092d825`.

Follow the [fixture instructions](../../tests/fixtures/air/README.md) at Plonky3
`0d803737b681774186cd283b1fd2d8e493655c82` with `--poseidon2`. Set `D` to the output
directory. From the Zeebra root run

```sh
work=$(mktemp -d)
d=research/1977-structure
CARGO_TARGET_DIR="$work/target" CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 \
  cargo build --lib --locked
rustc --edition=2021 "$d/export.rs" --extern zeebra="$work/target/debug/libzeebra.rlib" \
  -L dependency="$work/target/debug/deps" -o "$work/dump"
"$work/dump" "$D" > "$work/terms"
python3 "$d/test_census.py"
python3 "$d/test_census.py" --audit < "$work/terms"
python3 "$d/census.py" < "$work/terms" > "$work/table.md"
```

The exporter reads the four R1CS and seven ACIR fixtures over BN254 Fr, the four
halo2 layouts over Pallas Fq and the five AIR exports with the shapes and fields
in `tests/air.rs`. It checks the sparse products against `Ccs::expand_within` on
all 20. For the wide chains it uses the same public bindings as `examples/air_chain.rs`.
It prints a header with one label per variable, then one line per equation with
space-separated terms. A term gives the coefficient followed by zero-based variable
indices repeated according to exponent, separated by commas. The Python reader drops
empty equations. The permutation rows use `tools/permutation_corpus.py` directly.

## Reading the table

- V, G and T count variables, nonzero generators and merged terms. L counts affine
  generators. Pivots counts choices of a variable in one affine generator.
  Min and max T are whole-system upper bounds across these individual choices.
  Remove that generator, retain untouched terms, and replace each power e of the
  pivot by at most C(r+e−1,e) terms for r remaining terms in the definition.
  A zero replacement removes all touched terms. No substitutions are performed.
- Unique nonlinear counts variables with a bare linear term in exactly one eligible
  equation, whose remainder is nonlinear and free of that variable. No growth counts
  those whose single-step term bound is at most T. Neither implies a degree bound.
- CC counts components on used variables. W gives greedy minimum-degree elimination
  width of the primal graph with fill edges and ties by variable index. The offline
  bit-set computation runs to completion without the planner's work cutoff. Unused,
  once and twice count variables by the number of distinct generators containing them.
- Classes preserve coefficients exactly. AIR and halo2 subtract the minimum trace
  row of each polynomial from every trace coordinate, retaining column identities.
  Public, instance and lookup auxiliary identities stay fixed. R1CS and ACIR allow
  arbitrary variable renaming within a generator. Enumeration within tied occurrence
  signatures is exact and can be factorial on symmetric inputs. Permutation controls
  count identical polynomials with variable identities fixed.
- Blocks gives block sizes in first-occurrence order. Trace rows form blocks with
  one extra block for fixed identities when present. Poseidon2 uses kept inputs,
  one block per partial round and the last full round's auxiliaries. MiMC uses one
  variable per round. Unstructured R1CS and ACIR use one block. Cross counts generators
  touching multiple blocks. These are candidate partitions, with no homogeneity claim.
- Times are microseconds for one run after parsing. Graph includes scopes and incidence,
  fill includes both pivot scans, patterns includes blocks and classes. Solve gives
  historical Zeebra point pipeline total time where available in the selected records.
  [M42 A](../1804-z0/README.md) at `610eb940` supplies accepted complete 16-worker
  medians and the eight-worker MiMC R8 no-point decision. [AIR](../1855-grobx-air-chain/README.md)
  supplies the 16-worker forced F4 route reads from `routes-pipeline.jsonl.gz`.
  A dash means no matching measurement or no pivot. These host readings and the
  laptop's Python costs cannot establish a production overhead ratio.
