# #1431: inputs with many linear generators

Evidence for [`docs/research/linear-generator-inputs.md`](../../docs/research/linear-generator-inputs.md).
Every figure is a count; nothing here was timed. **Measured at:** `17fa9f7c`.

| File | What it is |
|---|---|
| [`survey.py`](survey.py) | Counts the linear generators of every SymbolicData system, and writes those with 3 or more as a catalog |
| [`survey.jsonl`](survey.jsonl) | One record per system (377) |
| [`engines.jsonl`](engines.jsonl) | Counts and reduced-basis digests, as read and substituted, from #1421's `engines.py` |
| [`routes.py`](routes.py) | The route `adaptive` takes, and each forced engine's products |
| [`routes.jsonl`](routes.jsonl), [`routes-substituted.jsonl`](routes-substituted.jsonl) | Its output on both catalogs |

The catalogs are rebuilt, not committed. SymbolicData is CC0-1.0
([source and licence](../m34-public-corpus/README.md)). From the repository root, with
`CARGO_TARGET_DIR` set and the tarball extracted outside the repository:

```sh
curl -L https://codeload.github.com/symbolicdata/data/tar.gz/a5cdf5366150bffba22a2c91a86a012dd23831af | tar xz -C "$SCRATCH"
cargo build --release --features research-sigf4 --example m34_matrix --example linear_generator_count
B=$CARGO_TARGET_DIR/release/examples
H=research/1431-linear-inputs
python3 $H/survey.py "$SCRATCH"/data-a5cdf536* $H/survey.jsonl "$SCRATCH/linear.json"
$B/linear_generator_count --catalog sd="$SCRATCH/linear.json" --markdown
$B/linear_generator_count --substitute "$SCRATCH/linear.json" "$SCRATCH/substituted.json"
python3 research/1421-linear-generators/engines.py run --binary $B/m34_matrix --wall-s 60 \
  --as-read "$SCRATCH/linear.json" --substituted "$SCRATCH/substituted.json" --out $H/engines.jsonl
python3 research/1421-linear-generators/engines.py table $H/engines.jsonl
python3 $H/routes.py $B/m34_matrix "$SCRATCH/linear.json" > $H/routes.jsonl
python3 $H/routes.py $B/m34_matrix "$SCRATCH/substituted.json" > $H/routes-substituted.jsonl
```
