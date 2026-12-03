# #1431: inputs with many linear generators

Evidence for [`docs/research/linear-generator-inputs.md`](../../docs/research/linear-generator-inputs.md).
Every figure is a count; nothing here was timed. **Measured at:** `17fa9f7c`
(SymbolicData) and `ec08196b` (BioModels).

| File | What it is |
|---|---|
| [`survey.py`](survey.py) | Counts the linear generators of every SymbolicData system, and writes those with 3 or more as a catalog |
| [`survey.jsonl`](survey.jsonl) | One record per system (377) |
| [`engines.jsonl`](engines.jsonl) | Counts and reduced-basis digests, as read and substituted, from #1421's `engines.py` |
| [`routes.py`](routes.py) | The route `adaptive` takes, and each forced engine's products |
| [`routes.jsonl`](routes.jsonl), [`routes-substituted.jsonl`](routes-substituted.jsonl) | Its output on both catalogs |
| [`biomodels.py`](biomodels.py) | Writes the steady states of the curated BioModels models with 5 or more linear generators as a catalog |
| [`biomodels-survey.jsonl`](biomodels-survey.jsonl) | One record per model (640), a refused one with the reason |
| [`biomodels-counts.jsonl`](biomodels-counts.jsonl) | `linear_generator_count` on the 41 systems |
| [`pairs.py`](pairs.py), [`biomodels-pairs.jsonl`](biomodels-pairs.jsonl) | Both arms on the 10 that take a substitute, with a hard time limit, and the route |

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

**Build the BioModels binaries from the tag `measured/1431-biomodels`.** Its `m34_matrix` has the 11 extra
variable widths these systems need (17 to 194, at 2³¹ − 1). `main` leaves them out, because each adds to
every build of that example (#1462).

BioModels models are CC0-1.0 (<https://www.ebi.ac.uk/biomodels/termsofuse>). Release 31's SBML archive
is 192,581,610 bytes, sha256 `b6fba03e9441157196cf566b493b64f3e2d08a07294786c672c9518a4c110532`:

```sh
curl -L -o "$SCRATCH/r31.tar.bz2" https://ftp.ebi.ac.uk/pub/databases/biomodels/releases/latest/BioModels_Database-r31_pub-sbml_files.tar.bz2
python3 $H/biomodels.py "$SCRATCH/r31.tar.bz2" $H/biomodels-survey.jsonl "$SCRATCH/bm.json"
$B/linear_generator_count --catalog bm="$SCRATCH/bm.json" > $H/biomodels-counts.jsonl
$B/linear_generator_count --substitute "$SCRATCH/bm.json" "$SCRATCH/bm-substituted.json"
python3 $H/pairs.py $B/m34_matrix "$SCRATCH/bm.json" "$SCRATCH/bm-substituted.json" > $H/biomodels-pairs.jsonl
python3 research/1421-linear-generators/engines.py table $H/biomodels-pairs.jsonl
```
