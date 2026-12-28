# #2549: allocation churn in half-GCD and the transform tree

**Measured at:** `8517ab4f` against its base `416e2b18` (origin/main), with the intermediate
`d70f3239` (the same branch before the shared matrix transforms), and, after a rebase, `52a1a9c7`
against `b9a2a7f6` on the four gate jobs. Apple M4 Pro (aarch64, 14
cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-27, `--release` (the repository's profile:
thin LTO, 16 codegen units) on both arms, one worker. Unpinned and unreserved, with other
agents' builds running (`records/load.txt`), so these are development figures. The tags
`measured/2549-alloc-churn` (`8517ab4f`, with `d70f3239` beneath it) and
`measured/2549-alloc-churn-rebased` (`52a1a9c7`) keep the measured commits reachable after a
squash merge. The
write-up is
[`docs/research/2549-allocation-churn.md`](../../docs/research/2549-allocation-churn.md).

| File | What |
|---|---|
| `ab.sh` | the A/B: two builds of `examples/univariate_primitives.rs` on the same jobs, arm order alternating by round |
| `summarize.py` | the table in `records/summary.md`, from a TSV `ab.sh` wrote |
| `records/ab.tsv` | `416e2b18` against `8517ab4f`, 7 rounds, 18 jobs |
| `records/ab-d70f3239.tsv` | `416e2b18` against `d70f3239`, 7 rounds, the same jobs |
| `records/ab-52a1a9c7.tsv` | `b9a2a7f6` against `52a1a9c7` (after the rebase), 5 rounds, `gcd` and `interpolate` at 65 536 over KoalaBear and Goldilocks |
| `records/summary.md`, `records/summary-*.md` | `summarize.py`'s output for each |
| `records/load.txt` | load averages before and after `ab.tsv`'s run |

The jobs are the #1206 harness's dense operands (`export field=<f> primitive=<p> n=<n>`, seeds
as #1206 set them) for `gcd`, `xgcd`, `resultant` and `interpolate` over KoalaBear and
Goldilocks at n = 8192 and 65 536, and `gcd` and `interpolate` over 2^64 − 59 at 65 536. Both
arms' outputs were compared byte for byte before timing (all 18 agree).

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
git checkout 416e2b18 && cargo build --release --example univariate_primitives
cp "$CARGO_TARGET_DIR/release/examples/univariate_primitives" base
git checkout 8517ab4f && cargo build --release --example univariate_primitives
cp "$CARGO_TARGET_DIR/release/examples/univariate_primitives" new
for f in koalabear goldilocks; do for p in gcd xgcd resultant interpolate; do for n in 8192 65536; do
  ./base export dir=jobs field=$f primitive=$p n=$n; done; done; done
for p in gcd interpolate; do ./base export dir=jobs field=p64m59 primitive=$p n=65536; done
research/2549-alloc-churn/ab.sh ./base ./new 7 ab.tsv jobs/*.job
python3 research/2549-alloc-churn/summarize.py ab.tsv
```
