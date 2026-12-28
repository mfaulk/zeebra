# #2561: allocation churn in the Karatsuba subproduct tree

**Measured at:** `2ac041cc` against its base `0522c732` (origin/main), and after a rebase onto
#2570's multi-modular product, `3f640a68` against `0ffe5031`. Apple M4 Pro (aarch64, 14
cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-28, `--release` (the repository's profile:
thin LTO, 16 codegen units) on both arms, one worker. Unpinned and unreserved, load average 3–4
(`records/load.txt`; 5–7 for the rebased read, `records/load-3f640a68.txt`), so these are development figures. The tags `measured/2561-karatsuba-tree`
(`2ac041cc`) and `measured/2561-karatsuba-tree-rebased` (`3f640a68`) keep the measured commits
reachable after a squash merge. The write-up is
[`docs/research/2561-karatsuba-tree-allocations.md`](../../docs/research/2561-karatsuba-tree-allocations.md).

| File | What |
|---|---|
| `records/ab.tsv` | `0522c732` against `2ac041cc`, 7 rounds of 5 timed calls, 13 jobs, arm order alternating by round |
| `records/summary.md` | the table, from `research/2549-alloc-churn/summarize.py records/ab.tsv` |
| `records/load.txt` | load averages before and after the run |
| `records/ab-3f640a68.tsv` | `0ffe5031` against `3f640a68` (after the rebase), 5 rounds, the same 13 jobs |
| `records/summary-3f640a68.md`, `records/load-3f640a68.txt` | its table and load averages |

The A/B script and the summary are #2549's (`research/2549-alloc-churn/ab.sh`, `summarize.py`),
unchanged. The jobs are the #1206 harness's dense operands (`export field=<f> primitive=<p>
n=<n>`) for `interpolate` and `multieval` over 2^64 − 59 (`p64m59`) and Mersenne-31 (`m31`) at
n = 1024, 8192 and 65 536, and `interpolate` over KoalaBear at 1024, which is below KoalaBear's
transform-tree threshold and so also takes the Karatsuba tree. Both arms' outputs were compared
byte for byte before timing (all 13 agree).

## Reproduce

```sh
export CARGO_TARGET_DIR=<scratch>
git checkout 0522c732 && cargo build --release --example univariate_primitives
cp "$CARGO_TARGET_DIR/release/examples/univariate_primitives" base
git checkout 2ac041cc && touch src/poly/univariate/*.rs
cargo build --release --example univariate_primitives
cp "$CARGO_TARGET_DIR/release/examples/univariate_primitives" new
for f in p64m59 m31; do for p in interpolate multieval; do for n in 1024 8192 65536; do
  ./base export dir=jobs field=$f primitive=$p n=$n; done; done; done
./base export dir=jobs field=koalabear primitive=interpolate n=1024
research/2549-alloc-churn/ab.sh ./base ./new 7 ab.tsv jobs/*.job
python3 research/2549-alloc-churn/summarize.py ab.tsv
```

The `touch` matters when both arms share one target directory from two checkouts: cargo otherwise
judges the second build fresh from file times and copies the first arm's binary.
