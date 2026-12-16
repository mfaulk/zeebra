# #1858: refitting `sparse_bilinear_conventional` on second-long rows

The finding is
[`docs/research/1858-sparse-bilinear-refit.md`](../../docs/research/1858-sparse-bilinear-refit.md).

**Measured at:** Zeebra `e8538294647264b6df1064677af3625a0ae491c4` (tag `measured/1858-band`,
on `main` `28090a83`; the library is `main`'s, the commit adds only `run.py`), #1858's instrument
(`research/1858-sparse-bilinear/rows.rs` copied into `examples/` as `sparse_bilinear_rows.rs`)
built `cargo build --release --locked --features research-sigf4 -j24` with `RUSTC_WRAPPER=""
CARGO_INCREMENTAL=0`. AMD Threadripper PRO 5995WX, Linux 7.3.3, 2026-12-16. The census is at
the refit's commit (the note's header). **Mode:** development reads. Each eight-worker lane is
pinned to its own eight CPUs (32-39, 40-47, 48-55) and each one-worker lane to one CPU (56-61),
all nine at once, no reservation, other sessions building (load average 2-24). A ratio is between
two arms interleaved in one process; no absolute time here is a figure to quote.

## Files

| File | What |
|---|---|
| `run.py` | the two sets (declared and committed before either was timed) and the loop |
| `collect.py` | appends lane outputs to the record file with the commit stamped |
| `runs.jsonl.gz` | the records: `band-fit`, then `band-heldout` (read after the refit was committed at `c31b872b`) |
| `cells.py` | cells from these records and the two earlier record files (#1866's `runs.jsonl.gz`, #1999's `bilinear.jsonl.gz`) |
| `fit.py` | scores candidate (share, ratio, variables) rules on a set of cells |
| `summarize.py` | `tables.md` |
| `tables.md` | generated: every cell with its features and each rule's decision and regret |
| `routes.tsv` | `research/1878-frontier-routes/census.py` over every cached catalog row at 1 and 8 workers at the refit |

## Reproduction

From the repository root, on the bench host:

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1858 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cp research/1858-sparse-bilinear/rows.rs examples/sparse_bilinear_rows.rs
cargo build --release --locked --features research-sigf4 -j24 \
  --example sparse_bilinear_rows --example m34_matrix
rm examples/sparse_bilinear_rows.rs
B=$CARGO_TARGET_DIR/release/examples/sparse_bilinear_rows D=research/1858-sparse-bilinear-refit
for k in 0 1 2; do   # and likewise --set band-heldout
  taskset -c $((32 + 8 * k))-$((39 + 8 * k)) python3 $D/run.py $B --set band-fit --workers 8 \
    --lane $k/3 > w8-$k.jsonl &
done
for k in 0 1 2 3 4 5; do
  taskset -c $((56 + k)) python3 $D/run.py $B --set band-fit --workers 1 --lane $k/6 > w1-$k.jsonl &
done
wait
python3 $D/collect.py <commit> runs.jsonl w8-*.jsonl w1-*.jsonl
gzip -9 -n runs.jsonl
(cd $D && python3 fit.py && python3 summarize.py > tables.md)
python3 research/1878-frontier-routes/census.py $CARGO_TARGET_DIR/release/examples/m34_matrix \
  '/buildcache/bench-jobs/*/inputs/*/record/record.json' > $D/routes.tsv
```
