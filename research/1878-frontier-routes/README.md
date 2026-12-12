# M43 package R, laptop stage: the routes the frontier needs (#1878, #1895, #1850, #1858)

The finding is
[`docs/research/m43-r-frontier-routes.md`](../../docs/research/m43-r-frontier-routes.md).

**Measured at:** Zeebra `1a72874b` (on `main` `d048561f`, tag `measured/1878-frontier-routes`),
before #1906 turned `sparse_cubic` on: there `--sparse-cubic` sets it with a floor of two workers
and `--sparse-cubic-linear` adds a route. `routes-head.tsv` and `head.jsonl.gz` are at `c3ba4448`
(on `main` `275b159c`, tag `measured/1878-frontier-routes-head`), where `sparse_cubic` is the
default from one worker and `--sparse-cubic-linear` narrows it.
`examples/m34_matrix` and #1858's instrument (`research/1858-sparse-bilinear/rows.rs` copied into
`examples/` as `sparse_bilinear_rows.rs`), both `cargo build --release --locked --features
research-sigf4 -j16` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` in an empty target directory.
AMD Threadripper PRO 5995WX, Linux 7.3.3, 2026-12-12.
**Mode:** development reads. `taskset` on CPUs 40-47 and 56-63 (`bilinear.jsonl.gz`) and 48-55
(`catalog.jsonl.gz`), no reservation, the runs at once and other sessions building on the machine
(load average 25-33). A ratio is between arms interleaved in one cell; no absolute time here is a
figure to quote.

## Files

| File | What |
|---|---|
| `census.py` | the route of every cached catalog row under each switch, by `m34_matrix --route-only` |
| `routes.tsv` | its output at 1 and 8 workers: 484 rows, five arms. `refused` is a shape the harness does not build (14 rows: GF(65521), and dense MQ-18 at GF(7681) and GF(32003)) |
| `run.py` | the forced-route reads: the row lists, the arms and the loop |
| `bilinear.jsonl.gz` | Kipnis-Shamir and seeded bilinear rows through #1858's instrument, three passes concatenated: every row to `bilinear-7x7-s3-m17-d150` at three repetitions and wall 120 s; the squares and controls the same way, then the three `7x7-s3` rows at one repetition and wall 60 s; and nine sparse rows at 2 and 4 workers (CPUs 56-63, wall 60 s) |
| `catalog.jsonl.gz` | catalog rows through `m34_matrix`: Poseidon2 at KoalaBear and `gen-phosphorylation-7@p31` (three repetitions, wall 300 s), the AIR chain rows (wall 60 s; three repetitions of `f4`, `cubic`, `linear` and `both`, one of `sig` and `adaptive`, which do not finish) |
| `routes-head.tsv` | the census again at `c3ba4448` |
| `head.jsonl.gz` | at `c3ba4448`: four Poseidon2 rows at KoalaBear (`f4`, `sig`, `adaptive`, `linear`; wall 120 s) and the AIR chain rows (`f4`, `adaptive`, `linear`; wall 60 s) at 1 and 8 workers, three repetitions, CPUs 40-47. `adaptive` is the default there |
| `summarize.py` | `tables.md` from the two record files |
| `tables.md` | generated |

The first pass was stopped by hand inside `bilinear-7x7-s3-m17-d150`, whose signature arms take
20-30 s each: the attempts it had finished are kept beside a `failed` line, and the summary pools
them with the row's later single repetition. `bilinear-7x7-s3-m21-d150` was stopped unrecorded.

## Reproduction

From the repository root, on the bench host (the catalog inputs are package A's cached records):

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1878 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cp research/1858-sparse-bilinear/rows.rs examples/sparse_bilinear_rows.rs
cargo build --release --locked --features research-sigf4 -j16 \
  --example m34_matrix --example sparse_bilinear_rows
rm examples/sparse_bilinear_rows.rs
T=$CARGO_TARGET_DIR/release/examples D=research/1878-frontier-routes
G='/buildcache/bench-jobs/*/inputs/*/record/record.json'
python3 $D/census.py $T/m34_matrix "$G" > $D/routes.tsv
taskset -c 40-47 python3 $D/run.py bilinear $T/sparse_bilinear_rows > bilinear.jsonl
taskset -c 40-47 python3 $D/run.py bilinear $T/sparse_bilinear_rows --reps 1 --wall-s 60 \
  --row bilinear-7x7-s3-m17-d150 --row bilinear-7x7-s3-m21-d150 \
  --row bilinear-7x7-s3-m28-d150 >> bilinear.jsonl
taskset -c 56-63 python3 $D/run.py bilinear $T/sparse_bilinear_rows --workers 2,4 --wall-s 60 \
  --row bilinear-6x6-s1-m15-d50 ... >> bilinear.jsonl    # the nine sparse rows under 7x7
taskset -c 48-55 python3 $D/run.py catalog $T/m34_matrix "$G" --wall-s 300 \
  --row koalabear__poseidon2-rf2-rp0-s0 --row koalabear__poseidon2-rf2-rp2-s0 \
  --row koalabear__poseidon2-rf2-rp2-s1 --row koalabear__poseidon2-rf2-rp3-s0 \
  --row p31__gen-phosphorylation-7 > catalog.jsonl
taskset -c 48-55 python3 $D/run.py catalog $T/m34_matrix "$G" --wall-s 60 \
  --row babybear__poseidon2-air-chain-1 --row babybear__poseidon2-air-chain-2 \
  --arms f4,cubic,linear,both >> catalog.jsonl
taskset -c 48-55 python3 $D/run.py catalog $T/m34_matrix "$G" --wall-s 60 --reps 1 \
  --row babybear__poseidon2-air-chain-1 --row babybear__poseidon2-air-chain-2 \
  --arms sig,adaptive >> catalog.jsonl
gzip -9 -n bilinear.jsonl catalog.jsonl
# at c3ba4448, m34_matrix rebuilt:
python3 $D/census.py $T/m34_matrix "$G" > $D/routes-head.tsv
taskset -c 40-47 python3 $D/run.py catalog $T/m34_matrix "$G" --workers 1,8 --wall-s 120 \
  --row koalabear__poseidon2-rf2-rp0-s0 --row koalabear__poseidon2-rf2-rp2-s0 \
  --row koalabear__poseidon2-rf2-rp2-s1 --row koalabear__poseidon2-rf2-rp3-s0 \
  --arms f4,sig,adaptive,linear > head.jsonl
taskset -c 40-47 python3 $D/run.py catalog $T/m34_matrix "$G" --workers 1,8 --wall-s 60 \
  --row babybear__poseidon2-air-chain-1 --row babybear__poseidon2-air-chain-2 \
  --arms f4,adaptive,linear >> head.jsonl
python3 $D/summarize.py $D/bilinear.jsonl.gz $D/catalog.jsonl.gz > $D/tables.md
```
