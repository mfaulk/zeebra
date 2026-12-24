# #2258: msolve's pair-count hand-over probe, traced offline

The finding is
[`docs/research/msolve-handover-probe.md`](../../docs/research/msolve-handover-probe.md).

- **What was run:** `examples/sig_f4_study.rs --engine handover-trace`, one process per row, on
  24 rows at 2^31 − 1 and one worker: Cyclic-7/8, Noon-8/9, Katsura-10/11, Eco-11/12, dense MQ
  10/11/12 at 2n equations, dense MQ at (n, m) = (8, 9), (10, 11), (10, 12), (11, 12), (11, 13)
  and (12, 14), and seven planted MinRank pencils from `tools/minrank_corpus.py`. Katsura-12 and
  Eco-13 were started and did not finish inside the 480 s a row was given; their lines say so.
- **Commit:** `cd6609ccc35d41289e9164aaac854d78a62c0af7` (tag `measured/2258-handover-probe`).
  Every record carries it and the binary's SHA-256, `aba092b5…1cf1`.
- **Build:** `cargo build --release --locked -j24 --features research-sigf4 --example
  sig_f4_study` into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, thin LTO,
  16 codegen units, rustc 1.99.1.
- **Machine:** the bench host (Threadripper PRO 5995WX), 2026-12-24 05:03–05:44 UTC, inside one
  exclusive `tools/benchlock.sh` hold, so no publication job and no compiler ran beside it. No
  CCD was reserved. The first pass (`cpu` 63 in a record) ran alone on its core; the second and
  third (`cpu` 47, the dense MQ shapes with `m` set and the 14- and 18-variable pencils) ran
  beside it on another CCD. The one-minute load average was still falling from the build during
  the first rows (`load_before`: 7.2 at Cyclic-7, 2.3 from Eco-12 on). **Every time is a
  one-worker development figure.** The counts
  (pending signatures, leads, pairs, batches) are deterministic.
- **Limits:** 60 s per solve (`--wall-s`), 480 s (first pass) or 330–400 s per row. A leg that
  stopped at the wall is scored at the wall and marked `>`.

## Files

| File | What |
|---|---|
| `run.py` | the row list and the loop; exit 0 when every row traced, 1 when one did not, 2 when it could not start |
| `runs.jsonl.gz` | one line per row: the instrument's record under `trace`, or the row's outcome |
| `summarize.py` | the rules, scored; prints `tables.md`. Exit 1 on a record with no traced row, 2 when it cannot be read |
| `tables.md` | generated: the pure routes, the rules per row, the gate, the probe's cost, every row's trace, the leg's repeated pairs, and where each seed is already a Gröbner basis |

## What a record holds

`pure` is the signature engine (`SigF4Options::default()`), conventional F4
(`F4Options::conventional()`, serial) and the dispatcher on the row, the first two timed twice
(the minimum is used). `signature_series` is a staged signature run's batches as
`[degree, entries, pending, zero_rows, wall_ns]`. `boundaries` has one entry per finished
signature degree with work left: the prefix stopped there by `sigf4::carry::prefix_seed`, the
probe (`PairQueue`'s Gebauer–Möller update over the leads of the seed, less coprime pairs, split
at the finished degree, and its time), where the dispatcher would send the seed, and a
conventional leg from the seed with its batches as `[lcm degree, pairs, basis elements before]`.
`lead_fall` is the carry route as built, at `Boundary::LeadFall`.

## Reproduction

```sh
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-2258 RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
cargo build --release --locked -j24 --features research-sigf4 --example sig_f4_study
python3 research/2258-handover-probe/run.py --bin "$CARGO_TARGET_DIR/release/examples/sig_f4_study" \
  --out runs.jsonl --work "$SCRATCH/work" --cpu 63 --wall-s 60 --row-s 480 --repeat 2
gzip -9 -n runs.jsonl
python3 research/2258-handover-probe/summarize.py runs.jsonl.gz > tables.md
```

The second and third passes were the same command with `--cpu 47` and `--rows` naming the rows
after the comment in `run.py`'s list (`mq-dense-10-s1-m12` and so on).
