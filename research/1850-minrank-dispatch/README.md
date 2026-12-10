# #1850: the dispatcher on bilinear inputs, on the laptop

The finding is
[`docs/research/1850-minrank-dispatch.md`](../../docs/research/1850-minrank-dispatch.md).

**Measured at:** Zeebra `9f8ad204` (sets `fit` and `heldout`), `f55be5b0` (`probe`, `control`) and
`48e433b8` (`heldout2`, and the features-only pass whose decisions the tables print), tags
`measured/1850-bilinear`, `-probes`, `-partial`, branch `perf/1850-minrank-dispatch` on `main`
`b0ee9d31`; each record carries its `commit`. `rows.rs` copied into `examples/` as
`minrank_dispatch_rows.rs`. Apple M4 Pro laptop (10
performance and 4 efficiency cores, 48 GiB, macOS arm64), release build with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, 2026-12-10. Unpinned,
with other agents building on the machine: every time here is a development figure. The arms of
one row run interleaved in one process, repetition `i` rotating the arm order by `i`.

## Files

| File | What |
|---|---|
| `rows.rs` | the instrument: the row generators (#1791's Kipnis-Shamir and dense MQ, the library's bilinear family, Katsura, Eco, msolve input files), the dispatch features at each worker count with the switch off and on, and the timed arms `f4`, `adaptive` and `sig`, each basis compared with the first arm's and a generated row's checked at its planted point |
| `run.py` | the row list (fitted, held-out and control sets) and the loop; writes `tools/minrank_corpus.py`'s msolve inputs and reads the gamba fixtures from `--gamba` (GPL-3.0, SHA-256 checked, not committed) |
| `summarize.py` | `tables.md` from `runs.jsonl` |
| `runs.jsonl.gz` | the records: one `features` line per row, count and switch setting, one `attempt` line per timed attempt; the last pass's `features` lines (at `48e433b8`) replace the earlier ones |
| `tables.md` | generated |

## Arms

| Arm | What runs |
|---|---|
| `f4` | `F4Options::default()` with `GradedEngine::Conventional`: what the shipping route runs, so the switch's route |
| `adaptive` | `F4Options::default()`: the dispatcher as shipped |
| `sig` | `sig_f4_reported` with the default `SigF4Options` on the count (parallel cascade above one worker): the signature engine forced, not option for option the engine the dispatcher configures |

The switch on (`rule`) is read as a decision only (`signature_route`), since on every row it
moves it runs the `f4` arm's call. `bilinear-7x7-s1` was abandoned after conventional F4 at one
worker ran 38 minutes on one attempt; nothing of it is recorded.

## Reproduction

From the repository root, with the gamba checkout at `f18c2db3` (its `examples/` directory) in
`$GAMBA`:

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
cp research/1850-minrank-dispatch/rows.rs examples/minrank_dispatch_rows.rs
CARGO_TARGET_DIR=$SCRATCH/t cargo build --release --features research-sigf4 \
  --example minrank_dispatch_rows
python3 research/1850-minrank-dispatch/run.py $SCRATCH/t/release/examples/minrank_dispatch_rows \
  $SCRATCH/work --gamba $GAMBA > runs.jsonl
python3 research/1850-minrank-dispatch/run.py ... --features-only >> runs.jsonl
gzip -9 -n runs.jsonl
python3 research/1850-minrank-dispatch/summarize.py runs.jsonl.gz > tables.md
```
