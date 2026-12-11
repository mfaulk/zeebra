# #1790: support-minors linearisation with Wiedemann against the basis route, screened

Reported in
[`docs/research/1790-support-minors-screen.md`](../../docs/research/1790-support-minors-screen.md),
whose §1 is the rule, committed (`0d4e8aab`) and posted on #1790 before any count or time was read.

**Measured at:** Zeebra `7db9d35b4aa196286225ad886123dc4d07aa5ed0` (the basis route and the
calibrations, tag `measured/1790-sm-screen`) and `1d56b08c48ff0d9412bf3ce50d67761a47c5f22f` (the
prototype, tag `measured/1790-sm-prototype`), both on `main` `c425f6cf`. Apple M4 Pro laptop (10 performance and 4 efficiency cores, 48 GiB, macOS
arm64), release build with `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`,
2026-12-10. One worker, unpinned, with other agents building on the machine: every time and rate
here is a development figure, not a bench-host one.

## Files

| File | What |
|---|---|
| `counts.py` | the ladder the rule picks (`ladder`), and the linearised systems at b = 1 and b = 2 (`count`): formula counts for every row, and for rows of at most 69 unknowns the matrix built from `tools/minrank_corpus.py`'s equations, checked against the formula and at the planted point, with its rank mod p below 1,500 columns |
| `screen.rs` | the instrument, copied into `examples/` as `support_minors_screen.rs` to build: `calibrate` (the one-core sparse matrix–vector rate over GF(32003)) and `basis` (Zeebra's grevlex basis of one row in the `adaptive` and `f4` arms, one worker, checked at the planted point) |
| `run.py` | runs the ladders, one process per row, calibrations before and after, `/usr/bin/time -l` for peak RSS |
| `wiedemann.rs` | item 2's prototype, copied into `examples/` as `support_minors_wiedemann.rs`: scalar Wiedemann on AᵀDA over the exported system, the solution checked against A |
| `run_prototype.py` | exports each row's system, solves it, and checks x with `tools/minrank_pencil.py` and against the planted x* |
| `tables.py` | `tables.md` from the records, with the rule's decision |
| `counted.jsonl`, `measured.jsonl.gz`, `prototype.jsonl` | the records. `measured.jsonl.gz` ends with three lines written by hand when the run was stopped at a 30-minute cap (the note's §6): the attempt killed by PID after 68 min, the rung not started, and the "after" calibrations, run with the same binary |
| `tables.md` | generated |

## Reproduce

From the repository root:

```sh
export RUSTC_WRAPPER= CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
export CARGO_TARGET_DIR=$SCRATCH/target
cp research/1790-support-minors/screen.rs examples/support_minors_screen.rs
cargo build --release --example support_minors_screen
python3 research/1790-support-minors/counts.py count --rank-below 1500 --max-variables 69 \
  > research/1790-support-minors/counted.jsonl
python3 research/1790-support-minors/run.py $CARGO_TARGET_DIR/release/examples/support_minors_screen \
  $SCRATCH/work --commit "$(git rev-parse HEAD)" > measured.jsonl
gzip -c measured.jsonl > research/1790-support-minors/measured.jsonl.gz
cp research/1790-support-minors/wiedemann.rs examples/support_minors_wiedemann.rs
cargo build --release --example support_minors_wiedemann
python3 research/1790-support-minors/run_prototype.py \
  $CARGO_TARGET_DIR/release/examples/support_minors_wiedemann $SCRATCH/proto \
  --commit "$(git rev-parse HEAD)" minrank-sm-m7-n7-k8-r3-s1@gf32003 ... \
  > research/1790-support-minors/prototype.jsonl
python3 research/1790-support-minors/tables.py > research/1790-support-minors/tables.md
```

`run.py` has no bound beyond the engine's `max_wall_time`, which these rows overran (§6 of the
note); the full ladder ran 8 h 50 min before it was stopped.
