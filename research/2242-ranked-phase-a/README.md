# #2242: the ranked cascade with phase A banded, a laptop read

The finding is [`docs/research/2242-ranked-phase-a.md`](../../docs/research/2242-ranked-phase-a.md).
Every figure here is a development figure: a macOS laptop, no pinning, no reservation.

- **Machine.** Apple M4 Pro (14 cores, 48 GB), macOS 15.7.3, rustc 1.95.0, 2026-12-22.
- **Build.** `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`,
  no feature, thin LTO, 16 codegen units.

| Arm | Tree | SHA-256 of `m34_matrix` | Flag |
|---|---|---|---|
| `main-off` | `2d4da7d0` (`main`) | `da98890a…1e61ab` | `--no-ranked-cascade` |
| `main-on` | `2d4da7d0` | the same binary | `--ranked-cascade` |
| `fix-on` | `4d21ec49` (built before that commit's doc comments were written; the code is the same) | `b034a0d7…4f726c` | `--ranked-cascade` |

- **Inputs.** The guard rows are M37's catalog, rebuilt here with
  `research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build` (SHA-256
  `6ae2ca2e…`; `catalog-digests.json` unchanged). The bilinear rows are
  `research/2156-ranked-cascade/catalog.json.gz`, unpacked.
- **Command.** `m34_matrix --catalog C --id ID --workers 8 --wall-s 900 --engine adaptive --stages FLAG`,
  one fresh process per attempt, the three arms rotated one place per repetition.
  `read.py IDS 8 REPS TAG CATALOG` is the driver as run (it expects the two binaries beside it).
- **Records.** `runs.jsonl.gz` has one line per attempt (156): row, repetition, arm, `call_ns`,
  `stages.elimination_ns`, `band_rows`, basis digest. `python3 summarize.py` prints the note's
  table and fails unless each row has one digest across its arms.
- **Not here.** The per-batch phase A and cascade clocks in the note's §1 came from a throwaway
  `eprintln!` in `engine.rs`'s `claim`, never committed.
