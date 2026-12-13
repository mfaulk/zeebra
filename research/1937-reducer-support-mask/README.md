# #1937: a support mask for the reducer search

Reported in [`docs/research/1937-reducer-support-mask.md`](../../docs/research/1937-reducer-support-mask.md).

- **Commit:** Zeebra `d5caba81`, one `m34_matrix` binary (SHA-256 `5a5d0091…fe56`) for both arms:
  `F4Reduction::reducer_support_mask` on (the default) and off (`--no-reducer-support-mask`).
  Built `--release --features research-sigf4` with thin LTO and 16 codegen units, rustc 1.95.0.
- **Inputs:** the four rows of #1935's read, with the same catalog records
  (`research/1935-f4-remainder-clocks/`).
- **Machine:** Apple M4 Pro, macOS 15.7.3, unpinned, on 2026-12-12. Development figures.

## Files

| File | What |
|---|---|
| `count.jsonl.gz` | One `--divmask` reply per row: the probe's counts of what each mask would decide |
| `read.jsonl.gz` | Per row, three repetitions of a staged and an unstaged run of each arm, the order alternating: `{"row", "rep", "arm", "staged", "reply"}` |
| `read.sh` | The read: `S=<scratch dir> bash read.sh` |

Every run is `m34_matrix --engine f4 --workers 1 --task gb --live-budget-mb 68720
--matrix-side 100000000 --wall-s 900`.
