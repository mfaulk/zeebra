# #1936: the Gebauer–Möller update with one lcm per old element

Reported in [`docs/research/1936-pair-update-lcms.md`](../../docs/research/1936-pair-update-lcms.md).

- **Commit:** Zeebra `1844c5e9` (the arm, `m34-1936`, SHA-256 `116e57cc…e272`) against
  `2e0c4a20` (#1935's build, `m34-1935`, SHA-256 `57eeb72d…d952`, tag
  `measured/1935-f4-remainder-clocks`). Both were built `--release --features research-sigf4`
  with thin LTO and 16 codegen units, rustc 1.95.0.
- **Inputs:** the four rows of #1935's read, with the same catalog records
  (`research/1935-f4-remainder-clocks/`).
- **Machine:** Apple M4 Pro, macOS 15.7.3, unpinned, on 2026-12-12. Development figures.

## Files

| File | What |
|---|---|
| `read.jsonl.gz` | Per row, three repetitions of a staged and an unstaged run of each arm, the order alternating: `{"row", "rep", "arm", "staged", "reply"}` |
| `read.sh` | The read: `S=<scratch dir> bash read.sh` |

Every run is `m34_matrix --engine f4 --workers 1 --task gb --live-budget-mb 68720
--matrix-side 100000000 --wall-s 900`, with `--stages` on the staged runs.
