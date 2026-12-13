# #1935: conventional F4's remainder, clocked

Reported in [`docs/research/1935-f4-remainder-clocks.md`](../../docs/research/1935-f4-remainder-clocks.md).

- **Commit:** Zeebra `2e0c4a20` (the arm) against its parent `9b61b171` on `main` (the
  control). Both `m34_matrix` binaries were built `--release --features research-sigf4` with
  thin LTO and 16 codegen units, rustc 1.95.0. SHA-256: arm `57eeb72d…d952`, control
  `19b6a7a1…35cf`.
- **Inputs:** the AIR chain records `poseidon2-air-chain-1@babybear` and `-2`, as in #1909
  (`research/1909-air-chain-attribution/README.md`). `katsura-11@m31` and
  `mq-dense-16-s16@m31` were made by `records.py`, which builds a record from
  `sig_f4_study --input-only` the way `tools/campaign_manifest.py` builds a `sig_f4_study` row
  (`catalog-extra.json.gz`).
- **Machine:** Apple M4 Pro, macOS 15.7.3, unpinned, on 2026-12-12. Development figures.

## Files

| File | What |
|---|---|
| `staged.jsonl.gz` | Two `--stages` replies of the arm per row: `{"row", "rep", "reply"}` |
| `control.jsonl.gz` | Three interleaved pairs per row with stages off, arm then control: `{"row", "rep", "arm", "reply"}` |
| `read.sh` | The read: `S=<scratch dir> bash read.sh`, with the two builds under `$S/tgt-1935` and `$S/tgt-main` |
| `records.py` | The two extra catalog records: `python3 records.py <repo> <sig_f4_study> <out.json>` |
| `catalog-extra.json.gz` | Its output |

Every run is `m34_matrix --engine f4 --workers 1 --task gb --live-budget-mb 68720
--matrix-side 100000000 --wall-s 900`.
