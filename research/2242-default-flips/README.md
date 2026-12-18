# #2242 / #2244: guard read of the default flips

The finding is [`docs/research/2242-2244-default-flips.md`](../../docs/research/2242-2244-default-flips.md).
Job `30505cd9c6ed` ran on 2026-12-18 05:32–07:59Z under a reservation of CCDs 1–4: 600 attempts,
1 flagged, 1.95 h of child wall.

| Arm build | Commit | SHA-256 of `m34_matrix` |
|---|---|---|
| `main-off` | `59b549c518609f512615e6299ce4c828aac76d4f` (`measured/2244-main-off`) | `73a1a36c82d322b0403ee33b63d9a54a8a471c1a978f12ee89e2ceae5c7afa23` |
| `flipped` | `0e1c5db9ea5efca9d0dbe5879847839cb3afea98` (`measured/2244-flipped`) | `f5931cce31b12b658f90574111cbbcffe1a2906ece1b2ac92692dbdcf97ecd9e` |
| Z0 (pinned) | `9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` (`measured/1908-z0`) | `61f7bcd6325621e30eeca157622b8a718949c6ef24d688bff03cd03929e4da36` |

- `build.sh ARM COMMIT` builds one arm from a `git archive` into an empty target directory and
  writes `build-ARM.json`.
- `plan.py` writes the manifest. `job-30505cd9c6ed.json` is the manifest as submitted.
- `tables.py extract` (#2018's) writes `records.jsonl.gz`, and `tables.py tables` writes `tables.md`.

```bash
python3 research/2242-default-flips/tables.py extract /buildcache/bench-jobs/30505cd9c6ed --out research/2242-default-flips/records.jsonl.gz
python3 research/2242-default-flips/tables.py tables research/2242-default-flips/records.jsonl.gz > research/2242-default-flips/tables.md
```
