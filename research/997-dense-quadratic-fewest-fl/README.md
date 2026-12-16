# #997: dense-quadratic gate for fewest-terms + FL

Records for [`docs/research/997-dense-quadratic-fewest-fl.md`](../../docs/research/997-dense-quadratic-fewest-fl.md),
which reports them.

- **Commit:** `25a15efb` (rule v2, tag `measured/997-dense-quadratic`). `counts_v1.jsonl.gz` was taken at `afde1ec7` (rule v1, tag `measured/997-dense-quadratic-v1`); its
  shipping arms are reused for v2, whose shipping options are the same.
- **Machine:** Threadripper PRO 5995WX, unpinned, no CCD reservation, shared with other sessions:
  timings are development figures. Counts are serial and machine-independent.
- **Build:** `--release`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, rustc 1.99.1;
  `small_prime_work` with `external-runners,research-work`, `m33_qualify` with `external-runners`.

| File | What |
|---|---|
| `counts_v1.jsonl.gz` | `small_prime_work` per row, shipping and `--dense-quadratic` under rule v1 |
| `counts_v2.jsonl.gz` | the `--dense-quadratic` arm under rule v2, and both arms on rows new in v2 |
| `ab.jsonl.gz` | `m33_qualify` paired calls, `f4` against `mq-fewest-fl`, 1 and 4 workers, ABBA |
| `digests.txt` | one call per arm at 4 workers on rows the A/B does not cover |
| `scripts/` | the drivers and summaries as run; they name the session's scratch directory, so set `S` before reuse |

Inputs were written by `m33_qualify --input-only` (`scripts/gen.sh`, `scripts/to_ms.py`) and read
by `small_prime_work --input`; `mq-planted-10` comes from the corpus by name.
