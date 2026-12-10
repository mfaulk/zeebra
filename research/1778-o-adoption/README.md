# #1778: M42 package O, the pinned read of the border ceiling

The finding is [`docs/research/m42-o-adoption.md`](../../docs/research/m42-o-adoption.md).

**Measured at:** Zeebra `610eb940653049ab18733665eb39364f039de07e` (Z0, tag `measured/1804-z0`):
package A's frozen `m34_matrix` (SHA-256 `772262ed…`), which carries #1813's
`--border-ceiling`. Both arms are that binary.

**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB),
2026-12-10 UTC, `tools/bench-job` in **dev mode beside other sessions**, 8 workers on one CCD
(the record's `lane`). Peak RSS is `solver_peak_rss_bytes`, the solver process's.

| File | What |
|---|---|
| `jobs/` | the manifests as submitted: Katsura-13 (three repetitions) and Katsura-14 (one) |
| `records.jsonl.gz`, `tables.md` | the read; `tables.md` pairs operator construction with the ceiling over without |

The manifests were derived from package A's conversion jobs and the records tabulated with
`adoption_manifest.py` and `adoption_tables.py` in `research/1805-r-adoption/`:

```sh
python3 research/1805-r-adoption/adoption_tables.py tables research/1778-o-adoption/records.jsonl.gz \
    --baseline z0-default --clock fglm.operator_construction_ns
```
