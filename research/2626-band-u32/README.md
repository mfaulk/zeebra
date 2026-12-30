# #2626: 32-bit Shoup-reduced band cells against Z0 (M48 P, the build)

The note is [`docs/research/2626-band-u32.md`](../../docs/research/2626-band-u32.md). M48 package
P's one build ([`MILESTONE-PRODUCT-RATE.md`](../../docs/MILESTONE-PRODUCT-RATE.md) §3 P), chosen by
#1970's attribution ([`1970-product-attribution.md`](../../docs/research/1970-product-attribution.md)):
the band kernel's cells as `u32` in [0, p) by Shoup's precomputed quotient, in place of `u64`
cells kept below a bound.

- **Z0:** `m34_matrix` at tag `v0.12.0` (`8c8b6836`), SHA-256 `a4b53f90…dcae387`, from the
  pinned store (`research/2624-baseline/build-z0.json`).
- **Candidate:** `m34_matrix` at the commit `build-cand.json` names, built by `build.sh` (`git
  archive`, `--release --locked -j24`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, empty target
  directory, under `tools/bench-job build-lock`) and put in the pinned store.
- **Machine:** the bench host (Threadripper PRO 5995WX), CPUs 8–39 (CCDs 1–4), dev mode.

## What happened to the plan

- The first build's profile (`prof-6c3b07de653a`, read with `build-cand-v1.json` in place) put the
  kernel at 1.41 cycles a product against Z0's 1.17; its `ab` job (`2c7a1c917277`) and an
  eight-row profile (`ef80583e8bed`) were cancelled before any attempt, and the second build
  (aligned dense pairs) replaced it. Its profiles are kept under `work-2626/v1/` on the host.
- The second build stayed above Z0 (1.38), so no guard screen was read: the code is reverted and
  a screen would gate nothing.
- The `prof` job re-reads `prof-z0` each time it runs; `tables.py prof` reads the latest files.

## Files

| Path | What |
|---|---|
| `build.sh` | the candidate's build |
| `build-cand.json` | the measured candidate (`91dd73d6`, tag `measured/2626-band-u32`): commit and SHA-256, layout 0 |
| `build-cand-v1.json` | the first build (`478dbc3d`, tag `measured/2626-band-u32-v1`), profiled only |
| `plan.py` | the `ab`, `prof` and `prof8` (`--band-width 8`) manifests |
| `jobs/*.json` | the manifests as submitted, named by job id |
| `tables.py` | `extract` (#2460's), `ab` (paired ratios), `prof` (kernel cycles a product) |

## Reproduce

```bash
ID=$(scripts/agent/zb-claim.sh id); R=research/2626-band-u32
research/2626-band-u32/build.sh <commit>       # then tools/pinned_store.py put, and build-cand.json
python3 $R/plan.py prof --agent "$ID" > prof.json && tools/bench-job submit --unattended prof.json
python3 $R/plan.py prof8 --agent "$ID" > prof8.json && tools/bench-job submit --unattended prof8.json
python3 $R/plan.py ab --agent "$ID" > ab.json && tools/bench-job submit --unattended ab.json
python3 $R/tables.py prof /buildcache/bench-jobs/<prof>
python3 $R/tables.py extract /buildcache/bench-jobs/<ab> --out $R/records.jsonl.gz
python3 $R/tables.py ab $R/records.jsonl.gz
```
