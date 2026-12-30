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

## Files

| Path | What |
|---|---|
| `build.sh` | the candidate's build |
| `build-cand.json` | the candidate's commit and SHA-256, layout 0 only (the guard screen reads no other) |
| `plan.py` | the `ab` and `prof` manifests |
| `jobs/*.json` | the manifests as submitted, named by job id |
| `tables.py` | `extract` (#2460's), `ab` (paired ratios), `prof` (kernel cycles a product) |

## Reproduce

```bash
ID=$(scripts/agent/zb-claim.sh id); R=research/2626-band-u32
research/2626-band-u32/build.sh <commit>       # then tools/pinned_store.py put, and build-cand.json
python3 $R/plan.py prof --agent "$ID" > prof.json && tools/bench-job submit --unattended prof.json
python3 $R/plan.py ab --agent "$ID" > ab.json && tools/bench-job submit --unattended ab.json
python3 $R/tables.py prof /buildcache/bench-jobs/<prof>
python3 $R/tables.py extract /buildcache/bench-jobs/<ab> --out $R/records.jsonl.gz
python3 $R/tables.py ab $R/records.jsonl.gz
```
