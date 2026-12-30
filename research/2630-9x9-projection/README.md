# #2630: M48 N, a projection for bilinear 9x9 at BabyBear

The note is [`docs/research/m48-n-9x9-projection.md`](../../docs/research/m48-n-9x9-projection.md);
the plan is `docs/MILESTONE-PRODUCT-RATE.md` §3 N.

- **Tree:** tag `v0.12.0`, `8c8b6836a0e582c626f75b365193806cadbd0fe6`, M48's Z0. Its `m34_matrix`
  (SHA-256 `a4b53f905b4ed8bc9d53fcca1ea6c62343de1758d41ba101945d6bb67dcae387`) came from the pinned
  store and was not rebuilt. No flag: the ranked cascade on bilinear input and the second lane are
  its defaults.
- **Inputs:** the 8x8 record of #2460 (`ee00d7f2…`) and the 9x9 record M43 F and M44 read
  (`eae90fb7…`, pinned for this read). Both are in the pinned store.
- **Machine and mode:** the bench host (Threadripper PRO 5995WX), `tools/bench-job` publication
  mode, CPUs 8–39 (CCDs 1–4, reserved by the drain), 32 workers, one attempt an arm, unattended.

## What ran

Job `eac997891b5c`, 2026-12-30 01:42–02:16 UTC, both attempts clean: `b8` complete in 496.2 s
(digest `b7363eee…`), `b9` stopped by its wall at 1,503.8 s with degree 10 open. 0.56 h of child
wall.

## Files

| File | What |
|---|---|
| `plan.py`, `jobs/probe.json` | the job, declared and pushed before its first attempt: `b8` (8x8 to completion, #2460's scored line) and `b9` (9x9 under a 1,500 s wall), both `--stages --heartbeat` |
| `extract.py`, `batches.json` | the per-batch rows of the attempts the model reads: M44's 9x9 and 8x8 (#2137), M46 C's 8x8 development pair (#2457) and this job |
| `model.py`, `model.md` | the model of #2137 §8.3 re-run with the 0.12.0 tree's 8x8 rates, the probe's correction and the peak (`model.py --markdown > model.md`) |

## Reproduce

```bash
research/2630-9x9-projection/plan.py --agent "$(scripts/agent/zb-claim.sh id)" > research/2630-9x9-projection/jobs/probe.json
tools/bench-job submit --unattended research/2630-9x9-projection/jobs/probe.json
research/2630-9x9-projection/extract.py > research/2630-9x9-projection/batches.json
research/2630-9x9-projection/model.py --markdown > research/2630-9x9-projection/model.md
```
