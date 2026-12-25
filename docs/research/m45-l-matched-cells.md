# M45 L: the comparand arms of the matched 32-worker cells (#2278)

**Verdict:** pending: comparand side only. Of the three matched cells, grobx 0.202.2 at 32 workers stops at the selected tier's wall on one, Feistel-MiMC r10 at w59 (lex), a `timeout` with its solve not returned, and completes the other two: bilinear 8×8 at Goldilocks in 9,578.8 s and the lex basis of the D = 16,807 point cell in 8,539.1 s, from which one verified point is read. msolve 0.12.0 refuses all three fields, so grobx is the only applicable comparand. Feistel-MiMC r10 is therefore the one cell still eligible to be a lead; the other two can be ratios. Zeebra's arms are pending and nothing here is a lead yet.
**Status:** M45 package L, comparand half, 2026-12-25. Zeebra's arms run on the final no-flag tree after #2277 and are not in this note; neither are the returned-hours cells (MQ-16).
**Measured at:** runner `lex_arm.py` at `e1933dcf2c1db772011e83e2c65398bfe288e16f` (SHA-256 `63bfe971…60c5`); `comparand_arm` built at `559a2b7f` (SHA-256 `7256d4c4…548e`); grobx 0.202.2 `4062aef6b7e226675071e2732f1f9d59ed50969d` through the scored driver of #2304 (SHA-256 `eba286ec…456d`); msolve 0.12.0 (SHA-256 `dd49faeb…242f`). Bench host, `tools/bench-job` publication jobs `0a5174d0cd38`, `6e6aea9518de` and `64f3f752d8ce`, CPUs 8–39 under the exclusive benchlock, 2026-12-24 and 2026-12-25. Nothing was built for this study.
**Issue:** #2278; plan [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 L and §4; baseline [`m45-a-baseline.md`](m45-a-baseline.md). Records: [`research/2278-matched-cells/`](../../research/2278-matched-cells/README.md).

## 1. What a lead needs, and what was run

A lead is a verified Zeebra completion on a cell where every applicable comparand records a time
or memory stop at the same worker count and tier. This note supplies the comparand half at the
selected tier: 32 workers, a 13,920 s wall on the comparand's own solve (#2163), 450 s of output
grace, 256 GiB. Each (cell, comparand) pair had one attempt. A completion is a result and was not
rerun.

msolve is not applicable on any of the three cells. Both fields exceed its bound: Goldilocks is
2^64 − 2^32 + 1 and w59 is 2^64 − 59, and msolve 0.12.0 requires a characteristic below 2^62. The
binary says so on the Feistel-MiMC and bilinear inputs (`characteristic must be < 2^62`, exit 1,
with and without `-g 2`) and the adapter refuses all three records with
`characteristic<4611686018427387904`. Those are development probes on unreserved CPUs. The
bilinear job listed the two msolve arms as cells; the job's aggregate wall refused to start them
after the grobx cell, and they were not resubmitted, since a refusal carries no timing.

## 2. Outcomes

| Cell | Task | Comparand | Outcome class | Solve s | Peak RSS | Digest or stop reason |
|---|---|---|---|---:|---:|---|
| Feistel-MiMC r10, w59 (`feistel-mimc-r10@w59`) | lex basis (`T-GB-conv`) | grobx 0.202.2 | `timeout` | none (stopped at 13,920) | 11.89 GiB | supervisor stopped it at the wall, `solve_returned: false` |
| | | msolve 0.12.0 | not applicable | | | characteristic ≥ 2^62 |
| Bilinear 8×8, Goldilocks (`bilinear-8x8-s1@goldilocks`) | grevlex basis (`T-GB`) | grobx 0.202.2 | `completed` | 9,578.8 | 16.79 GiB | `basis_reduced_v1` `91fbdf8d176d751eaef8b5c0894f0e8be0bffdfb89e6080e8ea040f0f5987957` |
| | | msolve 0.12.0 (both arms) | not applicable | | | characteristic ≥ 2^62 |
| Point, D = 16,807 (`pt-poseidon2-rf2-rp3-s0@goldilocks`) | lex basis, then one point (`T-PT1`) | grobx 0.202.2 | `completed` | 8,539.1 | 12.17 GiB | basis text SHA-256 `39b4140d198bcb207439366d2f613c5d1841d69062e24448facf696fe010e72a`; one verified point |
| | | msolve 0.12.0 | not applicable | | | characteristic ≥ 2^62 |

All three attempts are clean under `bench-job`'s contamination rule (0 flagged, no compiler, no
other bench job). Solve seconds are the engine's own `solve_ns`; the process walls are 13,921.3 s,
9,743.7 s and 8,539.2 s, 8.95 h of child wall in all against a 14 h cap.

- **Feistel-MiMC r10.** The driver announced `solve_started` and never `solve_returned`. It ran
  one thread for the whole wall in every sample taken (eight, 1,832 s to 13,878 s into the run),
  with RSS rising steadily. The record is a time stop, the only class that leaves a cell
  lead-eligible.
- **Bilinear 8×8.** The digest equals the one Zeebra's selected arm recorded on this row in M43
  (`research/1910-frontier/records.jsonl.gz`, 11,845 elements), so the two engines agree on the
  basis. That earlier Zeebra row is not the matched arm of this package.
- **Point.** grobx's report shows two grevlex runs of about 366 s each, the first ending in an
  FGLM `overflow` verdict, then a 7,805.5 s change of order at staircase 16,807. The reply's lex
  basis has 12 elements. Reading the point from it took under a second (parse 0.45 s, roots 0.37 s,
  check 0.11 s; a development read on unreserved CPUs, outside the arm's clock):
  `point_pipeline.py`'s extraction found one candidate, the `poseidon2-goldilocks-rf2-rp3`
  verifier accepted it and rejected its mutations. Whether it is the point Zeebra returns was not
  compared: the committed Zeebra records do not carry the point.

## 3. Why a second runner

`comparand_arm` reads the grevlex basis of a `T-GB` row and refuses any other. The two lex cells
ran under `research/2278-matched-cells/lex_arm.py`, which applies the same #2163 rule to grobx's
lex request: the request sets `announce_solve`, the supervisor kills a solve that has not returned
at the wall (`timeout`) and gives one that has returned the output grace. Its record is
`lex-arm-2278-v1` with `comparand-arm-v3`'s outcome classes. M44's grobx row on Feistel-MiMC was a
job-wall kill with no reply, which that rule reads as unattributed; this attempt replaces it.

## 4. What remains

- Zeebra's arms on all three cells, at 32 workers and the same tier, on the final no-flag tree
  after #2277. Only Feistel-MiMC r10 can become a lead, and only if that arm completes and
  verifies. The other two cells give ratios against 9,578.8 s and 8,539.1 s.
- The returned-hours cells (MQ-16), which are outside this half.
