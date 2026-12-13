# Small-field MQ and MinRank against grobx and msolve (#1788)

**Verdict:** pending — proposed baseline for owner review. No score yet.

**Measured at:** no timing or memory read. Declaration based on `358cf429`.

## Frozen grid

Take every combination within each line, always T-GB (reduced grevlex basis in
input variable order). Each small prime has a paired M31 (2147483647) column.

| Family | Small prime | Scored inputs per field | Smoke only per field |
|---|---:|---|---|
| Planted dense MQ, 2n equations | 31 | sig_f4_study mq-dense, n = 18, 20, 22, each with s = n and s = 178800 + n | n = s = 8 |
| Gamba MinRank | 32003 | minrank_d_3_p_2_q_Q_r_2, Q = 7, 8 | Q = 3 |
| Generated MinRank | 32003 | m5-n4-k6-r2-s1 and m6-n4-k8-r2-s1, each ks, minors and sm | m4-n4-k4-r2-s1 in all three models |

Use Gamba revision `f18c2db3a288f20f63f752b44e0171cf1cb86163`,
suffix -15 and -31 respectively. Match parameters across primes, without assuming
identical supports or integer lifts. Keep generated pencils together across models.
These are synthetic systems and fixtures. Exclude GF(2) (different Boolean task)
and binary extensions (no common grobx and msolve route, #1791).

All 28 scored rows are **development**, discovery tier. Report the six fresh MQ
seed rows separately as a seed sensitivity check. **Zero certified untouched rows.**
Under [S1](corpus-lineage.md), changing a seed cannot separate a shared support.
Keep both primes together even when zeros alter the small-prime support. The
ladder, fixtures and generated pencils have development history and we have no
audited complete exposure list for an independent draw. No tuning on fresh seeds
before baseline publication. No replacements or post-read promotions.

## Proposed bars

Use [#1351](small-prime-panel.md)'s T1 protocol with the following arms and
[M41 §6](m41-a-z0.md)'s provisional limits. Run Zeebra adaptive, grobx raw
with exact_reduction enabled, and msolve 0.11.0 exact (-l 2 -g 2), each
at 1, 8, 16 and 32 workers. Pin builds and record input identities before
launch. Use tools/bench-job publication mode on one bench host, three clean
repetitions per cell, 300 s per attempt, 1,008 planned attempts. Use median
end-to-end wall per cell and require one reduced-basis-v1 digest per row.
Keep every attempt and report flags, refusals, timeouts and errors by arm.
A mismatch invalidates the row. Incomplete cells block acceptance, including
for fastest-count selection. Report paired coverage and completion losses.

For each row divide Zeebra by the faster of grobx and msolve at one worker,
then separately at eight. For the third score first minimize each engine's
median independently over the four counts, then take the same ratio. Publish
the winning counts and engines. For **each** score require geometric mean
≤ 1.25 per family per small prime and every small-prime ratio ≤ 1.50.
Weight rows equally within family. Show M31 in parallel outside the gate,
including paired small-prime / M31 wall ratios per engine at equal counts.
No pooling that can offset an equal-count loss. Smoke runs use one worker,
one attempt per engine and no retained times, outside all scores.

## Laptop evidence

The [records and replay](../../research/1788-panel/README.md) follow declaration
`b757149a`. All 38 identities regenerated. The 10 smoke inputs produced one
matching digest each across Zeebra, grobx and msolve. This checks the input
and answer formats at small sizes only.

At GF(31), changing seeds changed the support digest at n = 18 and 20,
but left it unchanged at 22. On M31 it stayed the same at **all three**
sizes. Each new seed therefore links to development through its M31 support
and the cross-field formulation ID. Separating the fresh small-prime rows
would leak across S1 even where the small-prime supports differ.

The bench-host run and publication of all scored records remain open in #1788.
