# Can batch growth warn of a budget stop in time to restart? (#1943)

**Verdict:** rejected. Any threshold on the tested signature forecast low enough to catch the AIR timeout would also abandon a successful MinRank solve.

**Measured at:** `98e4bd3fed819034e1fe049d50b2e043683d3a07` with the
[measurement overlay](../../research/1943-forecast/README.md), release with LTO off and
`research-sigf4`, rustc 1.95.0 on an Apple M4 Pro, macOS arm64. Eight workers,
one unpinned development run per arm. [Full tables](../../research/1943-forecast/tables.md)
and [raw calls](../../research/1943-forecast/runs.jsonl.gz).

## Decision

Keep the existing limits and static routing. The offline gate failed, so no observer
switch or restart path was added. This tests a budget warning after
[#1944](early-batch-signals.md) ruled out using the same observations to choose a winner.
It does not establish a speedup or score an adoption under [#1945](online-dispatch.md).

The AIR signature attempt finished just three matrices. After 1.836 s its strongest
warning was 0.347 of the live limit. The next degree consumed the rest of the 120 s
allowance without another completed matrix. On MinRank q=8 the score had already
reached 0.408 at batch 7, after 6.425 s. That call finished in 35.049 s. This reverses
the needed ordering even on one engine with the same 3 GB limit. Using only the
live-byte projection gives 0.347 against 0.404, and using only entry growth gives
0.333 against 0.408. Lowering the threshold cannot rescue AIR without a false alarm.

## Fixed warning

After each completed nonempty selection with work pending, compare the current
degree's peak so far to the preceding distinct degree's peak. For an observation
X, let its growth factor be `(X_now / X_previous)^(1 / degree_gap)`. Reset on a
degree decrease. Ignore a factor with a zero denominator. Use no future batches
to decide where a degree ends.

Project next-degree bytes as the current live estimate times the larger growth
factor from live bytes and matrix entries. Divide by the live budget. For
conventional F4 also project columns with their own growth factor and divide by
the column cap. Warn on the first ratio strictly above one. No family supplied
training data. Both Poseidon2 sizes use the same rule, as do all other families.
The rule sees each eligible cut, even after the first five. The halfway marks
below are retrospective measures of savings potential.

## Failure attempts

The first arm is forced directly, bypassing the dispatch rules. The two maxima
are the highest ratios before half the attempt's elapsed time and over the full
attempt. The final column is the fraction of that attempt still unspent when the
warning first fired. A warning cannot reclaim work already done.

| Input | Arm | Stop | Wall s | Halfway max | Full max | First warning s | Unspent |
|---|---|---|---:|---:|---:|---:|---:|
| sd-ellipsoid-m2, M31 | F4 | columns | 0.516 | 1.103 | 1.318 | 0.239 | 54% |
| Poseidon2 RF2 RP2 seed 0, Goldilocks | signature | live | 4.531 | 1.008 | 1.814 | 2.135 | 53% |
| Poseidon2 RF2 RP3 seed 0, Goldilocks | signature | live | 5.158 | 0.859 | 2.028 | 3.871 | 25% |
| AIR chain 1, BabyBear | signature | wall | 121.939 | 0.347 | 0.347 | — | 0% |
| bilinear-7x7-s3-m21-d150, BabyBear | signature | live | 30.438 | 0.541 | 1.317 | 26.913 | 12% |

Even with free cancellation and cleanup, adding a fresh alternate solve to
the warning time gives 2.992 s for RP2 against 5.387 s after refusal, and
27.008 s against 30.533 s on bilinear. For ellipsoid the corresponding totals
are 0.541 s and 0.818 s. The reverse restart is hypothetical, as in
[#1134](refusal-fallback.md). RP3's F4 arm ran out of time even on a fresh
budget. AIR's F4 arm completed in 1.366 s but the first attempt left no time
to start it. The same forecast on F4 alone would have interrupted that
successful AIR call after 0.813 s.

## Signature controls

| Input | Outcome | Wall s | Halfway max | Full max | First warning s |
|---|---|---:|---:|---:|---:|
| Noon-10, GF(32003) | complete | 4.191 | 0.038 | 0.074 | — |
| GamBa MinRank d=3 p=2 q=8 r=2, GF(32003) | complete | 35.049 | 0.408 | 0.464 | — |
| Eco-13, M31 | complete | 1.720 | 0.011 | 0.012 | — |
| Full MQ-15 seed 0, M31 | live stop | 46.965 | 1.485 | 1.612 | 18.578 |

The live allowance was 3 GB except 8 GB for Eco. Eco peaked at 377 MiB RSS here,
so this run gives limited evidence about high-memory completions. MQ-15 exceeded
its allowance. Its warning is **unscored** as a false alarm. The successful
[64 GiB ceiling run](m42-r-row-sized-rules.md) used a different memory policy
and cannot supply the missing tail. The AIR and MinRank conflict alone fails
the gate independently of that missing observation.
