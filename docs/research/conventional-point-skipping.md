# Does randomized zero skipping pay on conventional F4 point tasks? (#1984)

**Verdict:** rejected. Only Poseidon2 with three partial rounds at KoalaBear met the 0.80 time ratio. Two point-bearing inputs were required.

**Measured at:** `5fd8935b`, Apple M4 Pro, macOS 15.7.3 arm64, rustc 1.95.0
release without LTO, eight forward workers. Unpinned laptop development runs.
[Records and replay](../../research/1984-zero/README.md) ·
[Counts](../../research/1984-zero/tables.md) · [Timings](../../research/1984-zero/timings.md)

[The M36 comparison](m36-point-solving.md) had a faster signature engine on
the exact side. Here both arms use conventional grevlex F4, adaptive FGLM and
the same point search. The screened arm enables `SolveOptions::monte_carlo`
and pays for an exact rerun on any unverified outcome.

## How much forward work ends at zero?

Use [the reference trace](f4-tracing.md) on each live matrix. Start with
reducer pivots, reduce pair rows in matrix order and charge each subtraction
the number of entries in its pivot. Sum products across batches before
dividing. This measures the share on rows whose final residual is zero.
The parallel kernel can choose different pivots. Screening still has to
test combinations, and the trace excludes symbolic work, conversion and
root search. The share is an opportunity estimate, not a wall-time saving.

AIR chain 1 over BabyBear stops at this screen. Its 120 zero rows out of 2,254
pair rows account for 1,176,134 of 6,088,573 products (19.317%), below 20%.
Every Poseidon2 input clears 98%, including the seed-6 positive control (`koalabear-point-seeds.md`, moved out in #2534)
added because KoalaBear's two-partial-round seed 0 has no base-field point.

## Time to a verified point

All rows use two full rounds. Times are arithmetic means over all paired
attempts in seconds. The ratio is screened including fallback divided by exact.
Each arm verified a point on every trial on these four inputs.

| Field | Partial rounds | Input seed | Zero products | Screened hits | Exact | Screened | Ratio |
|---|---:|---:|---:|---:|---:|---:|---:|
| KoalaBear | 2 | 6 | 98.040% | 5/5 | 0.476 | 0.431 | 0.907 |
| KoalaBear | 3 | 0 | 98.284% | 5/5 | 4.786 | 3.345 | 0.699 |
| Goldilocks | 2 | 0 | 98.421% | 5/5 | 2.357 | 2.242 | 0.951 |
| Goldilocks | 3 | 0 | 98.722% | 3/3 | 358.967 | 302.142 | 0.842 |

The basis stage explains the one qualifying result. On KoalaBear at three
partial rounds it falls from 3.26 to 1.82 s with about 1.53 s elsewhere.
At the same round count on Goldilocks the basis falls from 146.77 to 89.11 s,
but the remaining stages still cost over 212 s. The last row was extended
from one pair to three after the first read came close to the threshold.

Following [#1995](https://github.com/mfaulk/zeebra/issues/1995), estimate restart
time as total time spent divided by verified successes on a fixed input.
With no observed failures on positive inputs this equals the reported mean.
Fresh solver seeds vary within a fixed instance. The 95% Wilson intervals
for the observed hit rates are wide (57–100% for five hits, 44–100% for three).
These samples cannot establish near-certain success. There was no wall deadline,
so a deadline penalty is undefined. The timing table itemizes verification.

**Negative control.** On KoalaBear at two partial rounds, seed 0, all five
screened attempts were unknown. All five exact reruns certified no base-field
point. Mean time to that answer rose from 0.476 to 0.908 s (1.906×).
Time to a verified point is undefined here. This row never counts as a speed win.

The configured whole-call basis error bound is 2⁻³² for inputs independent
of the screening seed. Correctness of a returned point relies on substitution
into the original equations. The driver checks each returned point again
outside the clock. Only the exact route can report a negative. Keep the
existing opt-in setting and skip a pinned adoption run.
