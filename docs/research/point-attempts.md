# Time to a verified point when attempts can fail (#1995)

**Verdict:** reference. All twelve M42 P comparisons reproduce. No adoption decision changes.

**Measured at:** archived release runs only. Threadripper PRO 5995WX, M42 `73c40399` and
`610eb940` (locked m34_matrix), M36 `85930476` (research-sigf4, external-runners).
Apple M4 Pro `46b66811` and `577cd0e2` (release m34_matrix), Apple M-series `ade8d741`
(release GF(2) example). [Inputs and replay](../../research/1995-points/README.md).

## What counts

Fix the instance including field and input seed, arm, workers, memory ceiling and wall budget B.
Schedule N attempts in advance. Keep the roster through cancellations and refusals. Count found
only after substitution into the original problem by the common verifier within B. Count none
only with a checked exclusion of all base-field points. Record every other outcome as unknown,
by reason, including rejected candidates and unproved negative answers. Keep infrastructure
losses visible and repeat a compromised panel before making a claim.

- Report found k, certified none, unknown counts and k/N with a two-sided 95% Wilson interval.
  This interval describes independent Bernoulli draws. For deterministic fixed inputs the
  algorithmic probability is zero or one. Repeating clocks adds no independent algorithmic
  evidence. Treat displayed limits there as descriptive only. No panel means no estimate.
- Report the median elapsed to first accepted point among successes, including setup, discarded
  work and verification. Separately report median charged decision time among certified negatives
  and their count over all scheduled known negatives. Each median needs at least one corresponding
  outcome. Itemize median verification across attempts and total retries. Missing costs stay blank.
- PAR-j is (sum of successful times + jB(N − k))/N for j = 2 and 10. Even a correct none earns
  no point credit. Score negative inputs separately and never use their PAR to rank decision
  procedures. When all succeed PAR is the arithmetic mean and can differ from the median.
- Under independent, identically distributed fresh restarts on the same input, expected wall is
  (p E[T | success] + (1 − p) E[T | failure])/p, estimated by total charged wall divided by k.
  Count restart overhead in each draw. Undefined with missing walls or no observed success
  (infinite if p really is zero). Fixed seeds, correlated retries and deterministic routes cannot
  support that extrapolation. For deterministic deployment average over sampled instances.
- Score the complete policy again. On unknown with time left, charge the first leg and hand only
  the remaining budget to the complete solver, under the same memory cap. Stop on found or
  certified none. Count the handoff as one retry. Measure this path including cleanup and handoff.
  Adding unrelated medians cannot reconstruct it.

## Reading records

```sh
python3 tools/point_score.py report.json --budget-ms 1800000
python3 research/1995-points/replay.py
```

The first command reads the selection array of a `tools/bench-job report JOB --json` file,
a JSON array or JSONL[.gz] of #1008 selection rows. Supply one homogeneous panel per file,
one record per scheduled attempt. Groups are instance, arm and workers. Times including PAR
are ms. Exit 0 means all outcomes decided, 1 means unknowns, 2 means unusable input.
A dash indicates missing or inapplicable data, or an empty unknown column.

For #1803 retain `attempt`, input digest and seed, route seed and independence design,
workers, limits, status and reason, `wall_ms`, `charged_ms.verification`, integer `retries`,
verifier identity and result, and negative proof and audit provenance. Join by attempt ID.
Selection's `completed-verified` alone can mean a basis check. Require in addition
`outcome=verified-point` and `accepted=true`, or `outcome=no-base-field-point` and
`certified=true` for a checked negative. Use `status=bound` for an annotated bound stop.
Preserve all other selection statuses. Keep independent audit cost outside the charged clock.
Use `--fallback` with the measured second leg under `fallback` in the same format, with
incremental wall and retries. Use `--independent` only when the sampling design warrants it.
The original selection schema lacks the point-specific evidence, retry and fallback fields.

## Replay and limits

The second command prints P beside the new columns, checking each row's identity, split,
frozen comparator, worker choice, both medians, ratio and paired bootstrap against
[#1807](../../research/1807-integration/tables.md). P takes the fastest available final
median at 1, 8, 16 or 32 workers over the frozen baseline median. The paired estimate uses
within-job repetition ratios. These historical columns use only clean completions.

- M42 integration has 389/389 verified attempts including the two long unpaired reads.
  Use total_ns including stages.check, 1,800 s outer cap, 1,740 s driver, 64 GiB RSS.
  Five confirmation rows have nine pairs and seven development rows have three. For example
  Goldilocks RP2 s1 at eight workers has P 0.15, paired 0.146 [0.145, 0.146], 9/9 found,
  median 4.216 s, both PARs 4.231 s and median check 20.03 ms. KoalaBear RP3 s3 remains
  behind at 1.45. P still misses its gate. No unknown triggers fallback on these rows.
- Z0's 159 point records include 154 verified, two timeouts, one driver failure, one
  cancellation and one uncorroborated negative at w59 r8. Each non-success scores 3,600
  and 18,000 s. Keep [all 18 negative inputs](external-comparison-protocol.md#73-point-pipelines-and-certified-negatives)
  separate. The replay lists seven KoalaBear and seven Feistel-MiMC negative reports from
  the two surveys. Singular covers ten KoalaBear negatives, three outside the Zeebra survey.
  Goldilocks RP3 s1 has conversion evidence only. For KoalaBear RP2 s0 the independent
  Singular audit supports 1/1 correct negatives each for Zeebra and grobx at one worker,
  with charged decisions of 1.369 and 8.499 s. msolve refused the field. Proof-inclusive
  time is unavailable. Neither the survey nor smoke agreement supplies paired proof clocks.
- [M36](m36-point-solving.md) has one call per arm per input, fixed random seed 1.
  Each arm reports three points, one none and two bound stops. Without retained verifier
  evidence all six per arm remain unknown under this contract. Monte Carlo takes
  1.40–1.80 times the adaptive solver on the three reported points. On Chandrasekhar-H
  the option would also need exact fallback after 7.65 s (standalone exact 5.14 s).
  The probe omitted that leg. The default gate still fails.
- [GF(2) §4](gf2-point-solving.md#4-development-measurements) reports verified outputs
  and three-run medians for 12 shape/seed cells. Crossbred wins three of six C one-point
  medians and zero of six D against exhaustive. The example stops its call clock before
  verification. Individual outcomes, budgets and inclusive walls are missing, so neither
  the 36 scheduled calls per route nor all-points timings establish a probability or PAR.
  The bench-host gate stays pending. Neither older study supports restart estimates.

## Planning a probability comparison

Predeclare the smallest relevant gap and one fixed read. For a per-instance comparison use
n independent solver seeds per route on that instance. For a population comparison use n
independently sampled input seeds shared across routes, with one fresh draw per route per
input or the same fixed number of repetitions averaged within each input. Each input contributes
one bounded observation in [0,1]. A thousand repeats on one input still give one input.

For a simultaneous claim use the more conservative Hoeffding intervals, clipped to [0,1].
Each radius is sqrt(log(80)/(2n)) by a union bound over two routes and two tails at 5%.
Require disjoint intervals. An observed gap d separates if n > 2 log(80)/d², hence 220
independent units per route for 20 percentage points or 877 for 10. To plan for at least
80% probability of separation at true gap d, reserve a further simultaneous error allowance
sqrt(log(20)/(2n)) per route at 20%. Require n > 2(sqrt(log(80)) + sqrt(log(20)))²/d²,
or 732 and 2,925 respectively. Increase the confidence allocation for multiple comparisons
by multiplying 80 by the number of planned contrasts. Nine timing pairs settle neither claim.
