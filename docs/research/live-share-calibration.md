# Can a fixed live share predict resident memory? (#1759)

**Verdict:** rejected. Keep the signature resident check. Keep the conventional F4 cap pending a measurement of reservations near the limit.

**Measured at:** Zeebra `8acc419b` ([M41 A](../../research/1732-z0/README.md))
and `1e904d50` ([M42 R count](../../research/1805-row-sized-rules/README.md)),
release builds on the Threadripper PRO 5995WX. This is an offline development
analysis of existing results. [Reproduction and tests](../../research/1759-live-share/README.md).

## The calibration misses in both directions

At a 64 GiB ceiling, one eighth allows 8 GiB of charged storage.
The completed eight-worker M31 MQ-15 attempt used **8.7103 GiB charged**
and **42.9863 GiB resident**. A hard eighth would exclude it. A seventh
would cover that charge. But even on the confirmation set, BabyBear MQ-14
at one worker used 10.1002 GiB resident for 1.0796 GiB charged. Extrapolating
that ratio to a full seventh would predict more than the ceiling.

Fit a single multiplier through zero by taking the maximum ratio of peak RSS
to charged storage among the 52 clean signature confirmation attempts. This
is the smallest slope covering those observations when using each charge's
lower endpoint. The result is 9.3551. Dividing 64 GiB by that slope leaves
only 6.8412 GiB live, which excludes MQ-15 by an even wider margin. Yet 12
of 144 separate guard observations exceed the fitted line even using the
upper endpoint. The worst is BabyBear Noon-9 at one worker. None of these
guard observations approaches 64 GiB. A miss tests prediction, not safety.

| Set | Attempts | Zero live | Median RSS/live | Max RSS/live | Above line | Max live GiB | Max RSS GiB |
|---|---:|---:|---:|---:|---:|---:|---:|
| A confirmation | 52 | 0 | 3.834 | 9.355 | 0 | 1.080 | 10.100 |
| A guards | 144 | 0 | 4.721 | 10.053 | 12 | 0.708 | 5.145 |
| A MQ-15 M31 | 1 | 0 | 4.935 | 4.935 | 0 | 8.710 | 42.986 |
| R forced signature | 334 | 0 | 6.763 | 8677.669 | 102 | 13.924 | 5.144 |
| R signature ≥256 MiB live | 31 | 0 | 3.197 | 7.264 | 0 | 13.924 | 5.144 |
| R forced conventional | 258 | 42 | 2.994 | 1672.189 | 63 | 1.666 | 7.625 |
| R conventional ≥256 MiB live | 50 | 0 | 2.568 | 4.670 | 0 | 1.666 | 7.625 |

Each completed attempt counts once, including repetitions. Ratios exclude
zero denominators. Above-line counts include them. Maxima in the last two
columns can come from different attempts. The 256 MiB subsets illustrate
sensitivity to small denominators. They are descriptive, with no proposed
threshold. The R comparison uses the same line as a diagnostic across
routes and versions. Only A confirmation trained it.

On R, Feistel-MiMC r6 at w59 and 16 workers charged only 1,400 bytes against
12,148,736 bytes of process RSS. At the other extreme, seven Goldilocks
Poseidon2 RP2 signature attempts charged 13.924 GiB each while peaking below
4.81 GiB resident. A hard quarter covers all seven charges. Even a sixth
excludes all seven. Charge and RSS are different high-water marks and can
occur at different times. A fixed ratio cannot account for process overhead
on tiny jobs or reservations that exceed resident storage.

## What can be inferred for conventional F4

None of R's 258 completed forced F4 attempts reports a matrix peak above
1.667 GiB. The other 46 attempts include two missing replies, 24 column
stops, 16 time stops and four nonzero stops. All four nonzero stops were
BabyBear Chandrasekhar-H-14 at 1, 8, 16 and 32 workers. The limit was
187,500,000 entries, well below the 536,870,912 entries of a derived
64 GiB policy. The reported peaks were under 82 million entries while
the errors each named more than 187.5 million.

A recorded matrix peak cannot establish the minimum budget. Candidate
finishing can reserve more entries than the peak, and a refused operation
may never enter the completed statistics. The old replies cannot identify
the cause of that gap. Future `m34_matrix --stages` replies include
`bytes_per_entry`, `candidate_reserved_entries` and `max_estimated_bytes`
in `counters`. For completed conventional routes use the larger of
`max_live_nonzeros` and the candidate reservation for the entry requirement
([definition](../../src/grobner/f4/statistics.rs)). Keep the refusal and
its requested count separately on stopped runs.

## Evidence and limits

- A reports observed peak RSS in the confirmation and guard files. The
  fit excludes nine flagged signature attempts and two mixed fallback
  attempts. The fallback's final conventional peak cannot be assigned to
  the signature attempt. The discovery file supplies the reported RSS for
  attempt `9235f7d528e7:0:0`. Its 584,539,251 entries come from
  [#1759](https://github.com/mfaulk/zeebra/issues/1759). Discovery alone
  lacks live counts, so the other ladder rows cannot enter this fit.
- At `8acc419b` adaptive signature dispatch divides charged bytes by the
  size of `(usize, F)`, rounding down. All these fields use 16-byte entries
  on this host. For E entries the charge is in [16E, 16E + 15] bytes.
  On current adaptive signature success the staged byte estimate preserves
  that charge exactly. On fallback use the separate signature attempt.
- R supplies process peak RSS from the reply, exact signature charges and
  conventional matrix entry counts converted at 16 bytes per entry. These
  are separate development runs with different RSS reporting from A.
  The comparison replays only the charge against a hypothetical fixed cap.
- [The current policy](../../src/grobner/resource_policy.rs) watches resident
  memory after the signature share is spent, with batch-start and in-batch
  limits of 13/16 and 15/16 of the ceiling. Keep that behavior. A pinned
  test still needs the ceiling-only and explicit limits on Noon-11 and
  sd-fee-2 and the full A ceiling check. This analysis changes no limits
  and establishes no new completion.
- Without a ceiling, the [quick and nightly equality tests](../../src/grobner/sigf4/tests/equality_corpus.rs)
  keep the default resident-share switch enabled while comparing adaptive
  and conventional bases. The resource policy regression test
  `test_no_ceiling_keeps_explicit_signature_live_caps_hard` sets an 8 KiB
  budget via bytes and via the equivalent entry count. At one and four
  workers, both switch settings must fall back at that budget, return the
  same result and make zero resident-memory reads.
