# M44 C: a ranked cascade that admits promoted rows (#2156)

**Verdict:** adopted in part: on bilinear inputs the ranked cascade is the default, through `SignatureTuning::ranked_on_bilinear` (#2378), after M45's combined read ([`m45-s-combined.md`](m45-s-combined.md) §4): 0.569 and 0.524 of the kept cascade's call on the held-out BabyBear 4×12 row at 8 and 32 workers, nine pairs, and no fired row over 1.009. The unconditioned `ranked_cascade` stays opt-in; its blocking row is BabyBear Eco-14 at 8 workers, 1.036 [1.032, 1.040] ([`m45-s-signature.md`](m45-s-signature.md) §4). When written: Built and opt-in as `SignatureTuning::ranked_cascade`, row for row the serial pass's on every test, and a development-mode win on every bilinear shape the signature route takes: 31–49% less call wall at 32 workers on 6×6 BabyBear, 7×7 and 4×12, 76% on BabyBear 8×8 (3,772 s → 915 s) and 40% on Goldilocks 8×8 (5,116 s → 3,093 s), and T32/T8 0.53 on BabyBear 4×12 (0.81 without it). Adoption, and the scored Z0 read, belong to the P620 package (#2137) once Z0 is frozen (#2145).
**Status:** laptop stage done, 2026-12-15: bilinear 5×5–7×7 and 4×12 at BabyBear and Goldilocks, 8 and 32 workers; 8×8 at 32 workers (BabyBear one call off and two on, Goldilocks one each).
**Measured at:** Zeebra `0238cb0a` (tag `measured/2156-ranked-cascade` after merge; `419e60eb` on the branch only restyles one `if`), `m34_matrix` built `--release --locked` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. Threadripper PRO 5995WX, 2026-12-15, `taskset -c 0-31` (32 CPUs), **no reservation, load average 45–107 from other sessions' builds**. Every second is a development figure.
**Records:** [`research/2156-ranked-cascade/`](../../research/2156-ranked-cascade/README.md).
**Issue:** #2156, from #2147 §4, for #2137; plan `MILESTONE-FOUR-HOUR-BARRIER.md` §3 C.

## 1. What changed

#2147 found that the one-thread stage on bilinear shapes is the serial pass a batch falls back
to when the parallel claim cascade meets a promotion (#961): the cascade's target set is fixed,
so the batch is given up and redone in signature order. It proposed keeping the cascade and
letting promoted rows join it. That is `SignatureTuning::ranked_cascade`
(`src/grobner/sigf4/claim/ranked.rs`). With it on:

- **Promotions join at once.** When an element announces its lead, the serial pass's promotion
  test runs (`promotion_in` in `engine.rs`). A promoted reducer row gets a slot, its signature
  and its raw entries, and joins the pool and the set of rows not yet announced.
- **Ranks are signatures.** A row's lead waits until the *frontier*, the least row that has not
  announced, has a signature at least its own. Promoted rows are in the frontier's set. The
  frontier is moved under one mutex at each announcement, and published with release ordering
  after the owner slot it reflects.
- **Least available first.** A free worker takes the least row in the pool (promoted rows, and
  rows given back by a band) if it comes before the next target, else the next target, or the
  next four as a band.
- **Bands.** A band is cut before the least promoted row known when it is taken. If a row of the
  band promotes a row that later band rows come after, the sweep freezes those rows (the serial
  band's `keep`), and they go back to the pool to be redone alone from their phase-A rows. If the
  band's first wait finds that an earlier row has meanwhile promoted a row inside the band, the
  band gives all its rows back; no row of it has led by then. A row that announced before being
  frozen keeps its announcement: its lead lies left of every column the promoted row reaches.
- **The serial `taken` rule.** One-row claims announce elements in rank order, so a promotion
  refused under the lock because its signature was already promoted is the serial pass's. Bands
  announce out of order; a batch with two candidate reducer rows of one signature (seen under
  graded lex) runs the ranked cascade one row to a claim.
- **No fallback.** The batch settles in signature order, promoted rows among targets, and
  `SigF4Statistics::claim_promotion_ranked` counts it. Capture (#1952) skips such a batch: a
  snapshot replays the cascade without promotions.

Termination is #2147 §4's argument: the least unfinished row is held and waits on nothing
unfinished, or is in the pool, where the worker that held its promoter takes it at the latest.
The adverse schedules below include the two-worker case that would deadlock if promoted rows
were taken last.

## 2. Equality

Every check compares against the serial pass (one worker, no cascade) or an oracle written apart
from the engine.

| Test (`src/grobner/sigf4/`) | What it holds |
|---|---|
| `ranked_tests::test_synthetic_ranked_claims_match_the_serial_pass_with_promotions` | 60 synthetic batches with promotions, chained promotions, singular and zero rows; outcome and exact row of every target and promoted row against an independent serial oracle with #961's promotions; field rows, the 31-bit lane one row and four to a claim; 1–16 and 32 workers, with and without seeded adverse schedules; Mersenne31 and BabyBear |
| `ranked_tests::test_ranked_cascade_matches_the_serial_pass_in_the_31_bit_lane` | Eco-8, Katsura-7, Chandrasekhar-H 6, dense MQ 6, Noon-5, bilinear 3×3: basis, pair trace, batch trace (every row's outcome) and 14 outcome counters equal the serial pass at 1, 8 and 32 workers, one row and banded, at Mersenne31, BabyBear and KoalaBear; no batch falls back |
| `…_in_small_and_wide_fields` | the same at GF(32003) in the small-prime lane, at Goldilocks in field rows, and under the default lane thresholds |
| `…_under_graded_lex` | Katsura-6 and Eco-7 under graded lex at 2, 8, 32 workers, where duplicate candidate signatures occur |
| `…_is_deterministic_across_runs` | five runs of Eco-8 at 32 workers, banded: same basis, batches and counters |
| `…_survives_adverse_schedules` | Eco-8 at 1–8, 16 and 32 workers, one row and banded, four adversaries (seeded yields, reversed holds, slow announcement, slow publication): batch trace and counters equal; both wait kinds taken |
| `dispatch::tests::test_signature_ranked_cascade_reaches_the_dispatched_signature_engine` | the switch reaches the adaptive route and is off at every preset |

The whole `sigf4` module (266 tests), the PR suite (`scripts/preflight`: 4,737 tests, doctests,
fmt, rustdoc, both clippy runs) and the nightly equality corpus
(`equality_corpus::test_adaptive_equals_conventional_on_the_nightly_corpus`) pass. Each
measured call below also returned the same basis digest on and off.

**Not covered by #1952's captures.** A snapshot holds a batch's matrix but not the syzygy store,
so it cannot decide a real promotion, and capture skips ranked batches. The synthetic test drives
the same lane kernels and bands with a promotion rule of its own instead.

## 3. Wall

`m34_matrix --engine adaptive --workers W [--ranked-cascade|--no-ranked-cascade]`, one binary,
arms interleaved and alternated per repetition, medians of the reported `call_ns`. Every row's
basis digest is the same on and off.

| Shape | Field | W | Off (s) | On (s) | On ÷ off |
|---|---|--:|--:|--:|--:|
| 5×5 | BabyBear | 8 | 0.061 | 0.053 | 0.87 |
| 5×5 | Goldilocks | 8 | 0.085 | 0.067 | 0.79 |
| 6×6 | BabyBear | 8 | 1.206 | 0.803 | 0.67 |
| 6×6 | BabyBear | 32 | 1.576 | 1.082 | 0.69 |
| 6×6 | Goldilocks | 8 | 2.601 | 1.716 | 0.66 |
| 6×6 | Goldilocks | 32 | 2.293 | 2.214 | 0.97 |
| 7×7 | BabyBear | 8 | 66.59 | 33.70 | 0.51 |
| 7×7 | BabyBear | 32 | 56.88 | 28.94 | 0.51 |
| 7×7 | Goldilocks | 8 | 162.33 | 103.46 | 0.64 |
| 7×7 | Goldilocks | 32 | 112.51 | 62.68 | 0.56 |
| 4×12 | BabyBear | 8 | 31.98 | 27.47 | 0.86 |
| 4×12 | BabyBear | 32 | 25.90 | 14.64 | 0.57 |
| 4×12 | Goldilocks | 8 | 96.24 | 60.12 | 0.62 |
| 4×12 | Goldilocks | 32 | 64.06 | 41.49 | 0.65 |
| 8×8 | BabyBear | 32 | 3,772 | 915 | **0.24** |
| 8×8 | Goldilocks | 32 | 5,116 | 3,093 | **0.60** |

On 8×8 the off call and one on call (871 s) ran at once on disjoint masks (CPUs 32–63 and 0–31);
the second on call (958 s) ran on 32–63 beside the Goldilocks on call. All three used
`--wall-s 7200 --memory-ceiling 64G --live-budget-mb 48000`. At Goldilocks the on call ran on
0–31 and the off call on 32–63, overlapping for about 30 minutes, under `--wall-s 5400
--memory-ceiling 96G --live-budget-mb 80000`; the switch removes 40% there, past the plan's 25%
(against this binary's off arm, not Z0). The switch removes about 2,860 s of
a 3,772 s call: 76%, where #2147 projected about 32% at 16 workers. The projection priced the
fallback batch's one-thread loop at the cascade's 2.05× and left the rest of the call alone; at
32 workers the cascade takes that batch at the team's rate and no batch repeats its phase A.

5×5 at 32 workers takes the shipping F4 (`WorkerCrossover`), so the switch does nothing there
(0.98 and 1.00). Repetitions: five on 5×5 and 6×6, three on 4×12, two on 7×7.

**T32/T8**, on the same medians:

| Shape | Field | Off | On |
|---|---|--:|--:|
| 4×12 | BabyBear | 0.81 | **0.53** |
| 4×12 | Goldilocks | 0.67 | 0.69 |
| 7×7 | BabyBear | 0.85 | 0.86 |
| 7×7 | Goldilocks | 0.69 | 0.61 |

The plan's 4×12 target, T32/T8 ≤ 0.60, is met at BabyBear and missed at Goldilocks in this
read. Off, 32 workers barely beat 8 on BabyBear 4×12 because the fallback pass is one thread;
on, they do. On 7×7 BabyBear the switch halves the call at both team sizes, so the ratio does not
move. #2147's product replay put the cascade at 2.0–2.8× the serial pass, and a call is more than
its fallback batches, so a cut of a third to a half of the call is consistent with it.

## 4. Counters

The `sig` arm with `--stages` (`m34_matrix` built with `research-sigf4` at `419e60eb`, one run
each at 32 workers, `taskset -c 64-95` beside the 8×8 runs) reports the claim counters. The
product count is the same on and off: the ranked cascade does the serial pass's products, and
what it removes is the discarded cascade and the one-thread pass.

| Shape (BabyBear, W = 32) | Arm | Call (s) | Elimination (s) | Batches fallen back / kept / ranked | Discarded products | Products |
|---|---|--:|--:|---|--:|--:|
| 4×12 | off | 22.7 | 19.0 | 11 / 3 / 0 | 51.8 G | 177.5 G |
| 4×12 | on | 14.1 | 10.4 | 0 / 0 / 14 | 0 | 177.5 G |
| 7×7 | off | 48.2 | 42.2 | 6 / 0 / 0 | 81.1 G | 264.7 G |
| 7×7 | on | 18.1 | 13.7 | 0 / 0 / 6 | 0 | 264.7 G |

Announcement waits rise with the switch (20,287 → 62,097 on 4×12, 27,341 → 36,200 on 7×7) and
final-row waits too (96,459 → 140,142; 134,190 → 168,961): the pass that ran on one thread now
waits on a frontier instead. The band workers and the one-row path are not timed apart by these
counters; #2137's `perf` stacks are the place for that.

## 5. What #2137 should run

The P620 read needs the frozen Z0 binary and this switch on and off from one binary:

```sh
cargo build --release --locked --example m34_matrix
for s in 4x12 8x8; do for f in babybear goldilocks; do for w in 8 32; do
  for arm in --no-ranked-cascade --ranked-cascade; do
    taskset -c <32-CPU mask> target/release/examples/m34_matrix --catalog catalog.json \
      --id bilinear-$s-s1@$f --engine adaptive --workers $w $arm \
      --wall-s 7200 --memory-ceiling 64G --live-budget-mb 48000
  done; done; done; done
```

The catalog is #2147's (`research/2147-pivot-groups/README.md`, *Reproduce*). The 8×8 rows need
the limits shown; 4×12 ignores them.

## 6. Irreducibly ordered work, for #2137

- **The frontier.** A row's lead still waits for every row of smaller signature to announce.
  #2147 put that wait at 2% of the realized graph's bound on 4×12 and 44% on 7×7; this build does
  not remove it.
- **Redone band rows.** A band row frozen or given back by a promotion is reduced again alone,
  from its phase-A row. The sweep's work on it is lost, and a promotion-dense batch runs mostly
  one row to a claim.
- **One mutex per announcement.** Every announcement and every claim takes one lock. At 20,000–
  30,000 rows a batch this was not visible in these reads; at 9×9 it should be checked.
- **Duplicate candidate signatures** send a batch to one-row claims (graded lex only, so far).
