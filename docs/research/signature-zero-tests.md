# Probabilistic zero tests in a signature engine: grobx's run test, the literature, Zeebra's failure model (#1287)

**Verdict:** superseded by [run-test-census.md](run-test-census.md) for the signature Monte Carlo gate

**Status:** reading and design, 2026-11-29. No Zeebra code changes and no new measurement. Every
figure below is quoted from the note named beside it and keeps that note's provenance.
**Sources read at:** Zeebra `44e869d7`; grobx v0.155.1 `8005a2a1` (`MANUAL.md`, `src/matrix.rs`,
`src/sketch.rs`); papers as listed in §4, each with how it was read.
**Related:** #1184 (item 2), #955, #1080, #714, #1272, #1288
([`probabilistic-mechanisms-survey.md`](probabilistic-mechanisms-survey.md)), and
[`monte-carlo-zero-skipping.md`](monte-carlo-zero-skipping.md) §4, whose open question this answers.

## 1. Findings

1. **A signature engine can rule rows zero by random combinations without mixing signatures.**
   grobx does it by testing only rows that share one pivot set (§2). The construction carries over
   to Zeebra's engine unchanged in its mathematics (§5).
2. **It is grobx's zero-row mechanism on signature rows.** On MQ11 its tests rule 562 of 588 zero
   rows, on Katsura-11 242 of 366 ([`m33-grobx-attribution.md`](m33-grobx-attribution.md) §3). The
   earlier "inconclusive" verdict (#714) came from one MQ10 run with 32 tested rows.
3. **The literature has no such test.** No paper found gives a randomized row or group zero test
   for a signature engine, an error bound for one, or an analysis of a run continued after a false
   syzygy signature (§4). grobx's test is unpublished engineering; Zeebra would be stating the
   first bound.
4. **A false zero cannot leave the ideal, and nothing cheap detects it.** The output stays inside
   the input ideal but may be an incomplete basis. The exact detectors cost at least the work the
   test saves (§5.3), so the mode is Monte Carlo with a stated bound, as #1184's is.
5. **Recommendation:** make a signature Monte Carlo mode M36's central work package, preceded by a
   count that needs no bench host (§7). The open design problem is the parallel schedule (§6).

## 2. What grobx does

From `src/matrix.rs` (`reduce_sig`, `Reducer::test_groups`, `zero_combinations`) and `MANUAL.md`,
*Rows ruled zero by random combinations*.

- **Order.** A signature round is an F4-RB matrix. Rows are reduced in increasing signature order,
  each by the pivots set before it, with no row swaps.
- **Run.** A *run* is a stretch of that order that no reducer row setting a pivot interrupts. Inside
  a run the pivot set changes only when a row of the run itself reduces to something nonzero.
- **Trigger.** Once `STREAK` = 2 rows of a run have reduced to zero one after another, a test takes
  the rest of the run.
- **Test.** `s` random combinations of the group's rows are each reduced by the current pivots. If
  all `s` are zero, every row of the group joins the syzygies, exactly as a row reduced to zero on
  its own would. A group of fewer than `2s` rows takes no test.
- **After a failure.** Later tests in the run take blocks of `FIRST` = 8 rows, doubling after each
  block that passes, up to `BLOCK` = 64. A failed group's rows are reduced one by one.
- **`s`.** The least integer with `(p − 1)^s ≥ 2^31`: 2 at 31-bit primes, **1 at 64-bit primes**,
  3 at 32003. No test at p = 2 or 3.
- **Off when** cofactors are tracked (which the exact checker requires), a trace or learner
  listens, or the field has more than one lane.
- **No detection.** Nothing re-examines a group a test ruled zero. A false zero is repaired only
  incidentally, when the signature run later hands over: the plain run then starts again from the
  input (`MANUAL.md`, *The handover*).
- **GF(2).** The signature run takes no test. The plain run instead uses 128-bit sketches: a
  random word per column chosen so that every pivot row's sketch is 0, and a row whose sketch
  reduces to 0 against the sketches of rows made since is ruled zero without being reduced
  (`src/sketch.rs`; the survey note has the detail).

## 3. Why the run test is sound

Let `P` be the pivots when the test starts and `r_1, …, r_m` the group, in signature order. Row
`r_i` is reduced by `P` plus whatever pivots `r_1, …, r_{i−1}` made.

- If every `r_i` lies in `span(P)`, none makes a pivot, each reduces to zero by `P` alone, and each
  is a true syzygy row under the engine's own rule.
- If some `r_i` does not, take the first. A uniformly random combination has a residue modulo
  `span(P)` that is a nonzero linear form in the multipliers, so it vanishes with probability at
  most `1/p` for uniform multipliers (`1/(p − 1)` for nonzero ones).

So "all `s` combinations reduce to zero" errs only by accepting a group that contains a nonzero
row, with probability at most `(p − 1)^{−s}` under independent uniform draws. The combination mixes
signatures, but the *question* it answers, "is every row of this group in `span(P)`", is the
conjunction of the per-row questions, because inside a run every row has the same admissible
pivots. That is what answers the objection in `monte-carlo-zero-skipping.md` §4.

The bound is per test. A whole-call bound needs a deterministic cap on the number of tests, as
#1184's `max_blocks` gives; an observed count is not a union bound
([`grobx-randomization.md`](grobx-randomization.md), *Failure model*). grobx states none.

## 4. Literature

How each was read: **T** full text, **G** full-text keyword search only, **A** abstract only.

| Question | Result | Source |
|---|---|---|
| A randomized zero test for rows of a signature engine | **None found.** Searches for probabilistic, random, Monte Carlo and Las Vegas find nothing relevant in the core signature literature | Eder–Faugère survey arXiv:1404.1774; Eder arXiv:1404.0161; Lairez arXiv:2210.13788, 2102.03339; Roune–Stillman arXiv:1206.6940; Albrecht–Perry arXiv:1006.4933; Eder–Perry arXiv:1101.3589; Arri–Perry arXiv:1012.3664 (all G) |
| The invariant a block combination would break | The echelon form is computed "without row swapping", so row signatures do not change | Eder–Faugère §13, Algorithm F4-RB (T) |
| Any precedent for asserting syzygy signatures on a random argument | One. A random combination of generators stands in for the group, and its syzygy's lead is recorded as a known syzygy signature for the others. Justified by genericity ("sufficiently random"), no bound, described as having "a possibility of undetected error" | Eder–Lairez–Mohr–Safey El Din arXiv:2202.13784 §5.1, Remark 4.1, Lemma 4.3 (T) |
| Signatures in the probabilistic-F4 papers | Not mentioned | Demin arXiv:2609.14433; msolve arXiv:2104.03572 (G) |
| Verifying a signature basis afterwards | A cover criterion with no arithmetic, plus one regular reduction per element; linear in the basis size, and may be run modulo a fresh prime "with high probability". Stated for free algebras; the cover criterion is attributed to Gao–Volny–Wang for the commutative case | Hofstadler–Levandovskyy arXiv:2502.11606 §4, Prop. 39, Remark 41 (T) |
| The same, axiomatically | A rewrite basis is checked by a prebasis condition that "will hold by design" under allowed reductions, plus a combinatorial condition | Lairez arXiv:2210.13788 Def. 19, Thm 38 (T) |
| Inexact zero tests in matrix-F5 | Restricts to regular sequences, where no row vanishes, and falls back on Buchberger's criterion for the output | Vaccon arXiv:1403.5464 Algorithm 2, Remark 4 (T) |
| Predicting zeros without reducing | Exact, and only with known structure: full rank for regular sequences; rank per degree from a known Hilbert series for determinantal and critical-point families | Bardet–Faugère–Salvy arXiv:1312.1655 Thm 9; arXiv:2302.05375; arXiv:2402.07353 Prop. 6.9 (T) |
| Error bounds for a signature test | **None found** | — |

Two consequences for Zeebra:

- For a syzygy entry, the published exact check (one regular reduction of that signature) is the
  reduction the test skipped. There is no cheap exact validator to borrow.
- A false zero breaks Lairez's prebasis axiom P2 (two elements of one signature differ by a scalar
  modulo lower signatures): zero and the true remainder would share a signature. Thm 38 then has no
  hypothesis. Zeebra's correctness argument (Lairez Thm 62) holds for the Monte Carlo mode only
  conditionally on no false zero, which is what the bound is for.

Not opened: Gao–Volny–Wang (ePrint 2010/641; the mirror returned HTTP 525), so its Thm 2.4 is cited
second-hand. Also unread: Traverso 1996, Faugère 2002, Faugère–Rahmany, Sun–Wang.

## 5. Zeebra's engine

### 5.1 The same structure is present

`src/grobner/sigf4/engine.rs` reduces each target, in increasing signature order, only by pivots of
strictly smaller signature: reducer rows, or earlier targets of the batch (`eliminate`). The rule is
applied per pivot use: `ReducerBlock::admits(c, t)` is "the reducer at column `c` has a signature
strictly below `t`".

The targets' admissible reducer sets are therefore nested along the signature order, and they are
*equal* across a stretch of targets `t_k ≤ … ≤ t_m` exactly when no reducer row of the batch has a
signature `σ` with `t_k ≤ σ < t_m`. That stretch is grobx's run. Inside it §3's argument applies
word for word, with `P` = the common admissible reducers plus the final rows of earlier targets.

### 5.2 What a false zero changes

`Engine::settle` records a zero row's signature in the syzygy store, and the syzygy criterion then
rejects every later pair whose signature it divides (`reject_by_syzygy`, at creation and at
selection).

- **Still true:** every row is a combination of input multiples, so every output element is in the
  ideal.
- **Lost:** the element the row would have produced, and every pair the false signature prunes
  (689,359 prunings on Eco-12 come from true zero rows, which shows the reach of one entry).
- **Result:** possibly a proper subset of a Gröbner basis: a wrong, smaller leading ideal, with no
  error raised. Final interreduction does not notice.
- **Graded-lex handoff:** where a run ends in conventional F4 over its elements (#1140), that F4
  completes the basis of whatever ideal the elements generate. If the elements still generate the
  input ideal, that path repairs a false zero, as grobx's handover does. Whether they always do
  after a false zero was not checked.

### 5.3 Detectors and their cost

| Check | Catches a false zero? | Cost | Source |
|---|---|---|---|
| `SigF4Options::certify` (Buchberger check on the output) | Yes, exactly | 1.23–1.78× the whole exact run | [`randomized-zero-acceptance.md`](randomized-zero-acceptance.md), Decision item 1 |
| Reduce each tested row after all | Yes | The work the test saved | §4 |
| Hilbert-count check | Yes, where the series is known in advance | 1.2–2.2% of the run on MQ11 and Katsura-11; unavailable on Eco-12 | same note, item 3; #1080 |
| One random combination of all S-pair rows of the output | With probability about `1 − 1/p` | Building that matrix, plus one reduction; unmeasured in Zeebra | Groebner.jl's `isgroebner` path (survey note) |
| Solution substitution | For point solving only | Negligible | #1290 |

The fourth row is the only cheap general candidate. It would turn "a union over every test" into
"one test of the output", and it deserves a count of what building the matrix costs.

## 6. Design sketch and the open problem

- **Test.** Per batch, after the first two consecutive zero targets of a run, reduce `s` random
  combinations of the run's remaining target rows by the admissible reducers and the earlier
  targets' final rows. On a pass, `settle` each row as `Kind::Zero`.
- **Bound.** `p^{−s}` per test with uniform multipliers, times a deterministic cap on tests per
  call. `s` chosen from the requested whole-call bound and the cap, not fixed at grobx's 2^−31 per
  test.
- **Contract.** As #1184: a distinct entry point and result type, never a default, and refused by
  the exact entry points.
- **Open: the parallel schedule.** With more than one worker, Zeebra first reduces *every* target
  against the reducer block in parallel (`claim.rs`, Phase A), then finishes targets in signature
  order. Zero rows' products are spent in Phase A, before any streak is known, so grobx's
  sequential trigger does not transfer. Candidates: test every sufficiently long run speculatively,
  with the combinations as Phase A rows, and fall back to the rows of a failed run; or predict
  zero-heavy runs from the previous batch. Which wastes less is a counting question.
- **Open: singular rows.** A target can end nonzero and singular (discarded, not a syzygy). The
  test rules only zeros, so a run containing a singular row fails its test and is reduced as today.

## 7. Size of the prize, and the experiment that decides

- **Share.** Zero rows take 55% / 41% / 52% of the signature route's elimination products on
  Eco-12 / Katsura-11 / MQ11 (`m33-grobx-attribution.md` §3), and elimination is 51–84% of the
  signature route's time on M35's rows (M35 plan §18.5). A free test that caught every zero row
  would therefore remove very roughly 25–45% of the wall. That is arithmetic across two notes
  measured at different commits, not a prediction.
- **What grobx gets.** 96% of zero rows on MQ11 and 66% on Katsura-11 fall to its tests. On Eco-12
  it hands over after two signature rounds and its plain run's block combinations do the work, so
  the Eco gap may not be a signature-test gap at all.

**The deciding count (no bench host).** Instrument the exact engine to record, per batch: the runs
(§5.1), their lengths, which targets end zero, and the products spent on zero rows that a run test
with a two-row trigger would have skipped. Report the skippable share on Eco-12/13, Katsura-11/12,
Chandrasekhar-H 11–13 and MQ11, and separately the share a speculative parallel schedule would
waste on failed tests. Proceed with the mode where the skippable share is at least half of
zero-row products on two families; otherwise the probabilistic effort belongs on conventional F4
and the dispatch between the two routes.

## 8. What this does not show

- No timing. The prize in §7 is a ceiling from counts.
- Whether Zeebra's batches have runs as long as grobx's rounds do. Zeebra puts all reducers in one
  block and grobx interleaves them, so the run boundaries are the same sets but the batch
  composition may differ. MQ11 is "the same computation up to the zero test"; other rows are not
  known to be.
- Whether skipping zero rows reduces peak memory.
- Any bound for a non-ideal generator. §3 assumes independent uniform draws.
