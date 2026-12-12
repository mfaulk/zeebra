# Can the signature engine stop once the polynomial basis is complete? (#946)

**Verdict:** rejected — general early stop missed the gate; coprime leads tracked separately

**Status:** complete, 2026-12-02. **No-go for MQ10** and for both published criteria in general.
**Go for one special case** found on the way: pairwise coprime leads, on overdetermined systems (§5).
**Measured at:** `27dcac03` (tag `measured/946-early-stop`), `examples/sig_f4_study.rs` with
`--release --features research-sigf4-usage,research-sigf4-split` (binary sha256 prefix
`7e19d2c4019a2516`), rustc 1.95.0, one worker, macOS/arm64 laptop. **Every figure is a count**, so none
depends on the machine. No clock is reported.
**Evidence:** [`research/946-early-stop/`](../../research/946-early-stop/README.md); the full tables are
in [`tables.md`](../../research/946-early-stop/tables.md).

## 0. Summary

- **The MQ10 tail is still there, and it is now a symbolic tail.** The last essential element arrives
  in batch 9 of 11. The two batches after it hold 22 of 521 targets, 12.0% of the coefficient
  products, 60.6% of the matrix entries and 66.6% of the reducer rows. Both fields agree.
- **Most rows have no tail.** Katsura-9 to 11, Eco-10 to 12, Cyclic-7, Noon-7 and 8 and dense square
  MQ10 to 12 add an essential element in their last batch. Nothing can stop earlier there.
- **The chain bound (F5B, F5+) saves one batch of MQ10's two:** 37.5% of the entries but 2.0% of the
  products. It fires early only on sparse MQ (6 of the 9 distinct sparse systems), and finding that
  out costs a number of lead-mask tests of the same order as the operations saved.
- **The side check (Roune–Stillman B.4) costs more than it saves.** On MQ10 it reduces 1,747
  S-polynomials for 262 M products, 3.2 times the whole run. Reducing only the 130 that signatures
  do not already certify costs 34.5 M, 3.5 times the tail.
- **F5B's bound, read by lcm degree against our signature degree, is wrong**, not only late. It would
  stop before the leads are complete on 22 of 39 rows, MQ10 among them, and early but complete on 11.
- **Side finding: on overdetermined dense MQ the check is free and the tail is large.** The leads
  collapse to as many as there are variables, all pairwise coprime, so no S-polynomial is left and the
  check only reduces the inputs. 12×24 spends 57% of its products after that point, 18×36 22%,
  20×40 56%. The check costs under 0.1% of the run on every such row.

## 1. Sources

| Key | Source | Read |
|---|---|---|
| **EGP** | Eder, Gash, Perry, *Modifying Faugère's F5 algorithm to ensure termination*, arXiv 1006.0318v4 (pdf sha256 `63d7cf31…`) | §2.2, §3 from Def 24, §4 (F5t, F5B, F5+, Theorems 30–31, Table 1), §5 |
| **EF** | Eder, Faugère, *A survey on signature-based Gröbner basis computations*, arXiv 1404.1774 (`e07a7d4f…`) | §4.2 (Def 4.5, Thm 4.9, Lemma 4.13), §10.1–10.2 |
| **RS** | Roune, Stillman, *Practical Gröbner basis computation*, arXiv 1206.6940 (`780ab6d9…`) | Appendix B.4 |
| **Lz** | Lairez, *Axioms for a theory of signature bases*, arXiv 2210.13788 (`8910c41e…`) | Prop 30, Cor 32, Prop 37, Thm 38, §5.6.1 invariant (1), Thm 62 |

All four were fetched from arXiv. Not read: Ars's thesis, the origin of F5B. Its criterion is taken
from EGP §4.2 and EF §10.2, which agree. Mathematics was read from text extractions, and no figure
or formula that the arguments below use was ambiguous in them.

## 2. What is sound here

**The facts used.** The engine finishes signature degrees in increasing order. Let `G` be its
elements once every signature of degree at most `d` is finished.

1. *Finished signatures certify their pairs.* Lz's invariant (1), which Thm 62 carries over to
   batches, says every critical signature is queued or `G` is a rewrite basis there. With Prop 37,
   `G` is then a rewrite basis at every signature of degree at most `d`, and Prop 30 makes those
   multiples a pivot basis. So if an S-polynomial of `f, g ∈ G` has signature degree at most `d`, it
   has a representation by `G` whose leads are below `lcm(lm f, lm g)`.
2. *Product and chain criteria.* An S-polynomial has such a representation if the leads are coprime,
   or if `f` and `g` are joined by a path of elements whose leads divide the lcm, each step having a
   representation below its own lcm. The sum of the steps telescopes. This is EGP Theorem 2 restated
   with representations below the lcm, so that pairs of equal lcm cannot justify each other in a
   circle (EGP Remark 29 warns of this).
3. *Buchberger.* If every pair of `G` is settled and every input is finished, `G` is a Gröbner basis
   of the input ideal.

**Criterion 1, the chain bound.** Stop after degree `d` if facts 1 and 2 settle every pair of `G`.
`early_stop.rs` computes the strongest form of it: an lcm is settled if the elements dividing it are
connected under *any* choice of chains. No F5B- or F5+-style rule that uses these three facts and no
reduction can fire earlier. The pairs of dominated elements count too. A certified S-polynomial's
representation may use them, so each needs a chain of its own.

**The published versions do not transfer as written.**

- Both assume homogeneous input (EF §10.2; EGP §2.2), where signature degree and lcm degree agree.
  Our inputs are affine. An element's signature degree may exceed its lead's degree (a degree fall),
  and then so does the pair's. F5B's `d_B` is the highest lcm degree the chain criterion leaves. Read
  against our finished signature degree it is unsound: MQ10 would stop at degree 7 with 231 minimal
  leads against the final 247. Criterion 1 uses the pair's signature degree instead.
- EGP's Algorithm 3 and the notes to its Table 1 describe the second list `P*` in opposite ways (the
  GB-critical pairs the criteria detect, against those they do not). The correctness proof (Theorem
  30) is one line, "follows from Buchberger's lcm criterion". Nothing here rests on it. EGP's
  Conjecture 32, that no lcm check is needed once all GB-critical pairs are rejected, is open in
  that paper and was not used.
- RS B.4's first rule (no S-pair between two essential elements remains, and one S-pair was reduced
  per dominated element) is stated with the remark that it is "not hard to prove". We did not prove
  it for this engine and report only the batch before which it cannot fire, the last target made
  from two essential elements. On MQ10 that is batch 10, where criterion 1 fires as well.

**Criterion 2, the side check.** RS B.4 runs classic Buchberger on the current basis. With `E` the
elements at minimal leads, reduce by `E` the S-polynomials the product and chain criteria leave, and
the inputs. All zero means `E` is a Gröbner basis of the input ideal. This is sound with no
signature argument. The *signature-aided* variant reduces only the S-polynomials criterion 1 leaves
open. It needs fact 1 as well.

**Offline checks** (asserted by `census.py tables` on all 39 rows):

- at every chain-bound stop, the minimal leads are the final basis's;
- the minimal leads the census ends with number the reduced basis;
- no check met a nonzero remainder, though a check that reached its product limit (2·10⁹, 9 rows
  of the plain check, marked `>`) verifies only what it reduced;
- the basis digest equals conventional F4's on every row.

The last point is what establishes the final basis where the plain check was capped.

## 3. The tail

Rows with a tail, and the ones the issue names. "After" means after the batch that added the last
essential element. The remaining rows are in `tables.md`.

| Row | Elements / essential | Batches | Last essential | Targets after | Entries after | Products after |
|---|--:|--:|--:|--:|--:|--:|
| **MQ10 (ladder, sparse)**, GF(32003) and 2³¹−1 | 402 / 247 | 11 | 9 | 22 of 521 | 60.6% | 12.0% |
| Same generator, n = 10, five other seeds | – | 12–18 | 9–14 | 3–27 | 38.9–69.2% | 2.0–23.2% |
| Same generator, n = 11 / 12 | 1322 / 825; 1447 / 820 | 17; 22 | 16; 18 | 2; 11 | 15.9%; 65.1% | 0.5%; 6.4% |
| **Dense square MQ10, 11, 12 (wide corpus)** | all essential | 10–12 | last | 0 | 0 | 0 |
| **Katsura-9 to 11, Eco-10 to 12, Cyclic-7, Noon-7 and 8** | – | 9–25 | last | 0 | 0 | 0 |
| Cyclic-6; bilinear 5×5 | 188 / 45; 734 / 296 | 16; 10 | 15; 9 | 1; 1 | 3.9%; 5.9% | 0.4%; 0.1% |
| Dense overdetermined MQ, `m = 2n`, n = 10 to 20 | `n` essential | 4–5 | 3–4 | 77–20,900 | 0.8–64.2% | 0.1–72.8% |

- **MQ10 and the dense MQ rows are different systems.** MQ10 is the ladder's sparse generator. The
  wide corpus's MQ10, 11 and 12 are full quadrics with no dominated element at all. Nothing said
  about one holds for the other.
- **The run has changed since #936.** MQ10 was 65 batches and 585 elements at `3d46b15f`, and
  Cyclic-7 was 3,083 elements. They are 11 batches with 402, and 883 now. #961's change (`1c44aac6`)
  is the likely cause, inferred and not bisected. Cyclic-7's 8.7% tail is gone.
- **A batch is the granularity.** Rows reduced in the batch that completes the basis cannot be
  skipped. On 14×28 that batch is 83% of the run.

## 4. What the two criteria would save, and cost

**Criterion 1.** It fires early on the rows below and on no other. Costs are in the operations the
check makes: for each pair still uncertified, its lcm, and one lead-mask test per element for each
lcm examined, stopping at the first open one. "All degrees" checks after every degree. "Quiet
degrees" checks only after a degree that added no finally essential element, and reaches the same
stop. An engine would test for a new undominated lead, which skips at least as many checks.

| Row | Fires after batch | Saved: entries | Saved: products | Mask tests, all degrees | Quiet degrees |
|---|--:|--:|--:|--:|--:|
| MQ10 (ladder), both fields | 10 of 11 | 1.22 M (37.5%) | 1.65 M (2.0%) | 14.8 M | 5.7 M |
| sparse MQ10, seed 1 | 17 of 18 | 8.7 M (19.5%) | 8.3 M (1.4%) | 160.9 M | 33.9 M |
| seed 2 | 11 of 14 | 17.4 M (53.9%) | 36.4 M (4.6%) | 171.0 M | 46.2 M |
| seed 3 | 12 of 13 | 6.5 M (23.8%) | 6.3 M (1.0%) | 47.1 M | 6.0 M |
| seed 6 | 11 of 12 | 7.8 M (28.4%) | 21.0 M (3.0%) | 71.3 M | 15.9 M |
| sparse MQ12, seed 12 | 19 of 22 | 157.6 M (55.5%) | 253.0 M (4.1%) | 734.5 M | 126.3 M |

The other runs with a tail (sparse n = 8, seed 5, n = 11, bilinear, the overdetermined rows) keep an
lcm that only the last batch's degree certifies. On Katsura, Eco, Noon, Cyclic and square dense MQ
the bound lies one degree *above* the engine's last one. The reading of that, not measured, is that
the signature criteria drop the pairs that set it. EGP's Table 1 shows the same for
Cyclic-7 (`d_B` = 24, F5 ends at 23).

**Criterion 2.** The check that succeeds is counted. The failed attempts before it are not, so each
cost is a lower bound. A product is one reducer term past the lead, the unit of the engine's
`coefficient_products`. The reducer is the fewest-terms element that divides.

| Row | Run | Tail | Plain check: S-polynomials, products | Signature-aided: S-polynomials, products | Aided ÷ tail |
|---|--:|--:|--:|--:|--:|
| MQ10 (ladder) | 81.0 M | 9.7 M | 1,747; 261.8 M | 130; 34.5 M | 3.5 |
| sparse MQ10, seeds 1, 2, 3, 5, 6 | 70–801 M | 12–84 M | 1,625–3,677; 406 M to over 2,000 M | 9–121; 15–112 M | 0.2, 1.4, 1.4, 1.6, 0.2 |
| sparse MQ11; MQ12 | 7,084 M; 6,150 M | 35 M; 395 M | over 7,500; over 2,000 M | 12, 70 M; 10, 30 M | 2.0; 0.08 |
| Katsura-9; Eco-11; Noon-8 | 3.7 M; 74 M; 2.5 M | 0 | 44 M; 386 M; 72 M | – | no tail |

The plain check costs 2.0 to 5.8 times the whole run on every sparse n ≤ 10 row where it finished,
and 4 to 29 times on Katsura, Eco and Noon, where there is nothing to win. That agrees with RS's 17×
loss on katsura11. The aided check would pay on three sparse rows, if its first attempt were at the
right degree, and nothing available before the run tells them from the others.

## 5. The case that pays: pairwise coprime leads

A planted overdetermined quadratic system has one solution. When the engine finds it, the minimal
leads fall from hundreds to the `n` variables. Those are pairwise coprime, so by the product
criterion they are a Gröbner basis of the ideal they generate, and the whole check is whether each
input reduces to zero. Such a reduction substitutes the point.

| Dense planted MQ, `n×m`, GF(32003) | Complete after batch | Targets after | Products after | Check, products |
|---|--:|--:|--:|--:|
| 10×20 | 3 of 4 | 244 of 544 | 19.0% | 5,500 |
| 11×22 | 3 of 4 | 539 of 901 | 37.0% | 7,744 |
| 12×24 (also GF(31) and 2³¹−1: 56.9%, 57.0%) | 3 of 4 | 1,071 of 1,512 | 57.0% | 10,608 |
| 13×26 | 3 of 4 | 1,942 of 2,458 | 72.8% | 14,196 |
| 14×28 | 4 of 5 | 77 of 3,262 | 0.1% | 18,620 |
| 15×30 | 4 of 5 | 354 of 4,287 | 0.7% | 24,000 |
| 18×36 | 4 of 5 | 5,837 of 12,204 | 22.0% | 47,196 |
| 20×40 | 4 of 5 | 20,900 of 29,618 | 56.3% | 70,000 |
| 12×18 | 4 of 5 | 1,517 of 2,472 | 39.2% | 7,956 |
| 10×13; 12×15 | 5 of 6; 6 of 7 | 205; 363 | 3.5%; 1.8% | 3,575; 6,630 |
| 10×11; 12×13 | 10 of 11; 12 of 13 | 10; 12 | 0.0% | 3,025; 5,746 |

- The tail batch adds no element. Every target reduces to zero or to a singular row.
- Its size follows how far into a degree the collapse comes. `n = 13` to `14` crosses a step, so the
  share is a sawtooth in `n` and not a trend.
- `sig_f4_study --engine entry` routes the 12×13, 12×18 and 12×24 rows (GF(32003), one worker) to the
  signature engine, so the tail is on a shipping path. M35's panel rows `mq-dense-15-s15` and
  `mq-dense-18-s18` are the same family at other seeds. At GF(32003) `mq-dense-15-s15`, run apart from
  the records, gives the 15×30 row's counts exactly. `mq-dense-18-s18` was not run.
- Unplanted 12×24 is the unit ideal, where the engine already stops at the constant.

## 6. Recommendation

1. **MQ10: no-go.** The chain bound reaches one of its two tail batches, 2.0% of the products and
   37.5% of the entries, for 5.7 M mask tests. At `3d46b15f` the issue's clocks gave that last batch
   12% of the one-worker stage time (54 of 457 ms). That was before later milestones' symbolic-stage
   work, so 12% is an inferred ceiling and not a measurement. If someone reopens it, the thing to
   time is the quiet-degree check on sparse MQ, on the bench host.
2. **Side check in general: no-go.** Away from the coprime case the plain check costs at least twice
   the run wherever it finished, Cyclic aside (0.9 and 1.0 times, with next to no tail to win). On
   the 9 capped rows it passed 2·10⁹ products, at least 5 times the tail where there is one. The
   aided check beats the tail on three sparse MQ rows only.
3. **Coprime leads: go, as a bounded prototype.** After a finished degree with work left, if the
   minimal leads are pairwise coprime, reduce the inputs by them and stop if all are zero. It is
   exact, needs no signature argument and changes no output, since the reduced basis is unique. The
   trigger is `O(n²)` once the minimal leads are known, and there can be at most `n` of them, so a
   basis with more is rejected by a count. A timed read on the bench host decides it. Filed as a
   follow-up: #1538.

**Measured:** every count above. **Inferred:** any statement about time, the cause of the batch
change since #936, and the cost of a production trigger. **Not verified:** RS's first rule for this
engine, Ars's thesis, and the side check's cost at degrees before the basis is complete.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
