# Exact acceptance for randomized zero skipping: the final check and the batch check (#955)

**Verdict:** rejected — exact final and batch checks cost too much on the measured rows

**Status:** laptop stage, 2026-11-28. Answers research questions 2 and 3 of #955. Question 1 is
settled in [`hilbert-count-acceptance.md`](hilbert-count-acceptance.md) (#1038, prototype #1080).
**Measured at:** `15a70eb8` (`main`) plus this branch's
[`examples/zero_acceptance_cost.rs`](../../examples/zero_acceptance_cost.rs). The example is new,
and no library source changed. Built with `--release --features research-work`,
`CARGO_PROFILE_RELEASE_LTO=thin`, `CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`, on a macOS/arm64
laptop (M4 Pro). The runs were unpinned, one worker, with other agents' builds running.
**Figures:** the decision rests on **coefficient products** from the serial `linalg::work` census.
Those counts are deterministic and do not depend on the machine. The walls are single unpinned
development runs, shown only for scale.
**Related:** #714 ([`grobx-randomization.md`](grobx-randomization.md)), #835
([`m29-grobx-attribution.md`](m29-grobx-attribution.md)), #1184
([`monte-carlo-zero-skipping.md`](monte-carlo-zero-skipping.md), merged in #1230).

## Decision

**No-go. The exact randomized route is closed, both at the final check and at batch level, for the
inputs the Hilbert certificate refuses (Eco-12, sparse MQ10).** No prototype issue is filed.

1. **The final check costs more than the work it would save (RQ2).** Batched as F4 matrices, with
   the product, chain and Gebauer–Möller criteria, Buchberger's check on the returned basis does
   **1.32–1.95× the products of every zero reduction the exact run performs**. That is
   **1.23–1.78× the whole exact run**. A free screen, one that skipped every zero row at no cost,
   would still be **1.30–1.87× the exact run's work** once the check is added. With #1184's
   actual screen it is 2.01–2.65×.
2. **No batch-level exact acceptance is cheaper than reducing the batch (RQ3).** Any deterministic
   test that sees the rows only through reductions of linear combinations needs at least as many
   reductions as the block has rows (§3.1). The other exact certificates either recompute the same
   products or need the Hilbert function in advance. The residual audit, the cheapest exact batch
   check, repeats the zero-row work, which is 91–93% of the run.
3. **Where an exact route exists, it is already filed.** On MQ11 / Goldilocks and Katsura-11 the
   per-degree Hilbert count is exact and cheap (#1038, 1.2–2.2% of the run). It is prototyped in
   #1080. On Eco-12 and MQ10 / 2³¹−1 the only exact way to avoid zero reductions that Zeebra has
   is signatures (M32 and later).
4. **Q4 (Monte Carlo) is reached, and it remains the owner's decision.** #1184 has already built it
   as a separate opt-in API (`f4_monte_carlo`, `MonteCarloBasis`) with a stated whole-call bound.
   That PR is merged as #1230, so no new Q4 issue is opened. This note adds one fact to that
   decision. Turning the mode into a Las Vegas algorithm with `certify` is not a cheap upgrade: the
   check alone exceeds the exact solve.

## 1. What was measured

`cargo run --release --features research-work --example zero_acceptance_cost -- --target T`. The
binary runs four arms in one process, all serial.

| Arm | What it is |
|---|---|
| `exact` | Shipping conventional F4. Its census splits products between rows that end zero and all others. |
| `monte-carlo` | #1184's `f4_monte_carlo`, seed 1. Its total is the elimination products plus the screen's own products. |
| `batched-check` | F4 run on the returned basis `G` as its input, plus the normal forms of the input generators. |
| `naive-check` | `certify_f4_output`: serial normal forms over the same pairs, with a 120 s budget. |

**Why the batched check is exact.** F4 with the product, chain and Gebauer–Möller criteria computes
a Gröbner basis of `<G>`. Its chain criterion is sound here because the history it relies on is the
check run's own, not the solver's. So `G` is a Gröbner basis exactly when that run returns `G`
unchanged. Every pair row the check builds is a reduction to zero that it pays for in full. Input
membership `F ⊆ <G>` is checked beside it as `|F|` normal forms. Containment `G ⊆ I` holds by
construction, because every screened row is a combination of ideal rows. Together these give exact
acceptance. A run that fails finds the missing pivots itself, and continuing it is the repair. The
example's test checks that the check accepts Katsura-5's basis. It also checks that the check and
membership together refuse every copy of that basis with one element removed.

## 2. Measured costs (RQ2)

Products are in millions of coefficient products.

| Target | Exact run | … on zero rows | Zero rows | Monte Carlo run | Batched check | Check pairs (all zero) | Membership |
|---|---:|---:|---:|---:|---:|---:|---:|
| MQ10 / 2³¹−1 | 542.0 | 493.2 (91.0%) | 1,528 | 456.2 | **963.4** | 1,747 | 332 products |
| Katsura-11 / 2³¹−1 | 4,556.3 | 4,240.7 (93.1%) | 3,936 | 3,563.7 | **5,585.6** | 4,460 | 1,531 products |
| Eco-12 / 2⁶⁴−353 | 6,030.3 | 5,511.7 (91.4%) | 6,331 | 7,775.7 | **8,200.1** | 6,606 | 1,495 products |

The zero-row figures match the M29 census (6,331 zero rows and 5.51 G products on Eco-12, 1,528 and
91% on MQ10). Every Monte Carlo basis equals the exact basis. Every check accepted.

**The Las Vegas ledger.** Each figure is the route's total over the exact run's total.

| Target | Check ÷ exact run | Check ÷ zero-row work | Free screen + check | #1184 screen + check |
|---|---:|---:|---:|---:|
| MQ10 / 2³¹−1 | 1.78× | 1.95× | 1.87× | 2.62× |
| Katsura-11 / 2³¹−1 | 1.23× | 1.32× | 1.30× | 2.01× |
| Eco-12 / 2⁶⁴−353 | 1.36× | 1.49× | 1.45× | 2.65× |

A free screen keeps only the work on rows that give pivots: 48.8, 315.6 and 518.6 M products. That
is the most randomization could save. grobx shows what an efficient screen achieves. On MQ10 /
2³¹−1, plain-only, combinations take grobx from 278.9 M to 41.5 M matrix products, a 6.72× cut
(#714). On Eco-12, grobx's whole run is 474.8 M charges (#835). Both are below the free-screen
row of this table, so they are upper bounds on the saving that no real screen exceeds. **The check
alone costs more than the exact solve on all three rows**, so no screen, however good, can win
under this acceptance.

**Why the check costs more than the work it replaces.** It has more rows, and each row costs more:

- It reduces every surviving pair of the *final* basis. That is 1,747, 4,460 and 6,606 pairs,
  against the exact run's 1,528, 3,936 and 6,331 zero rows.
- Its pairs sit at the top degrees, against a complete reducer set. The cost per row is 551 K,
  1,252 K and 1,241 K products, against 323 K, 1,077 K and 871 K per zero row in the exact run.
- The chain criterion removed nothing beyond Gebauer–Möller's static set. The check's pair count
  equals `certify_f4_output`'s exactly on all three rows.

The exact run's zero reductions are themselves the evidence of completeness. Randomization skips
that evidence, and the check has to rebuild it at a later and more expensive point.

**Batching does pay over serial normal forms, as wall time.** The figures are unpinned and
indicative only:

| Target | Exact wall | Batched check wall | Naive check wall |
|---|---:|---:|---:|
| MQ10 / 2³¹−1 | 0.67 s | 1.07 s | 36.6 s |
| Katsura-11 / 2³¹−1 | 4.98 s | 7.16 s | >120 s (3,458 of 4,460 pairs) |
| Eco-12 / 2⁶⁴−353 | 9.73 s | 11.50 s | >120 s (4,277 of 6,606 pairs) |

So the batched form removes the 2–67× serial overhead that `hilbert-driven.md` §5 recorded. It does
not remove the work. Both the exact arm and the check arm ran under the same per-row clocks
(`measure_discovery`), so their walls are comparable with each other, but not with production
walls.

**Narrower checks do no better.** The only rows that can hide a lost pivot are those in discarded
blocks. A deferred check that re-reduces only those rows modulo `G`, against the run's own pair
history, is sound. But those rows are all of the zero rows (rows ruled zero = zero rows on every
target in #1184 §6). Re-reducing them costs about the zero-row work, which is §3.2's residual audit moved to
the end of the run.

## 3. Per-batch acceptance (RQ3)

The batch-level question: after screening a block, can the claim "these rows add nothing to the
pivot span" be confirmed exactly for less than reducing them?

### 3.1 Combination tests cannot be exact with fewer reductions than rows

**Setting.** A block holds rows `v_1..v_b`, the pivot span is `P`, and the residuals are
`r_i = v_i mod P`. A test learns about the block only by reducing combinations `c = Σ λ_i v_i`
modulo `P`. Each reduction reveals whether `c ∈ P`, and if not, its residual. It may choose each
`λ` after seeing the earlier answers.

**Claim.** If the test accepts "every `r_i = 0`" after `k < b` zero answers, some block with a
nonzero residual makes it accept as well.

**Proof.** Run the test on a block whose residuals are all zero. Every answer is "zero", so the
test makes some fixed sequence of queries `λ^(1..k)`, and `k < b`. That `k × b` system has a nonzero
solution `μ`. Take any `w ∉ P` and set `v'_i = v_i + μ_i w`. Each queried combination of the `v'`
adds `(Σ_i λ^(j)_i μ_i) w = 0` to its residual. So every answer is unchanged, the queries are
unchanged, and the test accepts, but `r'_i = μ_i w ≠ 0` for some `i`. ∎

So an exact combination test needs at least `b` reductions per block. A combination is denser than
any row in it, so each of those reductions costs at least as much as a row. That is the same work
as reducing the rows. Randomization escapes the bound only by accepting a failure probability:
`α^r` per test, `β_t` per block (#1184 §2), which is Q4.

### 3.2 The other exact certificates

| Certificate | Exact? | Cost against reducing the block |
|---|---|---|
| Residual audit: reduce every row against the final pivots | yes | About the zero-row work (91–93% of the run). Monte Carlo plus audit is at least 1.75× (MQ10), 1.71× (Katsura-11) and 2.20× (Eco-12) the exact run. grobx's native audit measured 1.30× slower than its own deterministic plain reduction (#714). |
| Dependency witness: `v_i = Σ c_j p_j` supplied, then checked | yes | Checking the witness evaluates the same products the reduction computes. Producing it is the reduction. |
| Minors or determinants bounding the rank from above | yes | Not cheaper than elimination for these sparse, nearly square matrices. |
| Per-degree Hilbert count (RQ1) | yes | Cheap (1.2–2.2%), but only where `H` is known in advance. It refuses Eco-12 and MQ10 / 2³¹−1 (`hilbert-count-acceptance.md` §8). |
| Rank from a second prime or a learned trace, as in msolve | no | Correct only with high probability over the choice of prime. That is Q4. |
| Wiedemann rank, Freivalds checks, randomized certificates of rank | no | The verifier is randomized. That is Q4. |

**So RQ3 closes the route at batch level.** On the rows RQ1 refuses, no exact batch acceptance is
cheaper than the reduction it would replace.

## 4. What this does not show

- **Walls are laptop figures.** The decision does not depend on them. The product ratios are
  machine-independent, and every one exceeds 1. A bench-host A/B under `tools/bench-job` would only
  confirm walls that the counts already decide.
- **Only Zeebra's own F4 was tried as the checker.** A checker that is faster per product would
  scale both sides. Check products exceed the skipped products, so the ordering would hold unless
  check rows were reduced several times more cheaply than solve rows. Nothing in the census
  suggests that, since the check rows are wider (§2).
- **One seed of #1184's screen.** Its counts are seed-independent on these rows (#1184 §6). The
  free-screen column does not depend on the screen at all.
- **MQ11 / Goldilocks was not run.** RQ1 already covers it exactly, so it is outside the question
  this note answers.
- **Signature F4 is out of scope.** A final span check cannot certify signature-prefix syzygies
  (#714), so this ledger does not carry over to that route.

## Reproduce

```sh
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
for t in mq10-m31 katsura11-m31 eco12-wide64; do
  cargo run --release --features research-work --example zero_acceptance_cost -- \
    --target "$t" --certify-budget-s 120
done
cargo test --features research-work --example zero_acceptance_cost
```
