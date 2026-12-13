# Weighted and block orders in signature F4 (#1988)

**Verdict:** pending. Keep the total-degree restriction. Positive weights admit a bounded opt-in design. General block orders need a new exponent safety argument. Neither has the required family result.

**Status:** design audit at `755330ca`, no engine change or performance measurement.
Part of [#1931](https://github.com/mfaulk/zeebra/issues/1931). Reopen a build only for
a contained design and a family showing at least 1.5× from grading in
[#1986](https://github.com/mfaulk/zeebra/issues/1986) or
[#1989](https://github.com/mfaulk/zeebra/issues/1989). Both are open without such
a result at this read. No build issue filed.

## Three uses of degree

The engine needs a **term order** to decide a legal reduction, a **queue key** to
choose a batch and a **bound** on arithmetic before constructing products. They
coincide only in part even today. The simplest safe change for positive weights
keeps the first, replaces the second and proves the third again.

The references below are to [the signature engine](../../src/grobner/sigf4/).
Line numbers refer to the inspected revision.

| Site | Dependency and required action |
|---|---|
| [engine.rs](../../src/grobner/sigf4/engine.rs) 613–625, 991–999 and [dispatch.rs](../../src/grobner/sigf4/dispatch.rs) 379, 659 | The direct engine admits grevlex and opt-in graded lex (#961). The explicit dispatcher also checks order before choosing either route. The adaptive attempt can decline and let conventional F4 run. Keep dispatch unchanged for a direct opt-in experiment. |
| [signature.rs](../../src/grobner/sigf4/signature.rs) 10–41 and engine 682–705, 1156, 1300–1344 | Each nonzero monic input starts at its lead with a generator index. The BTreeMap key is the **shifted signature's total degree**, despite the position-first comment. The minimum bucket is stably sorted by full signature and equal signatures grouped. Change the key, preserve that sort and grouping. |
| Engine 1113–1121, 1174–1180, 2894 onward and [pairs_team.rs](../../src/grobner/sigf4/pairs_team.rs) | Ratio ranks compare crossed products in the requested order. Keep the index tie, singular-pair test, larger Koszul term and regular pair winner identical between serial and team paths. The lcm degree alone cannot select the bucket. |
| [table.rs](../../src/grobner/sigf4/table.rs), [lead_index.rs](../../src/grobner/sigf4/lead_index.rs), syzygy buckets in signature.rs | Packed exponent keys with carry detection or additive hashes with exact equality identify terms. Hash weights have no grading meaning. The trie follows componentwise divisibility and prunes by ratio rank. Masks, equal-index divisibility and these keys survive unchanged. Packing fallback cannot repair an already overflowing exponent. |
| Engine 1513–1525, 1577, 1754, [sorting.rs](../../src/sorting.rs) and [lane.rs](../../src/linalg/lane.rs) | Serial and team symbolic preprocessing sort columns by descending ring order. Multiplying a row preserves that order. Lane pivots need increasing column positions after the lead. The lane sees positions, never degrees. Keep full signature comparisons for pivot eligibility, including parallel claims. |
| Engine 2049–2056, 2502–2522 and 1384 | Promotion can turn a larger-signature reducer into a target of the same degree. Compare bucket keys here too. Retain strict signature increase, uniqueness and syzygy checks. Label statistics, observer events, timeouts and prefix boundaries with the grading used. |
| [coprime_stop.rs](../../src/grobner/sigf4/coprime_stop.rs) 42–73 and [interreduce.rs](../../src/grobner/sigf4/interreduce.rs) 159–175, 282 | Checking only after a degree drains is a cost choice. Pairwise coprime minimal leads give a GB of the selected elements' ideal. Provenance and zero remainders of **all** inputs prove equality. Every proper divisor precedes its multiple in any admissible order, enough for the ascending minimal-lead scan. Keep final interreduction in that same order. |
| Engine 723–734, [carry.rs](../../src/grobner/sigf4/carry.rs) and [lead_ideal.rs](../../src/grobner/sigf4/lead_ideal.rs) | The twice-degree guard protects u32 arithmetic. A handover after a completed scalar degree also exposes its meaning to callers. Keep fixed-degree carry and graded-lex stall heuristics disabled for new orders until separately specified. |

## Which proof transfers

Use the [RFC's theorem labels and hypotheses](signature-f4-rfc.md) (§§3–4).
Write Lᵢ for the leading monomial of input i under the requested order. Compare
module terms a eᵢ by (a Lᵢ, i), ring order first. At fixed i, multiplication by Lᵢ
preserves and reflects strict comparison. A common multiplier preserves comparisons
between indices too, including ties. The image lies in a well-ordered set with a
finite index tie-break. This proves compatibility and well-foundedness for both
orders. Divisibility at equal index cancels the common shift.

| RFC statement | Disposition |
|---|---|
| §3.1 shifted Schreyer, §3.2 regular reduction, T6 | Unchanged. Subtracting a strictly smaller labelled multiple leaves the module lead intact. A zero image therefore witnesses a syzygy. Equality of degrees never authorizes a pivot. |
| §4 steps 1–2, T1 and step 5 | Unchanged. Row combinations give provenance, input coverage gives the reverse inclusion, and interreduction gives uniqueness **for the chosen order**. |
| T2, §3.4 and §4 step 3 | Unchanged with the same up-to-signature hypothesis. Syzygy divisibility, rewrite coverage, singular top reduction and product discards still need their original witnesses. A processed bucket alone proves no such coverage. |
| T3 | Still applies to increasing-signature RB. Sorting inside one bucket does not imply that newly generated work globally follows the last signature visited. Use T4 for batching. |
| T4–T5, §4 step 4, §6.1 | Correctness and termination transfer under Algorithm 8. Select a nonempty subset of pending work, visit targets in signature order, reduce by strictly smaller old multiples and earlier batch results unmultiplied, then insert together. Preserve the same rules for promotions and parallel claims. Arbitrary subset selection gives no license to drop pending work. |
| T7 and §§3.5, 3.7, 7, 9 | T7's zero-free guarantee remains unavailable for Schreyer. Restate degree selection and sugar bounds for weights. Scalar degree compatibility fails for general products of blocks. Neither the RFC's scope restriction nor its performance expectations are termination theorems. |

## Positive integral weights

Use D(a eᵢ) = w·exp(a Lᵢ), computed from the shift already stored. The
[weighted comparator](../../src/poly/multivariate/monomial_order.rs) compares D
first and then breaks ties. With homogeneous inputs under w, all terms of a
multiple have its shifted degree. A pivot cancellation aligns one monomial, so
both rows have that degree and every surviving term retains it.

For mixed input replace equality by an upper bound. Initially every term is at
most Lᵢ in ring order. Multiplication preserves the inequality. A strictly smaller
signature contributes terms no larger than the target shift, even if only the
index broke a tie. Thus each surviving term has weight at most D. A new pair's
signature is the larger of two multiplied signatures, so its weight cannot precede
the newly inserted parent's bucket. Drain repeated equal keys before reporting a
finished degree. This argument needs neither homogenization nor equality between
a remainder's degree and its label.

For example, order x,y by weights (3,1). The inputs x and x + y² have equal shifted
weight 3. Reducing the second by the first leaves y² at weight 2, with total degree
**increasing** from 1 to 2. Reassigning its signature from its new lead would lose
the original label. Selecting y² ahead of x by weight also reverses their total-degree
queue order. Keeping total-degree buckets loses the sugar interpretation even when
the final comparison inside each bucket is correct.

For a conservative first implementation validate arity and positive weights and
compute input weights in checked wide arithmetic **before** sorting. The current
`WeightedOrder::weighted_degree` panics on u64 overflow. Refuse any input or
processed bucket above floor(u32::MAX/2) with a typed budget result. Each exponent
is bounded by its weight. In a bucket D all admitted basis signatures and leads
have weight at most D. A ratio cross-product or Koszul term has weight at most 2D.
A pair multiplier divides the opposite lead. A symbolic reducer multiplier divides
its column, so its temporary signature also fits 2D even if ineligible. Its polynomial
tail stays at or below the column in ring order. Check the next key again before
processing it. Guard **all** input weights up front because the coprime check can
reduce a generator still waiting in the queue. This bound deliberately rejects
some representable heavy weights. A tighter per-coordinate policy can wait.

## Product of graded blocks

For the current two contiguous blocks compare the full first block, then the full
second block. The same shifted order above works. A lexicographic pair of block
degrees need not refine it. With graded lex on (x₁,x₂) before (y), x₁ outranks
x₂ y², although (1,0) precedes (1,2) in ascending degree tuples. Comparing that
tuple before the first block's tie-break would change the ring order.

A compatible bucket prefix is the **entire first block monomial** followed by
the second block degree, then sort by full signature inside. This can fragment
batches. More seriously, x outranks yᴹ for every M in (x) before (y).
Reducing xᴷ by x − yᴹ can reach yᴷᴹ. Neither a first-block degree nor twice
the incoming total degree bounds that exponent. No finite positive weight on
these variables reproduces this order for all M.

A narrower experiment could first verify that every generator is homogeneous
in each block. Then each row stays in a single shifted multidegree by the same
cancellation argument. Different multidegrees share no pivot monomial. Total
degree can still bound exponents and select T4 subsets, retaining full block
comparisons inside. For mixed inputs require checked products throughout
symbolic closure, ratio and pair construction, coprime reduction and final
interreduction, with typed refusal before overflow. A different queue key alone
does not solve this.

## Scope and tests before enabling anything

Estimated changed Rust lines, excluding tests, based on the sites above. These
are planning ranges for a direct opt-in route with dispatch unchanged.

- Weighted, roughly 150–250 lines. Allow 40–70 for admission and checked input
  grades, 60–100 for queue, promotion and guard plumbing, and 50–80 for reporting
  and option interactions.
- Verified block-homogeneous only, roughly 100–180 lines for validation, admission
  and boundary semantics while retaining scalar buckets. General blocks, roughly
  400–700 lines for a new key and reporting (100–180), fallible product creation
  across the paths above (200–350) and error propagation through teams (100–170).
  The general case is outside the contained experiment.

Test against conventional F4 **in the identical order** and certify each result.
Check sorted reduced coefficients, generator remainders and S-pairs. Include
all-one weights against graded lex and grevlex with matching ties, all three
weighted tie-breaks, unequal homogeneous weights, mixed inputs above, duplicate
and zero generators, a unit ideal, both block orientations and nontrivial first
block ties. Reject arity mismatches, zero weights, sum overflow and oversized
products before any panic in debug or release. Exercise the exact guard boundary.

Cross-check ratio ranks against explicit products, trie against linear scan,
packed keys against hashed fallback, and each regular pivot with signature checks
on. Force a same-key promotion and a later-key reducer, a zero row and a singular
pair. Compare serial and parallel runs, lane and field arithmetic, and coprime
stop on and off including a pending input with nonzero remainder. Keep existing
unsupported-order and graded-lex opt-in tests and the total-degree equality corpus.
