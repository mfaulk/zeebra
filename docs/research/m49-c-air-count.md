# M49 C: the AIR chain's gap to grobx per monomial by stage, pinned, heights 1–4 (#2753)

**Verdict:** TBD

**Status:** TBD

**Measured at:** TBD

**Issue:** #2753, M49 package C's count; plan [`MILESTONE-EVERY-CELL.md`](../MILESTONE-EVERY-CELL.md) §3 C and §4. Follows the laptop split [`2749-air-stage-attribution.md`](2749-air-stage-attribution.md) (its counters and stage clocks are the instrument here), [`2750-grobx-structures.md`](2750-grobx-structures.md) (the candidates), [`2751-air-tall-chains.md`](2751-air-tall-chains.md) and [`1909-air-chain-attribution.md`](1909-air-chain-attribution.md); Z0 and its cells are package A's ([`m49-a-baseline.md`](m49-a-baseline.md), PR #2764). Records: [`research/2753-air-count/`](../../research/2753-air-count/README.md).

## 5. How each candidate is projected

Every projection is a saving in milliseconds on Z0's call at a height and worker count, worked from
the staged clocks scaled to Z0's call in the same cell (§3) and the one-worker counters (§2), which
are identical at every worker count. Two figures a candidate:

- **Projected**: what the count the build moves says it returns. Where the stage's cost a unit of
  work rises with the height only because of the basis or the width the build removes, the model
  holds that cost at its height-1 figure, so a projection is zero at height 1 by construction and
  is the low side there. Where a two-term fit over heights 1–4 holds to a few percent (§4b), the
  model removes the term the build removes.
- **Ceiling**: every stage the candidate acts on, removed.

| Candidate | Stages it acts on | Projected | Count gate before any timing |
|---|---|---|---|
| #2750 rank 1, pairs over `G_min` (with #1936 and #1938 folded in) | pair update (ceiling adds criteria and selection) | the pair stage at height 1's cost an update, so it grows linearly as grobx's does | `pair_candidates` from 996,166 h² to about `pair_lcms` |
| #2750 rank 1, the reducer search over `G_min` | symbolic preprocessing | the fit `a·columns + b·scan steps`, with the steps falling to half of `G_min` a query | `divisor_scan_steps` per query from 733h to about \|G_min\|/2 |
| #2769, minimization | the final interreduction's minimization half | its n² lead tests fall to n × survivors (the width stays) | `divides` calls |
| #2750 rank 2, columns on sparse keys | construction, extraction | the fits `a·nonzeros + b·columns·N` and `a·terms + b·terms·N`, the width terms removed | full-width monomials written a batch |
| #2750 rank 3, fewest terms and tails | construction, elimination (ceiling adds extraction) | both scaled by grobx plain's entries over Zeebra's initial nonzeros | initial nonzeros against grobx's entries |
| The dispatcher's scan on sparse input | dispatch (call less F4's total) | at height 1's cost an input term | — |
| #1936 alone | pair update | at height 1's cost a candidate | full-width lcms and tests an update |
| #1938 alone | selection | at height 1's cost a reduced pair | queue bytes |
| #1431, linear-generator substitution | — | not projected: see §6 | — |
