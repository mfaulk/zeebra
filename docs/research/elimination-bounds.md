# Elimination-degree bounds: what is proven, what is measured, and where the Gröbner bottleneck sits

**Verdict:** reference. The bound provenance and bottleneck facts the engine's planning notes cite.

**Measured at:** publication bound `2b8aa354`…`43ff9fa4` — the commits that published these figures,
recovered from git rather than recorded at the time ([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)).

**This note is what stayed of `elimination-beyond-grobner.md` when it moved out (#2534).** The
complete original — the feasibility assessment, the per-target published-solution map and the
arithmetic gap list — lives in the repository that owns the models. What the planning notes cite is
kept here: the status of the ideal-degree claim, and the observed location of the bottleneck.

## The `D_I` claim: proven, asserted and measured

Every cost figure in the elimination arithmetic depends on the ideal degree `D_I`. Two sources word
the claim differently and cite different results for it; both primary sources and the theorem one
of them cites have been read. The discrepancy was **a citation error, not a mathematical
disagreement.**

| claim | strength |
|---|---|
| `D_I ≤ d^(k·R_F+R_P)` for Poseidon | **proven upper bound**, under stated genericity |
| `D_I = d^(c·R_F+R_P)` | asserted **equality** in the literature, attributed to a theorem **whose formula drops the `− 2k + 1` term** — the attribution does not hold as quoted |
| `deg Res = d^(2R_F+R_P)`, exactly | **measured here**, three rows, three independent checks — [`resultant-elimination-findings.md`](resultant-elimination-findings.md) §6.3 |

The dropped `− 2k + 1` is a factor of `d^3` at `k = 2`. **Which value is right for Zeebra's
instances is settled by measurement, not by the citation**: on the three measured `t = 16` rows the
resultant degree is `d^(2R_F+R_P)` exactly — 729 at `R_F=2, R_P=2`, where the quoted theorem's
formula would give `3^3 = 27`. So **the repository's figures rest on a proven upper bound plus its
own measurement that the bound is attained on these instances**, and at no point on the misquoted
citation. Why the theorem's formula differs is left open — its system may be normalized differently
— and the note records the numerical disagreement rather than asserting the theorem is wrong.

The consequence is favourable and narrower than an upper-bound-only reading: for the three measured
rows the bound is attained and the degrees *are* predictions. For larger targets they remain upper
bounds — the conservative direction, so no conclusion flips. A related proven bound
(`D_I ≤ (d+2)^(k·R)` for the Anemoi-shaped family) hands a checkable ceiling to an observed
quotient dimension that previously rested on a conjecture.

## The bottleneck has moved off the Gröbner basis

Within the Gröbner approach, [ABM23] observed that the CICO-shaped systems have a lower solving
degree than random ones, so "the bottleneck shifts from the Gröbner basis computation step to
finding an univariate polynomial in the ideal" — and 2026/1905 confirms it in practice: "the
bottleneck for the Gröbner basis attack comes from the change-of-ordering step, which is performed
using the FGLM algorithm". That is Zeebra's FGLM, and it is the stage the order-conversion work is
aimed at.
