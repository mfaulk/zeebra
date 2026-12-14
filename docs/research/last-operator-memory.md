# How much of conversion memory can an implicit last operator save? (#1966)

**Verdict:** rejected for the current layout. The last operator occupied
5.34% to 5.89% of peak conversion heap on the laptop. The threshold for
building a second implementation was one third on two rows. The larger
archived rows also fall below that threshold. Investigate the copy of
the graded basis first.

**Measured at:** `3800c2a475ff4dda93d5cac47bac764559a4300a` with
[probe](../../research/1966-operator/probe.rs) at `ad116625`, 2026-12-14
UTC, Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release without LTO.
Unpinned development measurements. [Reproduction and definitions](../../research/1966-operator/README.md)
and [records](../../research/1966-operator/runs.jsonl).

## What stays live

Each row ran in its own process. After computing the graded basis we
measured the extra live heap during a complete conversion with Wiedemann
requested and eight product workers allowed. All three conversions took
that route. The operator bytes include the column array and its payloads.
Tail bytes count occupied monomial and coefficient pairs, including their
layout padding. Hash table slack, control bytes and leads cost extra.

| Input | D | Standard columns | Dense columns | Operator bytes | All basis tails (bytes) | Tails used by last operator (bytes) | Peak extra heap (bytes) | Operator share |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 2,048 | 1,365 (66.65%) | 572 | 10,587,520 | 82,896,520 | 58,906,624 | 180,949,024 | 5.85% |
| Poseidon2 RP2 | 2,401 | 2,143 (89.25%) | 258 | 5,013,288 | 35,119,504 | 31,720,416 | 85,126,112 | 5.89% |
| Katsura-13 | 4,096 | 2,730 (66.65%) | 1,111 | 41,899,200 | 371,225,152 | 263,421,632 | 784,403,760 | 5.34% |

[Partial construction](../../src/grobner/fglm/quotient_algebra.rs)
copies the source with `basis.to_vec()` while the operator is live.
It also keeps the border data for possible classical fallback, including
coordinate lists cloned during column assembly. On Katsura-13 the occupied
tail slots alone in the copied basis account for 371 MB. A useful next
experiment would measure borrowing the source for the lifetime of one
conversion while preserving the owned public algebra and fallback.

## Why the larger rows cannot reach the threshold here

On a readable staircase, every product of the last variable with a
standard monomial either stays standard or is a basis lead with a
standard tail. Multiplication by a fixed variable is injective on
monomials. Thus distinct border columns use distinct basis elements.
If E is the operator's stored nonzero count (excluding standard
columns), at least E copied tail terms coexist with the operator.
Each contains N u32 exponents and an eight-byte coefficient. For
operator bytes B this bounds the share by B / (B + (4N + 8)E).

The [M43 records](../../research/1845-v-adoption/README.md) at
`9b61b17146f98443ad2b1c0fb4346b9183c4b0ba` give the following
bounds. All three 16-worker Z0 attempts per row built one operator
and needed zero normal forms. The layout and read-off rule are the
same. The archived `unit_columns` counts all N variables, so dividing
it by D would give an invalid last-variable share.

| Input | D | E | Operator bytes | Minimum copied tail bytes | Upper bound |
|---|---:|---:|---:|---:|---:|
| Katsura-14 | 8,192 | 16,127,253 | 165,894,064 | 1,032,144,192 | 13.85% |
| Poseidon2 RP3 Goldilocks | 16,807 | 24,421,474 | 216,877,528 | 1,367,602,544 | 13.69% |

There is a bound even without a run. On these 64-bit layouts with
adaptive storage, B ≤ 24D + 16E. The [column array](../../src/grobner/fglm/multiplication.rs)
uses three words per column, and a dense payload is chosen only when
smaller than the sparse pairs. The [staircase](../../src/grobner/fglm/quotient_basis.rs)
holds both a monomial vector and an inverse map. Together they need at
least (8N + 8)D bytes. For N ≥ 6, this exceeds twice the column array,
and (4N + 8)E covers at least twice the payload. The operator therefore
occupies less than one third for any nonempty fully readable case under
these assumptions. This applies to Katsura-15 **if** it is readable.
Its actual counts and the larger rows' last-variable unit shares and
product timings remain bench-host work.

## Product checks and cost

We reconstructed each column independently from the staircase or the
negated tail divided by the leading coefficient. Every entry matched.
Accumulating those entries against a fixed vector reproduced both the
forward and transpose products. On the control with x² = 1 and y² = x,
the column for y times xy instead needs the reduction xy² → x² → 1.
An implicit product there would need a stored border relation or repeated
normal forms. The probe reports that missing lead.

| Input | Forward ns/cell | Transpose ns/cell | Dense-only forward ns/cell |
|---|---:|---:|---:|
| Katsura-12 | 1.056 | 1.279 | 1.046 |
| Poseidon2 RP2 | 0.685 | 1.276 | 0.683 |
| Katsura-13 | 1.064 | 1.292 | 1.057 |

The [msolve layout](msolve-implementation.md) also represents standard
products by indices. It stores the remaining coefficients in dense rows.
Zeebra already chooses dense or sparse storage per reduced column. An
implicit product would instead traverse monomial maps and look up
staircase indices on every pass. We did not time such a kernel because
the storage threshold failed. The table measures the existing operator.
