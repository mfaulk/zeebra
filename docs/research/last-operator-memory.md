# How much of conversion memory can an implicit last operator save? (#1966)

**Verdict:** rejected. At D = 16,807 the last operator is 6.17% of conversion heap and a matrix-free product costs 7.0–10.5× the stored one. Borrowing the basis instead (#2182) cuts that peak from 3.52 to 0.66 GB.

**Measured at:** bench stage (§ *Bench host stage*): `3a5609d888bf04242d6d0f6e19ae8e8b83b03d37` (tag `measured/1966-matrix-free`)
(library as `85b87609`), probe [`matrix_free.rs`](../../research/1966-operator/matrix_free.rs),
2026-12-15 UTC, bench host (AMD, 64 cores), Linux 7.3.3, rustc 1.95.0, `--release` (thin LTO),
`taskset -c 32-47`, load average 18–62. Development figures, not a pinned read. The borrowing rows (§ *What to do instead*)
were measured at `fe8a43b806f9d131f1603cf22f35944e847101f0` (tag `measured/1966-borrow`) the same way.
Laptop stage: `3800c2a475ff4dda93d5cac47bac764559a4300a` with
[probe](../../research/1966-operator/probe.rs) at `ad116625`, 2026-12-14
UTC, Apple M4 Pro, macOS 15.7.3, rustc 1.95.0, release without LTO.
Unpinned development measurements. [Reproduction and definitions](../../research/1966-operator/README.md),
[laptop records](../../research/1966-operator/runs.jsonl) and
[bench records](../../research/1966-operator/bench-runs.jsonl).

The laptop stage (below, first three sections) rejected the implicit operator on storage
alone: the issue's gate asked for the operator to be a third of conversion peak on two rows
and it was 5.34–5.89%. The bench stage reads the rows the laptop could only bound, Katsura-14
and Poseidon2 R_P = 3 at D = 16,807, and prices the matrix-free product the gate's second
half asks about.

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

## Bench host stage

[`matrix_free.rs`](../../research/1966-operator/matrix_free.rs) builds the last operator
partially, as the Wiedemann route does, and next to it an implicit operator that stores one
entry per column: a staircase index, or a reference to the basis element whose lead is the
border monomial together with `-1 / lc`. A product walks that element's tail and looks every
tail monomial up in the staircase index. Before anything is timed the probe asserts, for three
vectors, that the implicit forward product, transpose product and transpose split into 2 and 8
blocks equal the stored operator's entry for entry. That held on every row: Katsura-6 over
2⁶⁴ − 353, Goldilocks and 2³¹ − 1, Katsura-7 over 32,003, and the four rows below. The
non-stable control (x² = 1, y² = x) has one border column with no basis lead, so no implicit
product exists there without stored border relations.

Each figure is the median of seven products after a warm-up. Transpose products at 8 and 16
run each of the stored operator's work-balanced column blocks
(`MultiplicationOperator::transpose_blocks`) on its own scoped thread, for both operators.
Stored figures are per stored cell, dense zeros included; implicit figures are per tail term read.

| Row | D | Unit columns | Operator bytes | Peak conversion heap | Share | Product | Stored ns/cell | Implicit ns/term | Implicit ÷ stored |
|---|---:|---:|---:|---:|---:|---|---:|---:|---:|
| Katsura-12 | 2,048 | 66.65% | 10,587,520 | 180,957,536 | 5.85% | forward | 2.026 | 12.831 | 5.35 |
| | | | | | | transpose, 1 | 1.609 | 12.750 | 6.70 |
| | | | | | | transpose, 8 | 0.441 | 2.309 | 4.42 |
| | | | | | | transpose, 16 | 0.398 | 3.320 | 7.05 |
| Katsura-13 | 4,096 | 66.65% | 41,899,200 | 784,420,608 | 5.34% | forward | 2.035 | 16.190 | 6.70 |
| | | | | | | transpose, 1 | 1.619 | 14.538 | 7.56 |
| | | | | | | transpose, 8 | 0.336 | 2.586 | 6.49 |
| | | | | | | transpose, 16 | 0.286 | 2.375 | 7.00 |
| Katsura-14 | 8,192 | 66.66% | 165,894,064 | 3,017,697,752 | 5.50% | forward | 1.971 | 16.143 | 6.84 |
| | | | | | | transpose, 1 | 1.598 | 14.931 | 7.81 |
| | | | | | | transpose, 8 | 0.230 | 2.582 | 9.37 |
| | | | | | | transpose, 16 | 0.145 | 1.931 | 11.14 |
| Poseidon2 R_P = 3 | 16,807 | 90.42% | 216,877,528 | 3,517,053,464 | 6.17% | forward | 1.246 | 13.883 | 10.06 |
| | | | | | | transpose, 1 | 1.789 | 13.891 | 7.01 |
| | | | | | | transpose, 8 | 0.274 | 2.138 | 7.04 |
| | | | | | | transpose, 16 | 0.153 | 1.772 | 10.48 |

The peaks reproduce the laptop's to 0.005% (Katsura-12: 180,957,536 against 180,949,024
bytes). At D = 16,807 one transpose product on 16 threads takes 4.1 ms stored and 43.3 ms
implicit; on one thread 48.4 ms against 339.2 ms. Since the Wiedemann sequence is about 2D
products, the implicit operator would add roughly 2 × 16,807 × 39 ms ≈ 22 minutes at 16
workers to a conversion that took 360 s here, to save 216 MB of a 3.52 GB peak (the implicit
column table is 1.08 MB). The process peaked at 7.92 GB RSS (`/usr/bin/time`), with the graded
basis from F4 (185.6 s) live throughout.

**Why the indirection costs 7–11×.** A stored sparse cell is a 16-byte (index, value) pair read
in order; a dense cell is 8 bytes. The implicit product reads a 56-byte (monomial, coefficient)
term (N = 12 or 14 u32 exponents and a u64) and hashes the monomial into the staircase map, a
random access into a D-entry table, for every term. That is the 8× byte ratio #2154 predicted
plus a hash per cell. Precomputing each term's staircase index would remove the hash, but an
index per term is a stored operator again.

**Gate.** Both halves fail on every row read: the operator is 5.3–6.2% of peak, never a third,
and the implicit product is 4.4–11.1× the stored one against a 1.2× ceiling. The probe stays in
`research/`; nothing ships behind an option.

## What to do instead: borrow the basis (#2182)

`QuotientAlgebra::build` copied the graded basis (`source: basis.to_vec()`) while the caller
still held it. #2154 measured that copy at 2.85 GB of R_P = 3's 3.52 GB conversion peak. The
conversion now builds its algebra with `QuotientAlgebra::new_controlled_borrowing`, which keeps
no copy; the Wiedemann attempt, the certificate's shape check and the deferred operators take
the caller's basis by argument. Public constructors still copy, so `source_basis()` and
`coordinates()` behave as before on every algebra a caller can hold.

Same probe and pins, rebuilt with the change
([records](../../research/1966-operator/borrow-runs.jsonl)); the lex bases are those of the
unchanged library, which the full library suite (4,400 tests) and two new equality tests check.

| Row | D | Peak conversion heap, copying | Borrowing | Ratio | Process peak RSS, copying | Borrowing |
|---|---:|---:|---:|---:|---:|---:|
| Katsura-13 | 4,096 | 784,420,608 | 123,024,800 | 0.157 | 1.42 GB | 0.77 GB |
| Poseidon2 R_P = 3 | 16,807 | 3,517,053,464 | 664,555,688 | 0.189 | 7.92 GB | 7.93 GB |

The drop at D = 16,807 is 2,852,497,776 bytes, #2154's 2.85 GB to three figures. The process
peak there does not move because F4, not conversion, sets it; a caller that drops F4's
working state before converting, or a larger D, sees the conversion figure. Conversion took
360 s copying and 322 s borrowing in single development reads, which is inside this host's
noise and is not claimed as a speedup.

With the copy gone the last operator is 216.9 MB of a 664.6 MB peak, 33%, so the storage half
of this issue's gate would now pass on R_P = 3. The time half still fails by 7–11×, so the
verdict stands; a matrix-free operator becomes worth revisiting only with a product that reads
no more bytes than the stored one.
