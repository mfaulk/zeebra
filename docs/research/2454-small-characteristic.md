# The linear recombination in small characteristic: no fallback found (#2454)

**Verdict:** rejected: Lecerf's prime-field kernel is not built, because the fallback it would remove was not met. On 88 polynomials over nine prime fields from GF(3) to GF(32003), the default factorization never needed a recombination budget above 7, where the subset search alone needed up to 39,202 candidates or was refused at 100,000. The probe did find a different defect: over GF(3) and GF(5) one shape does not get through the squarefree step's GCD (#2501).

**Status:** laptop stage, 2026-12-27. Closes #2454.
**Measured at:** `2123e7c1c78bd547c65622de4ca87d61db692fda` (tag `measured/2454-probe`; the branch may be rebased after the read),
2026-12-26 and 27 UTC. Apple M4 Pro laptop, macOS 15.7.3 arm64, rustc 1.95.0, `--release`.
The table is of counts, which do not depend on the machine; the two durations in §3 are
development figures from an unpinned, loaded laptop.

## 1. The question

`factorize/linear.rs` (#2411) groups the lifted factors of a bivariate polynomial by the kernel
of a matrix of their logarithmic derivatives, and takes the grouping only where it is verified.
In characteristic zero, or large against the degrees, that kernel is the span of the
irreducible factors' 0/1 vectors. In a small characteristic it can be larger; the code then has
no answer and goes on to the subset search, which can end in `RecombinationBudgetExceeded`.
#2454 asked how often that happens before building Lecerf's 2010 algorithm, which restricts
the unknowns to the prime field so that the kernel is right in any characteristic.

## 2. The probe

`small_characteristic_recombination` in `tests/multivariate_factorize_small_fields.rs`. For
each polynomial it finds by bisection the smallest recombination budget the factorization
answers with, once by the subset search alone (`with_linear_recombination(false)`) and once by
the default. The linear recombination spends none of the budget, so where it settles the
bivariate stage the second number is what the short search and the search over the groups of
the multivariate lift need, and no more. A fallback would show as a second number near the
first.

The shapes are #2411's: the minimal polynomial of a sum of 2 to 5 square roots, in three
variables and in two, and two products of them. Over a small field the radicands' constants
reduce, so the polynomials differ from field to field and several are reducible; the column
of factors says how many irreducible factors the default found.

| shape | field | variables | terms | degree | factors | smallest budget, subset search | default |
|---|---|---|---|---|---|---|---|
| roots-4 | GF(3) | 3 | 5 | 4 | 1 | 0 | 0 |
| roots-8 | GF(3) | 3 | 21 | 8 | 1 | 5 | 2 |
| roots-16 | GF(3) | 3 | 64 | 16 | 1 | 0 | 0 |
| roots-4, two variables | GF(3) | 2 | 3 | 4 | 1 | 0 | 0 |
| roots-8, two variables | GF(3) | 2 | 5 | 8 | 2 | 1 | 1 |
| roots-16, two variables | GF(3) | 2 | 24 | 16 | 4 | 1 | 1 |
| roots-32, two variables | GF(3) | 2 | 40 | 32 | 8 | 1 | 1 |
| roots-4 x roots-4 | GF(3) | 3 | 15 | 8 | 2 | 3 | 3 |
| roots-8 x roots-4 | GF(3) | 3 | 50 | 12 | 2 | 8 | 6 |
| roots-4 | GF(5) | 3 | 6 | 4 | 1 | 6 | 2 |
| roots-8 | GF(5) | 3 | 24 | 8 | 1 | 7 | 2 |
| roots-16 | GF(5) | 3 | 127 | 16 | 1 | 108 | 2 |
| roots-4, two variables | GF(5) | 2 | 5 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(5) | 2 | 12 | 8 | 2 | 7 | 1 |
| roots-16, two variables | GF(5) | 2 | 31 | 16 | 4 | 2 | 2 |
| roots-32, two variables | GF(5) | 2 | 100 | 32 | 4 | 14 | 3 |
| roots-4 x roots-4 | GF(5) | 3 | 26 | 8 | 2 | 7 | 1 |
| roots-8 x roots-4 | GF(5) | 3 | 59 | 12 | 2 | 12 | 3 |
| roots-4 | GF(7) | 3 | 7 | 4 | 1 | 5 | 2 |
| roots-8 | GF(7) | 3 | 22 | 8 | 1 | 6 | 2 |
| roots-16 | GF(7) | 3 | 140 | 16 | 1 | 3 | 2 |
| roots-4, two variables | GF(7) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(7) | 2 | 11 | 8 | 1 | 2 | 0 |
| roots-16, two variables | GF(7) | 2 | 35 | 16 | 2 | 1 | 1 |
| roots-32, two variables | GF(7) | 2 | 121 | 32 | 4 | 8 | 3 |
| roots-4 x roots-4 | GF(7) | 3 | 28 | 8 | 2 | 3 | 3 |
| roots-8 x roots-4 | GF(7) | 3 | 68 | 12 | 2 | 7 | 7 |
| roots-4 | GF(11) | 3 | 7 | 4 | 1 | 5 | 2 |
| roots-8 | GF(11) | 3 | 27 | 8 | 1 | 114 | 2 |
| roots-16 | GF(11) | 3 | 147 | 16 | 1 | 3 | 2 |
| roots-4, two variables | GF(11) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(11) | 2 | 15 | 8 | 1 | 98 | 0 |
| roots-16, two variables | GF(11) | 2 | 35 | 16 | 1 | 3 | 0 |
| roots-32, two variables | GF(11) | 2 | 132 | 32 | 2 | 3 | 1 |
| roots-4 x roots-4 | GF(11) | 3 | 29 | 8 | 2 | 4 | 3 |
| roots-8 x roots-4 | GF(11) | 3 | 67 | 12 | 2 | 7 | 6 |
| roots-4 | GF(13) | 3 | 7 | 4 | 1 | 6 | 2 |
| roots-8 | GF(13) | 3 | 26 | 8 | 1 | 106 | 2 |
| roots-16 | GF(13) | 3 | 150 | 16 | 1 | 3 | 2 |
| roots-4, two variables | GF(13) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(13) | 2 | 15 | 8 | 2 | 59 | 1 |
| roots-16, two variables | GF(13) | 2 | 37 | 16 | 2 | 3 | 1 |
| roots-32, two variables | GF(13) | 2 | 136 | 32 | 4 | 1040 | 3 |
| roots-4 x roots-4 | GF(13) | 3 | 29 | 8 | 2 | 7 | 1 |
| roots-8 x roots-4 | GF(13) | 3 | 72 | 12 | 2 | 7 | 6 |
| roots-4 | GF(17) | 3 | 7 | 4 | 1 | 6 | 2 |
| roots-8 | GF(17) | 3 | 27 | 8 | 1 | 115 | 2 |
| roots-16 | GF(17) | 3 | 148 | 16 | 1 | 30776 | 2 |
| roots-4, two variables | GF(17) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(17) | 2 | 15 | 8 | 1 | 98 | 0 |
| roots-16, two variables | GF(17) | 2 | 34 | 16 | 1 | 22818 | 0 |
| roots-32, two variables | GF(17) | 2 | 144 | 32 | 1 | 2 | 0 |
| roots-4 x roots-4 | GF(17) | 3 | 31 | 8 | 2 | 2 | 1 |
| roots-8 x roots-4 | GF(17) | 3 | 73 | 12 | 2 | 3 | 2 |
| roots-4 | GF(31) | 3 | 7 | 4 | 1 | 5 | 2 |
| roots-8 | GF(31) | 3 | 27 | 8 | 1 | 96 | 2 |
| roots-16 | GF(31) | 3 | 164 | 16 | 1 | 27700 | 2 |
| roots-4, two variables | GF(31) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(31) | 2 | 15 | 8 | 1 | 98 | 0 |
| roots-16, two variables | GF(31) | 2 | 45 | 16 | 1 | 22818 | 0 |
| roots-32, two variables | GF(31) | 2 | 132 | 32 | 1 | 1 | 0 |
| roots-4 x roots-4 | GF(31) | 3 | 31 | 8 | 2 | 3 | 3 |
| roots-8 x roots-4 | GF(31) | 3 | 73 | 12 | 2 | 8 | 6 |
| roots-4 | GF(101) | 3 | 7 | 4 | 1 | 6 | 2 |
| roots-8 | GF(101) | 3 | 27 | 8 | 1 | 106 | 2 |
| roots-16 | GF(101) | 3 | 162 | 16 | 1 | 31503 | 2 |
| roots-4, two variables | GF(101) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(101) | 2 | 15 | 8 | 1 | 98 | 0 |
| roots-16, two variables | GF(101) | 2 | 43 | 16 | 1 | 22818 | 0 |
| roots-32, two variables | GF(101) | 2 | 153 | 32 | 1 | refused | 0 |
| roots-4 x roots-4 | GF(101) | 3 | 32 | 8 | 2 | 3 | 3 |
| roots-8 x roots-4 | GF(101) | 3 | 76 | 12 | 2 | 8 | 6 |
| roots-4 | GF(32003) | 3 | 7 | 4 | 1 | 7 | 2 |
| roots-8 | GF(32003) | 3 | 27 | 8 | 1 | 109 | 2 |
| roots-16 | GF(32003) | 3 | 165 | 16 | 1 | 29866 | 2 |
| roots-4, two variables | GF(32003) | 2 | 6 | 4 | 1 | 6 | 0 |
| roots-8, two variables | GF(32003) | 2 | 15 | 8 | 1 | 98 | 0 |
| roots-16, two variables | GF(32003) | 2 | 45 | 16 | 1 | 22818 | 0 |
| roots-32, two variables | GF(32003) | 2 | 153 | 32 | 1 | refused | 0 |
| roots-4 x roots-4 | GF(32003) | 3 | 32 | 8 | 2 | 4 | 3 |
| roots-8 x roots-4 | GF(32003) | 3 | 76 | 12 | 2 | 8 | 7 |
| roots-32 | GF(32003) | 3 | 969 | 32 | 1 | refused | 2 |
| roots-32 | GF(101) | 3 | 963 | 32 | 1 | refused | 2 |
| roots-32 | GF(31) | 3 | 917 | 32 | 1 | 39202 | 0 |
| roots-32 | GF(17) | 3 | 903 | 32 | 1 | 0 | 0 |
| roots-32 | GF(13) | 3 | 889 | 32 | 1 | 0 | 0 |
| roots-32 | GF(11) | 3 | 874 | 32 | 1 | 0 | 0 |
| roots-32 | GF(7) | 3 | 802 | 32 | 1 | 2 | 2 |

- **No fallback.** The default needs at most 7 on every row, and never more than the subset
  search.
- **Where the subset search has work to do** (more than 50 candidates, or refused: 27 rows,
  over GF(5) and every larger field), the default needs 0 to 3.
- **GF(3) and GF(7) have no such row**: there these shapes split into few lifted factors or
  into several irreducible ones, and the subset search needs at most 8. The probe says nothing
  about a hard case over those two fields, and none about extension fields, where the shapes'
  constants do not parse.

So on this family the verified kernel was enough below Lecerf's bound, down to characteristic 5
at degree 32. That is a reading of one family of shapes, not a theorem.

## 3. What does not return

The degree-32 shape in three variables returns over GF(7) and above, the last seven rows of the
table. Over GF(5) it was stopped after 15 minutes and over GF(3) after 3 hours of processor
time, so those two rows are missing. A sample of the process over GF(5) has it in the
squarefree decomposition's GCD, inside an exact division, before any lifting or recombination.
It is the same with `exact_div` forced to the term-at-a-time division, so #2450's routing is
not the cause. Filed as #2501.

## 4. Not done

- **Lecerf's prime-field kernel.** Reopen the question with a shape that falls back.
- **Extension fields and hard cases over GF(2), GF(3) and GF(7)**: no shape here reaches them.
