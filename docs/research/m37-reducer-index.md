# The reducer search's lead index (#1434)

**Status:** M37 package C. Laptop stage: the index, bit-identical counts and a laptop A/B. The
issue's timed accept, a paired A/B at a 64-bit prime on the bench host, remains.
**Measured at:** Zeebra `0a2336e7` (base) against `0084228d` (the index), `sig_f4_study` built
`--release` with thin LTO and 16 codegen units; Apple M4 Pro laptop, one worker, unpinned,
2026-12-01. Counts are from a second build of each commit with `research-sigf4-usage`.
**Data:** [`research/1434-reducer-index/`](../../research/1434-reducer-index/README.md).

## 1. What changed

The signature engine finds a column's reducer, the least-ratio element whose lead divides the
column's monomial, by scanning the lead masks of every element added since the column's cached
search (`engine::least_ratio`). On Noon that scan is 38–47% of the symbolic stage
([`m37-noon-9-attribution.md`](m37-noon-9-attribution.md) §4).

`sigf4::engine::lead_index` is a trie on the lead exponents, one level per variable. Each distinct
lead keeps one element, the least ratio among the elements with that lead and the newest on a tie.
Each child carries the `and` of `mask(lead)` over the leads below it. A query enters a child only
when its exponent is at most the query's at that level and that `and` fits inside the query's
mask, so a prefix is dropped as soon as any later variable rules out every lead under it.

The answer is the element the whole-basis scan returns. Keeping one element per lead loses
nothing, because an element beaten inside its lead is beaten by the same rule in any scan.
Insertion never reorders the kept elements, since re-ranking moves every existing rank together.
By Lemma 1 of [`m32-parallel-symbolic.md`](m32-parallel-symbolic.md) §3, the choice is a function
of the monomial and the basis alone. So the cache and the index can both answer the same lookup.
`check_signatures` asserts that they agree on every lookup.

**When the index is asked.** The search still scans when 32 or fewer elements were added since
the cached search, or when the elements to scan are fewer than four times the index's running mean
entries per query. The rule reads counts only, so a run is deterministic. Without it the index cost
dense MQ time: MQ-11 has a basis of 1,064 elements and 2.7 M lookups. Its scans are short, and a
trie entry costs several contiguous mask tests (first laptop probe, MQ-11 at 1.27× before the
mask floors and 1.04× after them, before the rule).

## 2. Counts

The basis digest and every non-clock `SigF4Statistics` count are identical on all six rows.
"Examined" is lead masks for a scan, or trie entries for an index query.

| Row | Lookups | Examined per lookup, base | With the index | Fewer |
|---|---:|---:|---:|---:|
| Noon-9 | 533,195 | 1,077.5 | 81.0 | 13.3× |
| Noon-10 | 2,237,515 | 3,117.8 | 139.0 | 22.4× |
| Katsura-12 | 54,016 | 225.4 | 46.2 | 4.9× |
| Eco-12 | 93,232 | 215.2 | 32.0 | 6.7× |
| MQ-11 | 2,665,007 | 255.8 | 65.8 | 3.9× |
| Chandrasekhar-H 12 | 115,042 | 667.9 | 45.9 | 14.5× |

The issue's count accept, at least 10× fewer on Noon-9 and Noon-10, holds. The base counts on
Noon-9 and Noon-10 match #1416's exactly.

## 3. Laptop clocks

These are paired ratios, index ÷ base, with medians, interleaved and unpinned. Noon-9 had 5 rounds
and the other rows 3.

| Row | Base call | Call ratio [range] | Symbolic stage ratio |
|---|---:|---:|---:|
| Noon-9 | 0.703 s | 0.899 [0.893, 0.912] | 0.786 |
| Noon-10 | 6.866 s | 0.775 [0.644, 0.800] | 0.575 |
| Katsura-12 | 1.706 s | 0.986 [0.979, 0.992] | 1.013 |
| Eco-12 | 0.957 s | 1.002 [0.989, 1.008] | 1.020 |
| MQ-11 | 14.702 s | 1.002 [1.001, 1.006] | 1.024 |
| Chandrasekhar-H 12 | 2.873 s | 0.992 [0.990, 0.993] | 0.977 |

On the laptop, Noon-9 is 10% faster and Noon-10 22% faster, and no row is above 1.006×. That is
the shape of the issue's timed accept, which asks for at least 10% at one worker and no panel row
above 1.02×. It is not the accept itself: that is a pinned paired A/B on the bench host. #1416
predicted at most 0.22 s of Noon-9's 1.34 s there.

## 4. What is left

- The bench-host paired A/B on Noon-9 and Noon-10 at 2⁶⁴ − 353, with the panel rows for the 1.02×
  bound.
- `VISIT_COST = 4` and `SCAN_AT_MOST = 32` were set on the laptop. Neither changes a result. On
  x86-64 the scan's cost per mask differs, so the bench-host run should check MQ-11 and Katsura-12
  for a regression before reading the rule as settled.
