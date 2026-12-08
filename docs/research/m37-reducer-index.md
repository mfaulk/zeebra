# The reducer search's lead index (#1434)

**Verdict:** adopted. The lead index for reducer search is on by default.

**Status:** M37 package C. **Adopted**, on by default. Switched inside one binary on the bench
host, Noon-9 runs in 0.875× the time at 2⁶⁴ − 59 and 0.903× at 2³¹ − 1 (1.14× and 1.11× faster),
Noon-10 in 0.78×, and no other row's median is above 1.017. Digests and counts are unchanged. The
read is development mode; the pinned publication read is still to do. A two-commit A/B does not
pass the 1.02 bound, for a reason that is not the index (§5, #1488).
**Measured at:** laptop stage (§3): Zeebra `0a2336e7` against `0084228d`, `sig_f4_study` built
`--release` with thin LTO and 16 codegen units; Apple M4 Pro, one worker, unpinned, 2026-12-01.
Bench-host stage (§2, §4, §5): Zeebra `cf893e9f` (before the index), `eeb26560` (the index as
merged), `c7bb6d43` and `4af48b1e` (this note's two changes, tags `measured/1434-bench-switch` and
`measured/1434-bench-leaves`), `m34_matrix` and `sig_f4_study` built
`--release` (thin LTO, 16 codegen units); Threadripper PRO 5995WX, **development mode**: one
worker, `taskset` to one CPU, no reservation, other sessions building (1-minute load 0.4 to 79),
2026-12-02. The ratios are paired and hold under that load. The seconds are not publication
figures.
**Data:** [`research/1434-reducer-index/`](../../research/1434-reducer-index/README.md) (laptop),
[`research/1434-reducer-index/bench-host/`](../../research/1434-reducer-index/bench-host/README.md).

## 1. What changed

The signature engine finds a column's reducer, the least-ratio element whose lead divides the
column's monomial, by scanning the lead masks of every element added since the column's cached
search (`engine::least_ratio`). On Noon that scan is 38–47% of the symbolic stage
([`m37-noon-9-attribution.md`](m37-noon-9-attribution.md) §4).

`sigf4::engine::lead_index` is a trie on the lead exponents, one level per variable. Each distinct
lead keeps one element, the least ratio among the elements with that lead and the newest on a tie.
Each child carries the `and` of `mask(lead)` over the leads below it. A query enters a child only
when its exponent is at most the query's at that level and that `and` fits inside the query's
mask, so a prefix is dropped as soon as any later variable rules out every lead under it. A prefix
that only one lead has ends in a leaf holding that lead, whose remaining exponents are compared
directly (`4af48b1e`).

The answer is the element the whole-basis scan returns. Keeping one element per lead loses
nothing, because an element beaten inside its lead is beaten by the same rule in any scan.
Insertion never reorders the kept elements, since re-ranking moves every existing rank together.
By Lemma 1 of [`m32-parallel-symbolic.md`](m32-parallel-symbolic.md) §3, the choice is a function
of the monomial and the basis alone. So the cache and the index can both answer the same lookup.
`check_signatures` asserts that they agree on every lookup.

**When the index is asked.** The search still scans when 32 or fewer elements were added since
the cached search (`SCAN_AT_MOST`), or when the elements to scan are fewer than `VISIT_COST` = 8
times the index's running mean entries per query. The rule reads counts only, so a run is
deterministic. Without it the index cost dense MQ time: MQ-11 has a basis of 1,064 elements and
2.7 M lookups, and its scans are short.

**The switch.** `SigF4Options::lead_index` (on by default) turns the index off, and `m34_matrix
--no-lead-index` passes it on the `sig` arm. `test_lead_index_keeps_the_batches_and_basis` holds
the queued pairs, every batch's rows, the counters and the basis equal with it on and off, on
Noon-7 and Katsura-8, at a 64-bit and a 31-bit prime, on one worker and four.

## 2. Counts

The basis digest and every non-clock `SigF4Statistics` count are identical on all six rows, and
the bench-host build's equal the laptop's (`bench-host/counts.py` asserts it). "Examined" is lead
masks for a scan, or trie entries for an index query. Rows are at 2⁶⁴ − 353, Chandrasekhar-H 12 at
2⁶⁴ − 59.

| Row | Lookups | Examined per lookup, scan | Index, laptop `0084228d` | Index, `4af48b1e` | Fewer |
|---|---:|---:|---:|---:|---:|
| Noon-9 | 533,195 | 1,077.5 | 81.0 | 98.4 | 10.9× |
| Noon-10 | 2,237,515 | 3,117.8 | 139.0 | 154.2 | 20.2× |
| Katsura-12 | 54,016 | 225.4 | 46.2 | 56.8 | 4.0× |
| Eco-12 | 93,232 | 215.2 | 32.0 | 37.9 | 5.7× |
| MQ-11 | 2,665,007 | 255.8 | 65.8 | 58.0 | 4.4× |
| Chandrasekhar-H 12 | 115,042 | 667.9 | 45.9 | 61.7 | 10.8× |

The issue's count accept, at least 10× fewer on Noon-9 and Noon-10, holds. `4af48b1e` examines more
than the laptop commit on five rows because `VISIT_COST` = 8 asks the index less often, which is
the faster choice on x86-64 (§4).

## 3. Laptop clocks

These are paired ratios at `0084228d`, index ÷ base, with medians, interleaved and unpinned. Noon-9
had 5 rounds and the other rows 3.

| Row | Base call | Call ratio [range] | Symbolic stage ratio |
|---|---:|---:|---:|
| Noon-9 | 0.703 s | 0.899 [0.893, 0.912] | 0.786 |
| Noon-10 | 6.866 s | 0.775 [0.644, 0.800] | 0.575 |
| Katsura-12 | 1.706 s | 0.986 [0.979, 0.992] | 1.013 |
| Eco-12 | 0.957 s | 1.002 [0.989, 1.008] | 1.020 |
| MQ-11 | 14.702 s | 1.002 [1.001, 1.006] | 1.024 |
| Chandrasekhar-H 12 | 2.873 s | 0.992 [0.990, 0.993] | 0.977 |

## 4. Bench-host read

**Method.** One binary at `4af48b1e` (`--features research-sigf4`, `--engine sig`, which is the
route Adaptive takes on all ten rows), run with `--no-lead-index` and without it. Five rounds, the
two arms adjacent and their order alternating, one worker pinned to CPU 40. Ratios are per round;
the table gives medians.

| Row | Scan s | Index s | Index ÷ scan [range] | Symbolic stage s |
|---|---:|---:|---:|---:|
| `noon-9@w59` | 1.229 | 1.072 | 0.875 [0.862, 0.923] | 0.531 → 0.398 |
| `noon-9@m31` | 1.188 | 1.066 | 0.903 [0.894, 0.926] | 0.525 → 0.400 |
| `noon-10@w59` | 10.580 | 8.247 | 0.780 [0.766, 0.785] | 5.110 → 2.794 |
| `noon-10@m31` | 10.433 | 8.127 | 0.778 [0.777, 0.781] | 5.076 → 2.780 |
| `katsura-12@w59` | 2.589 | 2.620 | 1.017 [0.997, 1.068] | 0.222 → 0.242 |
| `katsura-12@m31` | 1.578 | 1.579 | 1.006 [0.997, 1.011] | 0.232 → 0.232 |
| `eco-13@w59` | 9.390 | 9.344 | 0.996 [0.991, 0.998] | 0.824 → 0.820 |
| `eco-13@m31` | 6.583 | 6.500 | 0.987 [0.951, 1.013] | 0.883 → 0.815 |
| `mq-full-12-s0@w59` | 19.682 | 19.654 | 0.999 [0.997, 1.001] | 0.615 → 0.616 |
| `mq-full-12-s0@m31` | 6.678 | 6.692 | 1.005 [0.994, 1.054] | 0.612 → 0.618 |

Every row has one basis digest and one set of non-clock counters across its ten runs.

**Against the gate** (Noon-9 at least 1.10× faster at one worker, no row above 1.02, digests
unchanged): Noon-9 is 1.14× faster at 2⁶⁴ − 59 and 1.11× at 2³¹ − 1, and the largest median
elsewhere is Katsura-12's 1.017. Katsura-12 is the row to watch in the pinned read: its range
reaches 1.068, and its symbolic stage moved by −0.01 s with the index at `c7bb6d43` and by
+0.02 s at `4af48b1e`.

**Against Z0.** Noon-9 at 2⁶⁴ − 59 was 1.186 s against `grobx-gated`'s 0.637 s, 1.862
([`m37-z0-scores.md`](m37-z0-scores.md)). At 0.875–0.879 of that it would be about 1.04 s and
1.63. That is a projection from a development-mode ratio, not a read. #1416 predicted about 1.58
as an upper bound. The row stays above 1.00: the index removes 0.13 s of the 0.53 s symbolic stage
and none of the rest.

### The two changes made on this host

The merged index (`eeb26560`) was set up on arm64. Two changes followed here, each read on Noon-9
at 2⁶⁴ − 59 with `SCAN_AT_MOST` and `VISIT_COST` taken from the environment
(`bench-host/knobs.py`, a scratch patch), three runs each, median symbolic stage in seconds:

| `VISIT_COST` | Never asked | 2 | 4 | 8 | 16 | 32 | Always asked |
|---|---:|---:|---:|---:|---:|---:|---:|
| Trie as merged | 0.559 | 0.434 | 0.429 | 0.417 | 0.417 | 0.527 | 0.516 |
| With leaves (`4af48b1e`) | 0.530 | 0.426 | 0.408 | 0.401 | 0.403 | 0.479 | 0.480 |

1. **`VISIT_COST` 4 → 8** (`c7bb6d43`). A scanned mask is cheaper against a trie entry on x86-64
   than on the laptop. The stage is flat from 8 to 16 and loses most of the gain at 32, where the
   index is asked on 63 thousand of 533 thousand lookups (with leaves; 292 thousand at 8).
   Switched in one binary at `c7bb6d43`,
   Noon-9 read 0.906 and 0.901, Noon-10 0.824 and 0.818, and no other row above 1.008.
2. **Lone prefixes end in a leaf** (`4af48b1e`). A prefix only one lead has was a chain of
   single-child nodes. As a leaf, the index visits 8% fewer entries on Noon-9 (27.7 M to 25.4 M) and
   7% fewer on Noon-10 (215.8 M to 201.1 M). The earlier count of each pair was read once from a
   scratch print and is not archived. Most visits are children a mask rejects at the upper levels,
   which a leaf does not remove.

The two rows of the table are different builds, and their "never asked" columns differ by 5% on
identical scan code. Read each row against its own first column.

## 5. Two commits are not a control for this change

The issue asked for a paired A/B of two commits. That read, default features and `--engine
adaptive`, new ÷ `cf893e9f`, five rounds each:

| Row | `eeb26560` | `c7bb6d43` | `4af48b1e` | `cf893e9f` s | `4af48b1e` s |
|---|---:|---:|---:|---:|---:|
| `noon-9@w59` | 0.927 | 0.928 | 0.879 | 1.236 | 1.082 |
| `noon-9@m31` | 0.924 | 0.905 | 0.896 | 1.188 | 1.067 |
| `noon-10@w59` | 0.885 | 0.827 | 0.806 | 9.812 | 7.908 |
| `noon-10@m31` | 0.844 | 0.816 | 0.808 | 9.753 | 7.889 |
| `katsura-12@w59` | 1.047 | 1.050 | 1.041 | 2.602 | 2.707 |
| `katsura-12@m31` | 0.962 | 0.994 | 1.001 | 1.576 | 1.579 |
| `eco-13@w59` | 0.995 | 0.963 | 0.961 | 9.753 | 9.377 |
| `eco-13@m31` | 1.011 | 0.993 | 0.999 | 6.548 | 6.506 |
| `mq-full-12-s0@w59` | 1.047 | 1.049 | 1.041 | 19.687 | 20.507 |
| `mq-full-12-s0@m31` | 1.002 | 1.013 | 1.008 | 6.596 | 6.653 |

Noon agrees with §4. Katsura-12 and dense MQ at 2⁶⁴ − 59 are 4–5% slower in every new build, and
Eco-13 4% faster in two of them. None of that is the index:

- With the index switched off in the same binary those rows are 0.996–1.017 (§4).
- The excess is in elimination, which the index does not enter. Dense MQ's symbolic stage is 0.6 s
  of 20 s, and its call moves by 0.8 s.
- `perf stat` on Katsura-12 at 2⁶⁴ − 59: the three new builds execute 55.14–55.17 G instructions
  against `cf893e9f`'s 55.19 G, and take 15.17–15.26 G cycles against 14.75–14.78 G. The work is
  the same and the clock is 3% longer. 63–64% of the samples are in `Engine::eliminate` in both.
- The same rows at 2³¹ − 1, which reduce in the lane, are 0.96–1.01.

So where the 64-bit `eliminate` loop lands in a build moves these rows by more than the 1.02 bound
this issue set, and a change elsewhere in the crate is enough to move it. #1488 tracks that. For
this change the control is the switch.

## 6. What is left

- The pinned publication read, by the switch: `m34_matrix --engine sig` with and without
  `--no-lead-index` on a `research-sigf4` build, Noon-9 and Katsura-12 first.
- arm64 was not re-read after `VISIT_COST` went to 8. The laptop rule was set to protect MQ-11, and
  8 asks the index less often than 4, so MQ is not at risk; Noon may give back a little there.
- The index still visits 87 entries per query on Noon-9. An index whose upper levels reject by mask
  without visiting each child is the remaining idea; it is bounded by the 0.09 s the search still
  costs on Noon-9 (#1416's 0.22 s less the 0.13 s removed), 8% of the call.
- #1488: the build-to-build movement of the 64-bit elimination loop.
