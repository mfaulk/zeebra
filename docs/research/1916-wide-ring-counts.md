# What conventional F4 still reads at full width on the AIR chain (#1916)

**Verdict:** reference: the counts change the issue's build order. On the Poseidon2 AIR chain the reducer search and the pair update already work on supports (the mask decides 99.1 to 99.2% of scan steps and a failed test writes nothing), so its first two steps need no build; what is left is 3.0 to 24.1 million passes over full-width monomials a call, 99.33 to 99.85% of whose exponents are zero, a third to two thirds of them in the quadratic lead scan before interreduction. The builds follow that ranking.
**Measured at:** `f501910995fb922bb0520bb19912bb1d3c2ba37a` (tag `measured/1916-wide-ring-counts`); `--release` builds of `wide_ring_counts` from a `git archive` of the commit, with `research-wide-ring` for the counts and without it for the clocks, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, empty target directories.
**Machine and mode:** the bench host (Threadripper PRO 5995WX), 2026-12-26. The counts are of the algorithm and do not depend on the machine. The stage clocks in §4 are **development figures** from a loaded host (load average 53), CPUs 8–15, and are given as shares only.
**Records:** [`research/1916-wide-ring/`](../../research/1916-wide-ring/README.md).
**Issues:** #1916 (M46 package W, `docs/MILESTONE-WORKING-CORES.md` §3). Earlier steps on the same row: #1937 (support mask), #1939 (sparse leads), #2177 (ordered rows), #2262 (support-keyed setup sort).

## 1. What was counted

The route is the one the panel measures: conventional F4 under `GradedEngine::Adaptive` at 8
workers, BabyBear, grevlex, on the chain at heights 1 to 4 (314, 612, 910 and 1,208 variables).
A `Monomial<N>` is `N` 32-bit exponents, so one monomial is 1.3 to 4.8 KB.

The `research-wide-ring` feature (`src/grobner/wide_census.rs`) tallies, at each place the engine
reads, copies, compares or hashes a whole monomial, the monomials passed, their exponent slots
and how many slots were nonzero. Where a stage already works on supports it counts the support
entries read instead. The driver is `examples/wide_ring_counts.rs`. Every run returned the same
basis fingerprint per height with the feature on and off.

## 2. The stages the issue named

| | Height 1 | Height 2 | Height 3 | Height 4 |
|---|---:|---:|---:|---:|
| Divisor queries | 23,594 | 48,412 | 73,230 | 98,048 |
| Scan steps | 17,148,562 | 72,345,703 | 165,589,244 | 296,879,065 |
| Decided by the support mask | 99.11% | 99.19% | 99.20% | 99.20% |
| Exact tests | 153,017 | 585,932 | 1,321,435 | 2,361,146 |
| Support entries an exact test reads | 3.61 | 3.58 | 3.57 | 3.57 |
| Pair updates | 1,412 | 2,822 | 4,232 | 5,642 |
| Lcms formed on supports | 996,166 | 3,980,431 | 8,952,796 | 15,913,261 |
| Support entries read for them | 3,177,572 | 12,793,235 | 28,846,958 | 51,338,741 |
| Pending pairs criterion B visits | 3,935,566 | 16,295,789 | 37,568,062 | 67,752,385 |
| Pairs stored at full width | 9,230 | 18,786 | 28,342 | 37,898 |
| Setup sort, key comparisons | 1,502,791 | 3,011,438 | 4,500,563 | 6,020,918 |
| Column sort, full-width monomials read | 562,374 | 1,195,358 | 1,799,558 | 2,467,534 |

- **Reducer search.** It touches no zero exponent. The mask rejects all but 0.8 to 0.9% of scan
  steps from two words, and an exact test walks the divisor's support, 3.6 entries. A failed test
  writes nothing: the quotient is formed after a divisor is found. The issue's steps (a) and (b)
  are what #1937 and the sparse closure already deliver on this route.
- **Pair update.** The lcms and the criteria read supports. The full-width work left is the
  stored pair, three monomials each (`PairStored` below), and one conversion per lead. What grows
  is the scan of the pending heap for criterion B: 2,787 to 12,008 entries an update, each a
  struct of three full-width monomials of which the scan reads a few words.
- **Sorts.** The setup sort compares support keys, after one full-width pass to build them and
  one to write the sorted terms. The column sort in matrix construction still compares at full
  width.

## 3. Every full-width pass

Each cell is monomials passed; the last rows give the totals. All sites are 99.2 to 99.9% zero.

| Site | What it does | Height 1 | Height 2 | Height 3 | Height 4 |
|---|---|---:|---:|---:|---:|
| `SetupLead` | finds each generator's lead | 130,243 | 260,455 | 390,667 | 520,879 |
| `SetupClone` | copies each generator made monic | 130,243 | 260,455 | 390,667 | 520,879 |
| `SetupSortKey` | builds the sort keys | 130,243 | 260,455 | 390,667 | 520,879 |
| `SetupWrite` | writes the sorted terms | 130,243 | 260,455 | 390,667 | 520,879 |
| `IndexGenerators` | builds the generators' sparse rows | 130,243 | 260,455 | 390,667 | 520,879 |
| `ExtractionWrite` | writes each new row's terms | 186,033 | 383,327 | 580,621 | 777,915 |
| `IndexRows` | builds each new row's sparse row | 186,033 | 383,327 | 580,621 | 777,915 |
| `MaterializeTerms` | hashes each element into a polynomial | 186,033 | 383,327 | 580,621 | 777,915 |
| `MaterializeDivides` | lead against lead before interreduction | 998,278 | 3,972,064 | 8,916,186 | 15,830,884 |
| `ConstructionCompare` | the column sort | 562,374 | 1,195,358 | 1,799,558 | 2,467,534 |
| `ConstructionCopy` | copies the columns to sort them | 63,615 | 129,677 | 195,739 | 261,801 |
| `CoveredProbe` | hashes a column to find its pivot | 62,459 | 126,176 | 189,895 | 253,613 |
| `PairStored` | a stored pair's lcm and multipliers | 27,690 | 56,358 | 85,026 | 113,694 |
| `SymbolicColumns` | the closure's columns, made full width | 24,630 | 50,500 | 76,370 | 102,240 |
| `SymbolicReducers` | reducer multipliers and their leads | 22,314 | 44,602 | 66,890 | 89,178 |
| `SymbolicSeed` | the batch's seeds | 6,942 | 13,972 | 21,002 | 28,032 |
| `IndexLeads` | a lead's support, once | 1,412 | 2,822 | 4,232 | 5,642 |
| **Monomials** | | 2,979,028 | 8,043,785 | 15,050,096 | 24,090,758 |
| **Exponent slots** | | 935.4 M | 4,922.8 M | 13,695.6 M | 29,101.6 M |
| **Bytes** | | 3.48 GiB | 18.34 GiB | 51.02 GiB | 108.41 GiB |
| **Zero** | | 99.334% | 99.685% | 99.799% | 99.854% |

`CoveredProbe` differed by one at height 2 between two runs at 8 workers; every other count
repeated.

The support work of §2 is 4.4 million entries at height 1 against these 935 million slots, so
the stages the issue set out to make sparse are 0.5% of what the call reads.

Share of the exponent slots by group:

| Group | Height 1 | Height 2 | Height 3 | Height 4 |
|---|---:|---:|---:|---:|
| Lead scan before interreduction | 33.5% | 49.4% | 59.2% | 65.7% |
| Setup, five passes over the input | 21.9% | 16.2% | 13.0% | 10.8% |
| Column sort | 18.9% | 14.9% | 12.0% | 10.2% |
| New rows, three passes | 18.7% | 14.3% | 11.6% | 9.7% |
| Everything else | 7.0% | 5.3% | 4.2% | 3.6% |

The lead scan is quadratic in the basis (1,412 to 5,642 leads) where the rest is linear in the
terms, which is why its share grows with the height. It also builds a polynomial for every
element and then drops those whose lead is divided, so `MaterializeTerms` counts elements that
are thrown away.

## 4. Where the call's time is

Shares of the call from the stage clocks, the median of three runs at heights 1 and 2 and one
run at heights 3 and 4. Development figures: the host was loaded, and they rank the stages
without publishing a wall.

| Stage | Height 1 | Height 2 | Height 3 | Height 4 |
|---|---:|---:|---:|---:|
| Setup (the sort within it) | 30.5% (11.7%) | 30.1% (10.1%) | 27.3% (8.7%) | 29.4% (9.8%) |
| Unattributed, which holds the materialization | 20.8% | 23.7% | 35.6% | 28.5% |
| Pair update | 12.7% | 13.5% | 10.0% | 12.9% |
| Extraction | 8.4% | 8.2% | 7.4% | 8.6% |
| Basis update | 7.1% | 6.4% | 5.0% | 4.8% |
| Symbolic preprocessing | 6.4% | 4.9% | 3.6% | 3.7% |
| Matrix construction | 5.4% | 5.3% | 4.2% | 4.9% |
| Elimination | 2.1% | 1.6% | 1.1% | 1.1% |
| Selection, criteria, interreduction | 2.5% | 2.8% | 3.0% | 3.0% |
| Outside F4 (dispatch) | 4.0% | 3.5% | 2.9% | 3.1% |

Elimination, the field arithmetic, is 1 to 2% of the call. The rest moves monomials.

## 5. The build order the counts give

1. **Materialization.** Decide the kept leads from degree and support before any full-width
   test, and build a polynomial only for a kept element, from terms known to be distinct.
2. **Column sort.** Sort the columns on support keys, as the setup sort does.
3. **Setup.** Five passes over the input where one read and one write would do; the monic copy
   is made and then normalized again.
4. **New rows.** A row is written at full width, read back to index it and hashed to
   materialize it; the row's columns already have sparse keys.
5. **Pair update.** The heap scan for criterion B, which probes a hashed set before it tests the
   degree.

A reducer-scan prefilter and a write-free divisibility test are not on the list: on this route
they are in the tree. Whether the narrow path wants the same is a separate question the counts
here do not answer, since a narrow ring has no zero exponents to skip.

## 6. Reproducing

```bash
cargo build --release --example wide_ring_counts --features research-wide-ring
target/release/examples/wide_ring_counts <dir with poseidon2_chain.json> 1 --workers 8
```

The feature, the module, its hooks and the example are a research instrument owned by #1916 and
leave with it; this note's commit is the place to read them afterwards.
