# #1937: a support mask for the reducer search above 32 variables: 2.8× and 7.0× on symbolic preprocessing on the AIR chain

**Verdict:** adopted. On both AIR chain rows a 128-bit folded support mask decides 99.2% of the reducer search's failed divisibility tests, where the 32-bit calibrated mask has no bits and decides none. Tested before the exponents, it makes symbolic preprocessing 2.75× faster on chain 1 and 6.95× on chain 2, and the call 1.19× and 1.52× faster, with identical bases. The adoption rule asks for the reducer search to at least halve on both chain rows, and it does. The mask is installed only above 32 variables, so Katsura-11 and planted MQ-16 are unchanged at 1.000× and 0.998×. `F4Reduction::reducer_support_mask` is on at `recommended`. The pinned guards on the bench host remain. Development figures.

**Measured at:** Zeebra `d5caba81`, one `m34_matrix` binary with the mask on and off (`--no-reducer-support-mask`), built `--release --features research-sigf4` with thin LTO and 16 codegen units, rustc 1.95.0. Apple M4 Pro, macOS 15.7.3, unpinned, one worker: **development figures**.

**Records:** [`research/1937-reducer-support-mask/`](../../research/1937-reducer-support-mask/README.md).

**Issue:** #1937, part of #1925, after #1909's attribution ([`1909-air-chain-attribution.md`](1909-air-chain-attribution.md) §4) and #1935's split ([`1935-f4-remainder-clocks.md`](1935-f4-remainder-clocks.md)). It answers #1916's first step.

## 1. The count (step 1)

The divmask probe (`F4Diagnostics::measure_divmask`) replays every divisibility test of the first-applicable scan after the real answer. It now also counts the failed tests two support masks would decide: an exact one, with one bit per variable in `ceil(N / 64)` words, and one folded onto 128 bits by variable index modulo 128. A support that is not a subset proves non-divisibility, in either form.

| Row | Divisor queries | Scan steps | Steps per query | Failed tests | Calibrated 32-bit | Exact support | Folded 128-bit |
|---|--:|--:|--:|--:|--:|--:|--:|
| AIR chain 1 (314 vars) | 23,594 | 17,148,562 | 727 | 17,137,405 | 0.0% | 99.73% | **99.17%** |
| AIR chain 2 (612 vars) | 48,412 | 72,345,703 | 1,494 | 72,323,402 | 0.0% | 99.87% | **99.22%** |
| Katsura-11 (11 vars) | 76,946 | 5,647,144 | 73 | 5,578,896 | 99.44% | 95.50% | 95.50% |
| planted MQ-16 (16 vars) | 7,576 | 1,997,324 | 264 | 1,992,014 | 99.96% | 97.55% | 97.55% |

The issue entered step 2 at 90% or more. The folded mask is within 0.7 points of the exact one on the chain, in one word instead of five or ten, so step 2 uses the folded mask.

## 2. The mask (step 2)

`MonicBasis::index_supports` keeps each leading monomial's folded support beside it, above 32 variables only. With that index in place, the first-applicable scan skips an element whose mask is not inside the query's before reading its exponents, and runs `checked_div` on the rest. The scan order is unchanged, so the first divisor and its quotient are the ones the plain scan returns. Tests check the indexed scan against the reference scan over colliding queries at 130 variables, and F4's basis with the mask on and off at 40 variables. The switch is `F4Reduction::reducer_support_mask`, on at `recommended` and off at `baseline`.

## 3. Time

Medians of three interleaved runs. Symbolic preprocessing's time comes from the staged runs, and the call's from the unstaged ones.

| Row | Symbolic off → on (s) | Ratio | Share of call | Call off → on (s) | Ratio |
|---|---|--:|---|---|--:|
| AIR chain 1 | 0.489 → 0.178 | **2.75×** | 23.6% → 10.2% | 2.071 → 1.746 | **1.186×** |
| AIR chain 2 | 5.785 → 0.832 | **6.95×** | 39.6% → 8.6% | 14.688 → 9.667 | **1.519×** |
| Katsura-11 | 0.109 → 0.108 | 1.01× | 2.7% → 2.6% | 4.123 → 4.124 | 1.000× |
| planted MQ-16 | 0.086 → 0.086 | 0.99× | 0.6% → 0.6% | 13.291 → 13.322 | 0.998× |

Every basis hash is identical between the arms. The gain grows with the width, because a failed `checked_div` writes all N quotient exponents before it decides: 314 exponents per failed test on chain 1, 612 on chain 2. These reads are against a parent without #1936's pair update. The two changes act on different stages, so their gains should compound. The merged result is for the bench host.

## 4. What is left

- **The pinned guards** on the bench host: Katsura-7, Cyclic-5, planted MQ-20 and M40's guard rows. They are at or below 32 variables, where nothing is installed, so they test only that the option is free there.
- **Parallel symbolic preprocessing** (`ParallelSymbolic::Auto`) calls the same `find_divisor_with` (`symbolic_intern.rs`), so it takes the mask too. These reads are at one worker. A read at 8 and 32 workers is for the bench host.
- **The other reducer selections** scan the whole basis and do not use the index.
- **#1916** asked for this count first. Its second step, a non-materialising divisibility test, matters less now, because the mask leaves under 1% of failed tests to `checked_div`.
