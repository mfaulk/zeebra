# #2177 / #1941: new F4 rows inserted in column order, and the setup sort on a cached degree

**Verdict:** adopted: both options are on by default ([`2242-2244-default-flips.md`](2242-2244-default-flips.md), #2244). When written: both options ship opt-in, off at every preset, until M44's frozen baseline (#2145) and a pinned read. `F4Reduction::ordered_row_insert` (#2177) appends each new row to the monic basis from its entries, which are already descending, and builds the returned polynomials only for the elements a minimal basis keeps. On the AIR chain it takes extraction plus insert from 0.57 s to 0.03 s (chain 1) and from 2.50 s to 0.15 s (chain 2), under the one-third gate, and the call 1.23–1.34× faster. `F4Reduction::indexed_term_sort` (#1941) sorts the generators' terms on a degree summed once per term: setup 1.5× faster, the call 1.03–1.08×. Together: 1.44–1.47× on chain 1 and 1.32× on chain 2, at 1 and 8 workers. Bases are identical in every reply. On Katsura-11, planted MQ-16 and Cyclic-7 the stages the options touch fall too (extraction plus insert 5–20× faster), but at this load the call ratios (0.94–1.59) cannot confirm the 1.02× guard; that is left to the pinned adoption read.

**Status:** M44 package D, 2026-12-15. The bench host without a reservation, beside other sessions' builds at load average 17–150: **development figures**. Ratios are the result; seconds are context.

**Measured at:** Zeebra `f248a477` (`perf/2177-ordered-row-insert`), one `m34_matrix` binary for every arm (SHA-256 `1693312bc565600a…`), `--release --locked --features research-sigf4`, thin LTO, 16 codegen units, rustc 1.99.1. Threadripper PRO 5995WX, taskset to one CCD (§1).

**Records:** [`research/2177-ordered-row-insert/`](../../research/2177-ordered-row-insert/README.md).

**Issue:** #2177 and #1941, M44 package D (#2144), from #2148's ranking ([`2148-air-gap.md`](2148-air-gap.md) §4, rank 2).

## 1. Method

- **Arms**, one binary: `off` (today), `ordered` (`--ordered-row-insert`), `indexed` (`--indexed-term-sort`), `both`. Each change is read alone and combined, as the plan's §3 D asks.
- **Rows:** `poseidon2-air-chain-1@babybear` and `-2@babybear` (heights 1 and 2; 314 and 612 variables), `--engine adaptive`, route `Shipping(SparseCubic)`, from the kept records. Narrow controls over M31, `--engine f4`: Katsura-11, planted MQ-16 (`mq-dense-16-s16`) and Cyclic-7. Height 3 has no kept record and was not run.
- **Repetitions:** three per cell, unstaged (the call) and `--stages` (stage and remainder clocks), the four arms interleaved with the order rotated each repetition, at 1 and 8 workers. A ratio is the median of the per-repetition ratios to `off`, with their range.
- **Two reads.** Read A (CPUs 56–63) carries the AIR rows; its control rows were abandoned when another session's load landed on that CCD (Katsura-11's `off` swung 8.6–28.8 s). Read B (CPUs 8–15) repeats everything; the controls come from it. Its AIR rows agree with read A's in direction and are noisier (load 60–150), and are kept in the records.

## 2. The AIR chain

| Row | Workers | off (s) | ordered | indexed | both |
|---|--:|--:|--:|--:|--:|
| chain 1 | 1 | 2.03 | 1.34 (1.33–1.55) | 1.08 (1.04–1.25) | 1.47 (1.44–1.59) |
| chain 1 | 8 | 1.91 | 1.33 (1.29–1.37) | 1.03 (1.02–1.12) | 1.44 (1.38–1.48) |
| chain 2 | 1 | 10.12 | 1.23 (1.22–1.29) | 1.04 (1.02–1.05) | 1.32 (1.26–1.37) |
| chain 2 | 8 | 11.05 | 1.31 (1.11–1.42) | 1.08 (1.00–1.24) | 1.32 (1.12–1.34) |

Staged medians at one worker, seconds (read A; `summary-a.md` has 8 workers, which agree):

| Row | Arm | call | setup | extraction | update | pairs | symbolic | interreduction |
|---|---|--:|--:|--:|--:|--:|--:|--:|
| chain 1 | off | 2.018 | 0.355 | 0.256 | 0.315 | 0.531 | 0.220 | 0.141 |
| chain 1 | ordered | 1.499 | 0.358 | 0.026 | 0.001 | 0.530 | 0.216 | 0.008 |
| chain 1 | indexed | 1.859 | 0.226 | 0.238 | 0.316 | 0.530 | 0.218 | 0.138 |
| chain 1 | both | 1.371 | 0.228 | 0.026 | 0.001 | 0.529 | 0.217 | 0.008 |
| chain 2 | off | 10.840 | 1.548 | 1.168 | 1.335 | 4.125 | 1.116 | 0.646 |
| chain 2 | ordered | 9.021 | 1.524 | 0.142 | 0.007 | 4.327 | 1.122 | 0.045 |
| chain 2 | indexed | 10.131 | 1.015 | 1.113 | 1.319 | 4.146 | 1.098 | 0.626 |
| chain 2 | both | 7.887 | 1.020 | 0.146 | 0.006 | 3.961 | 1.089 | 0.044 |

- **#2177's gate is met.** Extraction plus insert falls from 0.571 s to 0.027 s on chain 1 (0.05×) and from 2.503 s to 0.149 s on chain 2 (0.06×), against "at most one third". The update stage is now a push and two index refreshes. What extraction keeps is copying each new row's entries into a term vector.
- **Interreduction falls as well, 0.14 → 0.008 s and 0.65 → 0.045 s.** The loop no longer holds a polynomial per element; after it, an element whose leading monomial another's divides is dropped on its leads alone, and only the survivors are built as polynomials (`minimal_materialized` in `f4/mod.rs`). Interreduction used to scale, scan and minimize all 1,412 and 2,822 hash-map polynomials; it now receives the minimal basis. That pass runs outside the named stages and is inside the call ratio.
- **#1941's setup sort:** setup falls 0.355 → 0.226 s and 1.55 → 1.02 s (1.57× and 1.52×). Setup also normalizes the generators and seeds the first pairs, so the sort itself falls further than that; #1941's own gate ("the sort clocks at most one third") needs the sort clocked alone, which these stage clocks do not do (§4).
- **The two combine.** They act on different stages, and `both` is within the spread of `ordered`'s and `indexed`'s savings added.
- **Workers change nothing** in the shares, as #2148 found: neither change touches a stage with a team.
- Against #2148's bounds (≤ 1.63× and ≤ 1.35× for rank 2): `both` reaches 1.47× and 1.32×. The difference on chain 1 is the setup sort not removed outright, and the new rows' term copies.

## 3. Narrow controls

Read B, CPUs 8–15, load average 60–150. The call ratios:

| Row | Workers | off (s) | ordered | indexed | both |
|---|--:|--:|--:|--:|--:|
| Katsura-11 | 1 | 12.50 | 1.08 (1.05–1.10) | 1.10 (1.08–1.11) | 0.94 (0.82–1.11) |
| Katsura-11 | 8 | 2.23 | 1.01 (1.00–1.36) | 1.04 (0.96–1.10) | 1.04 (0.98–1.12) |
| planted MQ-16 | 1 | 50.88 | 1.12 (0.83–1.45) | 1.59 (1.13–1.75) | 1.37 (1.27–1.42) |
| planted MQ-16 | 8 | 5.15 | 0.95 (0.95–1.13) | 0.94 (0.90–1.02) | 1.00 (0.98–1.06) |
| Cyclic-7 | 1 | 0.293 | 1.10 (1.08–1.10) | 1.01 (0.99–1.02) | 1.06 (1.05–1.08) |
| Cyclic-7 | 8 | 0.180 | 1.25 (0.99–1.46) | 1.04 (1.00–1.24) | 1.16 (1.08–1.30) |

- **The call ratios do not resolve 1.02×.** Katsura-11 at one worker took 8.6 s in read A before the load arrived and 10–13 s here, and planted MQ-16 swung 39–57 s between arms that do the same work on its stages. The ratios run from 0.94 to 1.59 in both directions, which is the load, not the arms.
- **The stage clocks, which time only what the options touch, do resolve.** Extraction plus update, `off` → `ordered`, one worker: Katsura-11 0.104 → 0.010 s, planted MQ-16 0.091 → 0.017 s, Cyclic-7 0.020 → 0.001 s; the same at 8 workers. Every other named stage is within its spread, except Katsura-11's interreduction, which reads 0.12–0.13 s off and 0.14 s on at both worker counts (+0.015 to +0.025 s, against 0.09 s saved). Setup on these rows is under 1 ms, so `indexed` has nothing to act on there.
- Bases agree in every reply: Katsura-11 `c6d8e866…`, planted MQ-16 `55fc88bd…`, Cyclic-7 `b20be811…`.

## 4. Limits, and what is left of #1941

- Development figures on a shared host; the controls in particular cannot resolve #2177's 1.02× guard at this load. The pinned guard belongs to the adoption read after #2145.
- #1941 is delivered for the setup sort only. The interreduction scans it also named are removed here by the minimal pass rather than by a keyed scan. Not done: the crossover read across widths (the indexed sort runs at every width under a graded order and the controls show no loss within noise), and a clock on the sort alone.
- Heights 1 and 2 only, and 32 workers not read.
- Follow-up: the crossover, the sort clocked alone (0.40× and 0.35× against the one-third gate) and a width gate at four variables are in [`1941-indexed-term-sort.md`](1941-indexed-term-sort.md).
