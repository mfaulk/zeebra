# #1941: the indexed term sort, its crossover across widths and its one-third gate

**Verdict:** rejected at the issue's bar, kept opt-in. Clocked alone, the indexed setup sort takes 0.40× (chain 1) and 0.35× (chain 2) of the comparator sort's time on the AIR chain, against the gate of at most one third: it removes 60% and 65% of the sort, not two thirds. The call is 1.05× faster on both rows. The crossover read finds the keyed sort ahead at every width from 4 to 612 variables (1.03–3.9×), and only level at 3 (grevlex 1.11×, grlex 1.00–1.03×), so `F4Reduction::indexed_term_sort` now takes its keyed forms at four or more variables. The keyed leading-monomial scan from the WIP is 1.4–4.7× faster at every width; it now finds the generators' leading coefficients under the same option. Katsura-11, planted MQ-16 and Eco-12 show no loss: calls 1.00× (1.00–1.01), 1.00× (1.00–1.05) and 1.00× (0.96–1.02). The option stays off at every preset until M44's frozen baseline (#2145).

**Status:** 2026-12-16. The bench host without a reservation, beside other sessions' builds at load average 3–28: **development figures**. Ratios are the result; seconds are context.

**Measured at:** Zeebra `34f3e936` (branch `worktree-agent-abc186c15194e87a5`, tag `measured/1941-indexed-term-sort`). One `m34_matrix` binary for both arms (SHA-256 `86dc689fdf92a4b7…`), `--release --locked --features research-sigf4`, thin LTO, 16 codegen units, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`. The crossover is the release lib test harness at the same commit. Threadripper PRO 5995WX; the call reads taskset to CPUs 56–63, the crossover to CPU 60.

**Records:** [`research/1941-indexed-term-sort/`](../../research/1941-indexed-term-sort/README.md).

**Issue:** #1941, after #2184 delivered the setup sort opt-in ([`2177-ordered-row-insert.md`](2177-ordered-row-insert.md) §4 lists what it left).

## 1. Method

- **Sort clock.** `SignatureStages::setup_sort` (new, reply key `setup_sort_ns`) clocks the monic basis's term sorts alone, inside `setup`, under `F4Diagnostics::measure_stages`. #2177's note could only clock setup, which also normalizes the generators and seeds the pairs.
- **Arms**, one binary: `off` and `indexed` (`--indexed-term-sort`), interleaved with the order alternated per repetition, unstaged (the call) and `--stages`, one worker. Chain 1 and 2 (`poseidon2-air-chain-{1,2}@babybear`, 314 and 612 variables, `--engine adaptive`, route `Shipping(SparseCubic)`), five repetitions; the controls over M31 with `--engine f4`, three repetitions, and Katsura-11 again with five once the load fell (its three-repetition median read 0.96× at load 25).
- **Crossover.** An in-crate `#[ignore]` test (kept as [`crossover.rs.txt`](../../research/1941-indexed-term-sort/crossover.rs.txt) and removed from the source) times the comparator sort against the keyed sort, and the comparator `max_by` scan against the keyed scan, on 32 polynomials of random monomials of degree at most 3, at 16 and 200 terms (fewer where the ring has too few monomials), at 3 to 612 variables, under grevlex and grlex. Twenty-one paired rounds per cell, alternating which arm runs first; a ratio is the median of the per-round ratios comparator ÷ keyed, with their range.

## 2. Crossover across widths

Comparator ÷ keyed, median of 21 paired rounds (> 1: the keyed form is faster). Range in `crossover.jsonl`.

| N | grevlex sort, 16 / 200 terms | grlex sort, 16 / 200 terms | grevlex scan, 16 / 200 | grlex scan, 16 / 200 |
|--:|--:|--:|--:|--:|
| 3 | 1.11 / 1.11 (10 terms each) | 1.00 / 1.03 (10 terms each) | 1.91 / 1.91 | 1.87 / 1.84 |
| 4 | 1.36 / 1.41 (17) | 1.52 / 1.50 (17) | 1.58 / 1.58 | 1.63 / 1.61 |
| 8 | 1.35 / 1.35 (82) | 1.70 / 1.23 (82) | 1.76 / 1.76 | 2.27 / 2.29 |
| 12 | 1.03 / 1.19 | 1.54 / 1.14 | 1.95 / 1.50 | 2.90 / 2.51 |
| 16 | 1.42 / 1.39 | 2.65 / 1.48 | 1.84 / 1.55 | 3.52 / 2.71 |
| 32 | 1.77 / 1.59 | 3.94 / 2.06 | 1.89 / 1.58 | 4.70 / 3.61 |
| 64 | 2.00 / 1.96 | 1.98 / 1.73 | 1.88 / 1.42 | 1.76 / 1.66 |
| 128 | 2.53 / 2.31 | 2.63 / 2.09 | 1.72 / 1.54 | 1.66 / 1.60 |
| 314 | 2.79 / 2.79 | 3.36 / 2.72 | 1.64 / 1.59 | 1.64 / 1.50 |
| 612 | 3.06 / 3.19 | 3.45 / 3.44 | 1.74 / 1.44 | 1.71 / 1.36 |

- **The sort gains with width,** from level at 3 variables to about 3× at 314 and 612, the AIR rows' widths. At 3 variables grlex reads 1.00–1.03× with rounds down to 0.74×, so the gate excludes it: `INDEXED_MIN_VARIABLES = 4` in `src/sorting.rs`. Nothing at 4 or more variables reads below 1.03× in median (grevlex at 12 variables, 16 terms).
- **The scan never loses.** A scan compares each monomial once against the running maximum, so summing its degree once halves the degree work at any width.
- The cells are microseconds below 16 variables, so single rounds swing; the medians held between two runs of the read (the first run's output is not kept).

## 3. The sort alone on the AIR chain, and the call

From `summary.md`; five repetitions, one worker.

| Row | off call (s) | call off ÷ indexed | setup off / indexed (s) | sort off / indexed (s) | sort indexed ÷ off |
|---|--:|--:|--:|--:|--:|
| chain 1 | 1.963 | 1.05 (1.01–1.07) | 0.348 / 0.221 | 0.230 / 0.093 | 0.40 (0.36–0.46) |
| chain 2 | 10.295 | 1.05 (1.00–1.13) | 1.482 / 0.967 | 0.847 / 0.295 | 0.35 (0.34–0.37) |

- **The gate is missed, narrowly on chain 2.** The sort keeps 40% and 35% of its time against at most 33%. What remains is probably the tie-break (not profiled here): if these generators have few distinct degrees, most comparisons fall to the equal-degree walk over 314 or 612 exponents, plus the key vector and the permutation. A key that also carried the tie-break (the packed key of `positions_descending_packed` does not fit 314 exponents in 128 bits) would be the next step, and is not attempted here.
- **Setup falls 0.13 s and 0.52 s,** of which the sort is 0.14 s and 0.55 s; the keyed scan in normalization is not clocked on its own. The call ratios, 1.05×, agree with #2177's 1.03–1.08×.
- Bases agree in every reply (chain 1 `4e12d9b7…`, chain 2 `fb8d35ab…`).

## 4. Narrow controls

| Row | off call (s) | call off ÷ indexed | setup off / indexed (ms) |
|---|--:|--:|--:|
| Katsura-11 (5 reps) | 6.619 | 1.00 (1.00–1.01) | 0.1 / 0.1 |
| planted MQ-16 | 24.324 | 1.00 (1.00–1.05) | 0.5 / 0.4 |
| Eco-12 | 9.265 | 1.00 (0.96–1.02) | 0.1 / 0.1 |

- **No control is slower than 1.02× in median.** Their setup is under a millisecond, so the option cannot move the call by more than 0.01% here; the call ratios are the load.
- The sort clocks on these rows are tens of microseconds. On Eco-12 and Katsura-11 the keyed sort reads 1.3–1.9× slower in them: their generators have a handful of terms each, where a key vector's allocation outweighs the comparisons it saves. That costs microseconds per call and is not worth a term-count gate.
- Bases agree: Katsura-11 `c6d8e866…`, planted MQ-16 `55fc88bd…`, Eco-12 `2170d65c…`.

## 5. Limits

- Development figures on a shared host, one worker only; the setup stage has no team, so workers do not change it (#2177 §2).
- The crossover uses random degree-3 monomials; the AIR rows' own sort ratio (2.5–2.9× from the clocks above) agrees with its 314 and 612 rows.
- Height 3 has no kept record and was not run. The pinned adoption read belongs after #2145.
