# M46 F: where msolve 0.12.0's conventional F4 does less on planted MQ-20 and bilinear 4×12 (#2458)

**Verdict:** reference: msolve's conventional F4 does not do fewer coefficient products than the route Zeebra ships on either row. It does 1.07× of Zeebra's on planted MQ-20 and 1.62× on bilinear 4×12, and leads on the clock by doing each product 2.4–5.4× faster. The one stage where it does less is pair selection after the basis is complete: on planted MQ-20 Zeebra's signature run spends 56.3% of its products on a degree-6 round whose 20,900 rows all reduce to zero, where msolve's leftover pairs cost 0.2% of its run. The go rule is met by that mechanism, and it is already built: `coprime_stop` (#1538) takes planted MQ-20 at 2³¹ − 1 from 20.2 s to 6.9 s at 8 workers, 2.92× on five development pairs, and puts it at 0.91 of msolve's conventional F4. No issue is filed: the build issue is #1538 and the default is #2459's to decide.

**Measured at:** Zeebra `32b7c645` (tag `measured/2458-round-products`): `main` at `c5687429` plus the study's instrument, feature `research-round-products`, retired in this note's pull request; `32b7c645` is the last commit that carries it. `m34_matrix --release --features research-round-products,research-work`. msolve 0.12.0 (`ee8e27aa`): the provisioned binary (SHA-256 `dd49faeb…242f`) for clocks, and for counts a private counting copy of the provisioned tree made by `tools/external/msolve-count.py` and this study's `shape_patch.py`. Bench host (Threadripper PRO 5995WX), 2026-12-26. **Counts** are at one worker and deterministic. **Clocks** are of two kinds, and each table says which: M45's publication cells (`research/2279-panel/`, Zeebra `1d0cf1e0`), quoted, and this study's development figures at 8 workers on unreserved CPUs 8–15 beside other sessions' builds.

**Issue:** #2458; plan [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 F. Method: [`msolve-012-work.md`](msolve-012-work.md) (#2257). Source reading: [`msolve-implementation.md`](msolve-implementation.md) §7. The panel: [`m45-l-panel.md`](m45-l-panel.md). Records: [`research/2458-msolve-f4-products/`](../../research/2458-msolve-f4-products/README.md), every table in full in [`tables.md`](../../research/2458-msolve-f4-products/tables.md).

## Summary

| Question | Answer |
|---|---|
| Does msolve's F4 do fewer products? | No. Zeebra does 0.94× of msolve's on planted MQ-20 (three rows) and 0.62× on bilinear 4×12. |
| Then why is msolve 1.5–4.0× ahead? | Products a second. By each engine's own clock msolve does 2.4–2.7× Zeebra's at 2³¹ − 1 on planted MQ-20, 4.2–4.3× at GF(31) at 1 and 8 workers, and 2.5× rising to 5.4× at 32 workers on bilinear (§3). |
| Largest product gap, by mechanism | **Pair selection**, on planted MQ-20 only: the signature queue goes on after the basis is complete. One round, 185.3 of 329.0 billion products, every row zero (§2). |
| Symbolic step, reducer choice, echelon form | No product gap through the last useful degree: Zeebra's matrices there are smaller and its products are 0.41× of msolve's (§2). The echelon form is where the clock goes, but a count cannot name a mechanism in it (§6). |
| Go rule | **Met**, by the stop that already exists. `coprime_stop` reads 2.92× at 8 workers on planted MQ-20 at 2³¹ − 1, development pairs; the round clocks of the shipped arm project 2.90× (§4). |
| Issue filed | None. #1538 is the build and is open; #2459 (M46 R) decides its default. Both have this note's figures. M45 read the stop on shapes up to 16×29 and not on the panel's 20×40 rows. |
| Bilinear 4×12 | The table is the result. Both engines spend most of their products on the round that proves the basis complete, and msolve's costs twice Zeebra's (§5). |

## 1. What was counted

**Rows.** Planted MQ-20 at 2³¹ − 1 (`mq-dense-20-s20@m31`) and bilinear 4×12 at BabyBear
(`bilinear-4x12-s1@babybear`), from the bytes M45's panel read. The panel's other two planted
rows, GF(31) and its held-out seed, were counted as well: they cost minutes and show the field
does not move a ratio.

**Arms.**

| Arm | What |
|---|---|
| Zeebra | `m34_matrix --engine adaptive` under the panel's flags, one worker, `--stages`. The dispatcher sends all four rows to the signature engine, as it did in the panel. |
| Zeebra, stop on | the same with `--coprime-stop`, on the planted rows |
| msolve F4 | 0.12.0 `--signature-f4 0 -g 2 -l 2 -t 1 -v 2`, the panel's `msolve-f4` line at one thread, on the input file that arm writes |

**The convention is #2257's.** A product is one entry of a pivot row applied to a row. msolve's
total leaves out its final reduction and includes its echelon form of the input. Zeebra's is
the signature rounds' `coefficient_products`, without the final interreduction. Zeebra counts
the entries right of a pivot's lead and msolve the pivot's stored length, a difference of one a
pivot application: 0.08% of msolve's total on planted MQ-20.

**What the instrument added.** `SignatureBatch` already held each round's degree, selected
rows, matrix shape, reducer rows, nonzeros and zero rows. The feature added the round's
products and the products on rows that end zero, two subtractions a round. On msolve's side
`shape_patch.py` makes the counting copy print each matrix's split: reducer rows, rows to
reduce, pivot columns, the columns right of them, and the nonzeros of each block of rows.

**Determinism.** Every arm's basis has the same size, and the stop leaves the basis digest
unchanged. Six 8-worker attempts taken while the study was set up, three with the stop and
three without, reported the one-worker totals to the digit; `dev-timings.jsonl` does not store
products.

**A degree is not the same thing on the two sides.** Zeebra's is a signature degree and msolve's
a pair degree. On planted MQ-20 they agree through degree 5. On bilinear they do not: msolve
ends at pair degree 6 and Zeebra's signatures run to degree 16.

## 2. Planted MQ-20 at 2³¹ − 1

Zeebra, by signature degree:

| degree | selected | matrix | reducer rows | nonzeros | zero rows | products | share |
|---:|---:|---|---:|---:|---:|---:|---:|
| 2 | 40 | 40 × 231 | 0 | 9,240 | 0 | 169,520 | 0.0% |
| 3 | 200 | 839 × 1,770 | 639 | 177,429 | 0 | 41,417,967 | 0.0% |
| 4 | 1,040 | 6,154 × 8,320 | 5,114 | 3,694,318 | 0 | 3,304,978,175 | 1.0% |
| 5 | 7,438 | 18,544 × 15,002 | 11,106 | 38,668,846 | 3,543 | 140,329,399,786 | 42.7% |
| 6 | 20,900 | 33,359 × 12,460 | 12,459 | 62,928,113 | 20,900 | 185,288,591,876 | 56.3% |
| 7–9 | 0 | — | 0 | 0 | 0 | 0 | 0.0% |
| all | 29,618 | | 29,318 | 105,477,946 | 24,443 | 328,964,557,324 | |

msolve 0.12.0 F4, round by round. "Right" is the columns right of the pivot columns:

| round | pair degree | pairs | matrix | reducer rows | right | nonzeros | new | zero | products | of them dense pivots | share |
|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 39 | 40 × 231 | 1 | 230 | 9,240 | 39 | 0 | 321,711 | 312,702 | 0.0% |
| 2 | 3 | 200 | 839 × 1,770 | 639 | 1,131 | 161,868 | 200 | 0 | 51,675,656 | 19,860,200 | 0.0% |
| 3 | 4 | 512 | 4,890 × 7,584 | 4,378 | 3,206 | 2,470,255 | 512 | 0 | 1,416,753,326 | 374,787,840 | 0.4% |
| 4 | 4 | 1,798 | 7,638 × 8,534 | 5,840 | 2,694 | 5,480,116 | 528 | 1,270 | 7,686,931,620 | 325,884,152 | 2.2% |
| 5 | 5 | 512 | 13,532 × 16,916 | 13,020 | 3,896 | 13,126,363 | 512 | 0 | 4,501,583,082 | 952,471,296 | 1.3% |
| 6 | 5 | 16,362 | 37,240 × 24,262 | 20,878 | 3,384 | 60,618,688 | 3,383 | 12,979 | 336,906,098,688 | 93,706,302,259 | 95.9% |
| 7–11 | 2–5 | 5,155 | at most 5,625 × 3,896 | 8,973 | 1 | 4,475,927 | 0 | 5,155 | 598,644,899 | 0 | 0.2% |
| all | | 24,578 | | 53,729 | | 86,342,457 | 5,174 | 19,404 | 351,162,008,982 | 95,379,618,449 | |

**Through degree 5 Zeebra does less of everything.** 8,718 rows selected against 19,423 pairs,
16,859 reducer rows against 44,756, 42.5 million nonzeros against 81.9 million, and 143.7
billion products against 350.6 billion: 0.41×. The matrix at degree 5 is 18,544 × 15,002 where
msolve's larger one is 37,240 × 24,262, and Zeebra reduces 3,543 rows to zero there where msolve
reduces 12,979. Symbolic preprocessing, the reducers it picks and the elimination of those
matrices are not where msolve does less.

**msolve is not cheaper at degree 4 or 5 for splitting them.** Its rule takes the 512 least
pairs of a degree with more than 2,048 first (`msolve-implementation.md` §7.4). Rounds 3 and 5
are those, and they are 1.7% of its run.

**The gap is one round.** After degree 5 the basis holds the 20 linear elements of the planted
point and is complete. Zeebra's queue still holds 103,035 entries at signature degree 6. The
criteria reject all but 20,900, and those are built into a 33,359 × 12,460 matrix whose
reducers lead every column but one. All 20,900 reduce to zero, for 185.3 billion products.
Degrees 7 to 9 are rejected whole.

**msolve meets the same state and pays 0.2% for it.** Its pair set holds 5,155 pairs after round
6. It selects them all, in five rounds whose matrices also have one column right of the pivots,
and every row reduces to zero for 0.6 billion products. Two things make that cheap, and both
are the conventional algorithm's:

- The pair update had the new linear elements to remove pairs with (§7.4). 5,155 are left.
- Any basis element may reduce any row, and 0.12.0 takes the shortest divisor (§7.3). In round
  9 the 513 reducer rows hold 1,026 entries: every one is a multiple of a two-term linear
  element.

A signature row may only be reduced by a multiple of smaller signature. A linear element found
at signature degree 5 has a multiple of signature degree 10 at a degree-6 lead, so the rows of
the degree-6 round cannot use it, and their reducers are the dense elements of degrees 4 and 5:
the matrix holds 1,886 entries a row. That is a reading of the signature rule and was not
counted.

**Named mechanism: pair selection.** What is selected once the basis is complete. It is the
whole product gap on this row. msolve's linear substitution and tail rewrite fire on none of
the four rows (0 and 0 in every record), and its row cache serves term positions and saves no
product, so the mechanisms #2257 rejected have no part in it. The planted rows at GF(31) read the same: 56.3% of the products
in the degree-6 round, 0.94× and 0.93× of msolve's total, 0.41× with the stop on.

## 3. The lead is in products a second

M45's publication clocks over the counts. A count does not change with the team.

| row | workers | Zeebra (s) | msolve F4 (s) | time, Zeebra ÷ msolve | products, Zeebra ÷ msolve | Zeebra, 10⁹ products/s | msolve, 10⁹ products/s | msolve ÷ Zeebra |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| planted MQ-20, 2³¹ − 1 | 1 | 119.99 | 52.55 | 2.28 | 0.94 | 2.7 | 6.7 | 2.44× |
| planted MQ-20, 2³¹ − 1 | 8 | 19.90 | 7.76 | 2.56 | 0.94 | 16.5 | 45.3 | 2.74× |
| planted MQ-20, 2³¹ − 1 | 32 | 7.86 | 3.16 | 2.49 | 0.94 | 41.9 | 111.1 | 2.65× |
| bilinear 4×12, BabyBear | 1 | 73.22 | 48.52 | 1.51 | 0.62 | 2.4 | 5.9 | 2.45× |
| bilinear 4×12, BabyBear | 8 | 16.91 | 7.27 | 2.33 | 0.62 | 10.4 | 39.4 | 3.78× |
| bilinear 4×12, BabyBear | 32 | 11.41 | 3.44 | 3.32 | 0.62 | 15.5 | 83.3 | 5.39× |
| planted MQ-20, GF(31) | 1 | 82.44 | 20.45 | 4.03 | 0.94 | 3.7 | 16.1 | 4.31× |
| planted MQ-20, GF(31) | 8 | 12.38 | 3.12 | 3.97 | 0.94 | 24.9 | 105.6 | 4.24× |
| planted MQ-20, GF(31) | 32 | 5.32 | 1.95 | 2.73 | 0.94 | 57.9 | 168.9 | 2.92× |

The held-out GF(31) seed reads as the development seed does (`tables.md` §2).

- **One worker.** msolve does 2.4× the products a second at both 31-bit primes and 4.3× at
  GF(31), where its 8-bit kernel applies.
- **Workers.** On planted MQ-20 at 2³¹ − 1 the two engines scale alike to 8 workers, 6.0× and
  6.8×. On bilinear they do not: Zeebra's rate grows 6.4× from 1 to 32 workers and msolve's 14.1×.
- **What msolve's products are.** On planted MQ-20, 27% are dense pivot rows applied to dense
  rows, all in round 6: its rows to reduce hold more than half as many entries as the 16,362 × 3,384
  block right of the pivots has cells, so it takes the dense route (§7.5). The other 73% are sparse pivots
  applied to those rows in interleaved groups. On bilinear 6% are dense.

A product is not one unit of time, and the two engines' products are not the same kind of
operation. This table says where the clock gap is, not what would close it (§6).

## 4. The go rule

*A mechanism becomes a build issue only if it projects 1.5× on planted MQ-20 at 8 workers.*

The mechanism of §2 has a switch: `SignatureTuning::coprime_stop` (#1538), off by default. It
ends the run once the minimal leads are pairwise coprime and the inputs reduce to zero by them
([`1538-coprime-stop.md`](1538-coprime-stop.md)). On all three planted rows it fires after
degree 5, the rounds before it are the shipped run's, and the basis digest is unchanged.

**Projected from the shipped arm alone.** The stop removes 56.3% of the products. At 8 workers
the rounds of signature degree 6 and above take 66% of the shipped call (64–66% over five
attempts), which projects 2.90× before the cost of the check.

**Read, as a development figure.** 8 workers, attempts interleaved off, on, msolve; a ratio
pairs the attempts of one repetition:

| planted MQ-20 at 8 workers | 2³¹ − 1, median (s) | min–max | GF(31), median (s) | min–max |
|---|---:|---|---:|---|
| Zeebra, shipped | 20.22 | 20.09–20.88 | 12.75 | 12.65–12.98 |
| Zeebra, `--coprime-stop` | 6.94 | 6.92–6.97 | 6.73 | 6.71–7.31 |
| msolve 0.12.0 F4 | 7.64 | 7.61–7.83 | 3.21 | 3.21–3.47 |
| shipped ÷ stop | **2.92** | 2.90–3.00 | 1.88 | 1.78–1.90 |
| shipped ÷ msolve | 2.64 | 2.57–2.74 | 3.94 | 3.74–3.97 |
| stop ÷ msolve | 0.91 | 0.89–0.92 | 2.10 | 2.09–2.11 |

Five pairs at 2³¹ − 1 and three at GF(31). The shipped and msolve cells are within 2% and 3% of
M45's publication cells (19.90 s and 7.76 s; 12.38 s and 3.12 s).

**The rule is met: 2.92× at 2³¹ − 1.** With the stop on, Zeebra is ahead of msolve's
conventional F4 on that row at 8 workers. At GF(31) the stop is worth 1.88× and leaves Zeebra
2.1× behind: the degree-6 round is cheaper there (5.3 s of 12.8 s) and msolve's rate is 4.2×
Zeebra's.

**No issue is filed, because the build issue exists.** #1538 is open and its switch is built.
M45 kept it opt-in on a guard gate: against Z0 only, BabyBear Chandrasekhar-H 13 at one worker
read 1.026 and Katsura-12 at 8 workers 1.023 ([`m45-s-signature.md`](m45-s-signature.md) §4).
Its default is #2459's decision in M46 R. Two facts go to that read, and are posted on both
issues:

- **The claimed row was too small.** #2459 lists the stop at 0.755, planted 16×29. M45 read no
  shape above 16×29. On the panel's own planted rows it is 0.34 at 2³¹ − 1 and 0.53 at GF(31) at
  8 workers, and it is the difference between 2.6× behind msolve's conventional F4 and ahead of
  it. #946's census had the product share right, 56.3% at 20×40.
- **A shape rule is available.** Both blocking rows are square systems, and the stop cannot fire
  on a row whose leads never become pairwise coprime. The route features already hold
  `generators` and `variables`. Whether `generators > variables` is the rule, and what the
  check costs on the rows it then skips, is R's to read.

The hand-over is not reopened: the stop needs no second engine, and #2258's rejection stands.

## 5. Bilinear 4×12 at BabyBear

| | Zeebra | msolve 0.12.0 F4 |
|---|---:|---:|
| rounds with a matrix | 15 | 10 |
| rows or pairs selected | 20,491 | 37,648 |
| reducer rows | 501,603 | 94,141 |
| matrix nonzeros | 274,307,708 | 133,182,240 |
| largest matrix | 108,097 × 109,072 | 56,032 × 31,770 |
| rows reduced to zero | 14,194 | 34,157 |
| products | 176,420,510,127 | 286,400,091,292 |
| the largest round | signature degree 7: 10,323 rows, 9,822 zero, 113.0 billion (64.1%) | pair degree 6: 26,082 pairs, all zero, 224.7 billion (78.4%) |
| products on rows that end zero | 133.6 billion (76%) | not counted |
| final reduction, outside the total | not counted | 564,688,449 |

- **Zeebra does 0.62× of msolve's products.** Its largest round costs half of msolve's largest.
  In both engines that round is the one that proves the basis complete: msolve's last round
  adds nothing, and 98% of Zeebra's degree-7 products are on rows that end zero.
- **Zeebra's matrices are larger and sparser.** Past degree 7 it builds nine more degrees of
  matrices, with 6,000 to 107,000 reducer rows for 3 to 1,507 selected rows. They hold 75% of
  its nonzeros and 23% of its products.
- **No stage of msolve's does less work,** and the coprime stop does not apply: the row is
  square and its basis has 2,738 elements.
- **The lead is rate and scaling** (§3): 2.45× in products a second at one worker, 5.4× at 32.

For scale, Zeebra's conventional F4 was forced on the two rows at one worker, one development
attempt each on a loaded host. On planted MQ-20 it selects msolve's 24,578 pairs, reduces the
same 19,404 rows to zero and builds the same 37,240 × 24,262 largest matrix; on bilinear it
selects 43,500 pairs to msolve's 37,648. It takes 860 s and 912 s, where the shipped route's
panel cells are 120 s and 73 s. The signature route is the right one to ship on both rows.

## 6. What is not answered

- **Why msolve does a product faster.** Counts cannot say. §7.5 of the source reading names
  three candidates in its echelon form: sparse pivots applied to interleaved groups of rows,
  the dense route for the block right of the pivots, and narrower kernels at small primes. None
  is projected here, so none passes the go rule. Each needs a pinned timing by stage, which is
  the bench-host half of #2458 and was not taken.
- **The stop at 1 and 32 workers, and on the guards.** The products are the same at every
  count. The clocks here are 8 workers only and development figures. R's pinned read is the
  one that decides.
- **Bilinear at 32 workers.** Zeebra's rate grows 6.4× from 1 to 32 workers on that row. Which
  stage holds it is package W's question and not a count.
- **msolve's kernels.** The counting copy was built with `-march=native`, AVX2 on this host,
  where #2257's was SSE2. Row group width does not change a count.
- **The signature reading in §2** (why the degree-6 round's reducers are dense) is from the
  rule, not from a counter.
