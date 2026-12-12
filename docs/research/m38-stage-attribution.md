# M38 A, bench host: Z0, and the 31-bit call attributed by stage against grobx (#1568)

**Verdict:** reference. Records the M38 baseline and the stage attribution used to screen the candidates.

**Status:** done, 2026-12-03. E31 is missed on every row but Noon-10 and E64 on Noon-9 alone, as
at M37. **The split rule is met** (the sparse arm is 35–67% of the call on three families).
**One stage outside the kernel meets N's go rule: symbolic preprocessing.** The plan's §2c does
not survive its re-take: the largest gap to grobx is inside the lane kernel, not outside it.
**Measured at:** Zeebra `a70aa22a` (tag `measured/1568-z0`), three `m34_matrix` binaries built from
one `git archive` of that commit with `--release`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`, `-C target-cpu=x86-64-v3`); grobx
0.202.1 `0ac297af` through `tools/external/grobx-driver`, built with `--release`.
**Mode:** `tools/bench-job` in **publication mode** under the exclusive reservation, CPUs 8–23,
Threadripper PRO 5995WX, 2026-12-03, one worker and one thread, 5 repetitions, arm order rotated.
Two sessions: `4866bb130ad1` is **void** (99 of 440 attempts flagged, every one by the clock
rule); `ff0c8984703a`, the same plan re-run, is the session read here (14 of 440 flagged). Every
figure below is from the second session's unflagged attempts. §8 compares the two.
**Data:** [`research/1568-m38-attribution/`](../../research/1568-m38-attribution/README.md); every
figure is in its generated [`tables.md`](../../research/1568-m38-attribution/tables.md).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §2, §2c, §4 (package A), §6.
**Counts:** [`m38-31bit-counts.md`](m38-31bit-counts.md) (#1567), whose products and charges this
note prices.

## Outcome

| Question | Answer |
|---|---|
| Where is Z0? | `a70aa22a`, not the planning base `02487dce`: four engine changes merged between them (§1) |
| E31 at Z0 | Missed. 1.47–2.17 on ten rows; Noon-10 0.34. Regime means: Chandrasekhar-H 1.71, Katsura and Eco 1.96, dense MQ 1.52 (§2) |
| E64 guard at Z0 | 0.24–0.82 on ten rows; Noon-9 1.46 (§2) |
| The sparse arm, of the call | 34.6–45.1% on Chandrasekhar-H, 47.9–66.5% on Katsura, 51.8–63.1% on Eco, 3.3–4.3% on dense MQ. Each is 5–7 points above #1414's, because the stages around it got cheaper (§3) |
| **Split rule** (30% on two families) | **Met**, on three families. S keeps its build hours if its screen passes |
| Time per product | On identical work Zeebra's kernels take 0.95–1.01 ns a product on Chandrasekhar-H against grobx's 0.55–0.60 ns a charge: **1.7×**. Katsura 1.9–2.1×, Eco 1.4–1.5×, dense MQ 1.0–1.3× (§5) |
| §2c, re-taken | Zeebra outside the kernel ÷ grobx's whole call is 0.84–0.99 on Chandrasekhar-H, 0.65–0.77 on Eco, **0.43–0.54 on Katsura and 0.48–0.64 on dense MQ**. The plan estimated 0.71–1.06 (§6) |
| **N's go rule** | **Symbolic preprocessing: go** (9.7–19.5% of the call, 2.4–4.1× grobx's, on three families). Bookkeeping qualifies on Eco only, final interreduction on dense MQ only, and elimination outside the kernels on none (§7) |
| B3, "the remainder does not shrink with the prime" | True of bookkeeping, symbolic and interreduction on both engines. What separates the fields is elimination: grobx's shrinks 3.9–9.7× from 2⁶⁴ − 59 to 2³¹ − 1 and Zeebra's 1.5–4.3× (§4) |

## 1. Z0

The plan's planning base is `02487dce`. `git log 02487dce..a70aa22a -- src` is not empty: #1553
(the pivot kernels start on a 64-byte line), #1555 (one sort per element type), #1552 and #1559
(research instruments in `sigf4/`) merged after it. Z0 is therefore frozen at `main` as it stood
when this package started, `a70aa22a`, tagged `measured/1568-z0`. `src/` and `examples/` there
equal `1917260d`'s, and `tools/external/grobx-driver` equals `c2f02439`'s, the commit #1549 read
grobx 0.202.1 at.

Five arms, all at one worker. Rows are the eleven development rows of
[`grobx-0202-read.md`](grobx-0202-read.md), from #1549's saved requests.

| Arm | What | Rows |
|---|---|---|
| `zeebra-exact` | `m34_matrix --engine adaptive`, no feature: the scored dispatcher | 11 at each field |
| `grobx-exact` | grobx 0.202.1, `exact_reduction`, one thread, digest-only reply | 11 at each field |
| `zeebra-sig` | `--engine sig --stages` (`research-sigf4`): the signature engine forced, with its stage clocks | 11 at each field |
| `census-arms`, `census-batches` | `--engine sig --stages --lane-census arms\|batches` (`research-lane-census`) | 11 at 2³¹ − 1 |

The dispatcher takes the signature route on all 22 rows, and `zeebra-sig` ÷ `zeebra-exact` is
0.97–1.01 paired, so the forced engine's clocks stand for the scored arm. Every arm returns one
`reduced-basis-v1` digest per row. A census attempt runs 1.01–1.07× the uncounted one.

## 2. E31 and the E64 guard

Zeebra ÷ grobx, median of per-repetition ratios with a paired bootstrap (ratio of medians where a
flag leaves the repetitions unequal). Regime means are M36's: geometric mean within a family, then
across families.

| Row | Zeebra (s) | grobx (s) | E31 | 95% | Zeebra (s) | grobx (s) | E64 | 95% |
|---|--:|--:|--:|---|--:|--:|--:|---|
| Chandrasekhar-H 11 | 0.654 | 0.380 | 1.722 | 1.691–1.736 | 0.796 | 1.023 | 0.775 | 0.771–0.779 |
| Chandrasekhar-H 12 | 3.113 | 1.771 | 1.752 | 1.745–1.778 | 3.905 | 5.281 | 0.738 | 0.736–0.740 |
| Chandrasekhar-H 13 | 15.919 | 9.541 | 1.668 | 1.655–1.672 | 20.543 | 28.741 | 0.717 | 0.712–0.720 |
| Katsura-12 | 1.490 | 0.815 | 1.832 | 1.811–1.873 | 2.436 | 5.037 | 0.484 | 0.484–0.491 |
| Katsura-13 | 12.048 | 5.547 | 2.167 | 2.143–2.223 | 18.682 | 35.626 | 0.525 | 0.524–0.527 |
| Eco-12 | 0.968 | 0.518 | 1.872 | 1.836–1.893 | 1.308 | 1.598 | 0.817 | 0.790–0.824 |
| Eco-13 | 6.201 | 3.111 | 1.993 | 1.981–2.019 | 8.657 | 10.844 | 0.797 | 0.791–0.805 |
| MQ-11 | 0.903 | 0.616 | 1.465 | 1.457–1.484 | 2.761 | 5.158 | 0.535 | 0.534–0.537 |
| MQ-12 | 6.189 | 3.920 | 1.586 | 1.574–1.703 | 18.881 | 35.826 | 0.527 | 0.525–0.528 |
| Noon-9 | 0.892 | 0.551 | 1.620 | 1.589–1.644 | 0.908 | 0.619 | 1.463 | 1.443–1.495 |
| Noon-10 | 6.283 | 18.868 | 0.335 | 0.325–0.339 | 6.367 | 26.550 | 0.240 | 0.239–0.240 |

| Regime | E31 | 95% | E64 | 95% |
|---|--:|---|--:|---|
| R1 Chandrasekhar-H | 1.714 | 1.702–1.723 | 0.743 | 0.741–0.745 |
| R2 Katsura, Eco | 1.962 | 1.952–1.979 | 0.638 | 0.633–0.641 |
| R3 dense MQ | 1.524 | 1.516–1.579 | 0.531 | 0.530–0.532 |
| R4 Noon | 0.736 | 0.725–0.743 | 0.593 | 0.588–0.599 |

**Against M37's Z0** ([`m37-z0-scores.md`](m37-z0-scores.md), `3778ffd4`, where the denominator
was the modified `grobx-gated` build of 0.155.1), on the five rows that note's §3 lists: Zeebra's
one-worker time is 0.77–0.96 of what it was (Noon-9 1.157 s to 0.892 s, Katsura-13 12.545 s to
12.048 s, Eco-13 6.623 s to 6.201 s, MQ-12 6.675 s to 6.189 s, Chandrasekhar-H 13 16.952 s to
15.919 s), and the ratio went from 2.05 to 1.62 on Noon-9, 2.22 to 2.17 on Katsura-13, 2.09 to
1.99 on Eco-13, 1.69 to 1.59 on MQ-12 and stayed at 1.67 on Chandrasekhar-H 13.

## 3. The lane census by arm

#1414's count, re-taken at `a70aa22a`. Shares inside one attempt, median of 4 or 5; the range is
within a point on every cell but two (`tables.md` §2). The counts are #1414's and #1567's to the
product.

| Row | Lane kernel, of the call | Sparse arm, of the kernel | Dense arm, of the kernel | **Sparse arm, of the call** | Dense arm, of the call | #1414: kernel, sparse arm |
|---|--:|--:|--:|--:|--:|---|
| Chandrasekhar-H 11 | 40.7% | 83.9% | 7.5% | **34.6%** | 3.1% | – |
| Chandrasekhar-H 12 | 46.0% | 87.5% | 6.9% | **40.1%** | 3.2% | 38.7%, 33.9% |
| Chandrasekhar-H 13 | 49.8% | 90.7% | 5.6% | **45.1%** | 2.8% | – |
| Katsura-12 | 70.0% | 68.5% | 28.9% | **47.9%** | 20.2% | 61.1%, 41.1% |
| Katsura-13 | 79.9% | 83.2% | 15.6% | **66.5%** | 12.5% | – |
| Eco-12 | 57.7% | 89.9% | 6.0% | **51.8%** | 3.4% | 48.7%, 44.0% |
| Eco-13 | 66.7% | 94.0% | 3.8% | **63.1%** | 2.6% | 61.9%, 58.0% |
| MQ-11 | 56.3% | 7.5% | 88.6% | **4.3%** | 50.4% | 47.5%, 3.2% |
| MQ-12 | 69.7% | 4.8% | 93.5% | **3.3%** | 65.2% | – |
| Noon-9, Noon-10 | 0% | – | – | – | – | – |

- **The split inside the kernel has not moved** (Eco-12 89.9% sparse against #1414's 89.3%). The
  kernel's share of the call rose 5–9 points on the rows #1414 read, because #1407, #1434 and
  #1415 made the rest of the call cheaper.
- **Conversion** (the five conversions of #1414 §2) is 4.2–9.3% of the call, against 3.0–7.7% then.
- **Noon has no lane.** Every batch stays on field rows; the field-row kernel is 11–12% of the
  call there and under 2% everywhere else.

## 4. Stage clocks on both sides

Zeebra's are `SigF4Statistics`' four clocks from `zeebra-sig`. grobx's are its report's round
clocks, mapped as [`m33-grobx-attribution.md`](m33-grobx-attribution.md) §2 mapped them:
bookkeeping = select + update + record, symbolic = symbolic + encode, elimination = reduce +
backsub + decode, interreduction = its final `inter` matrix. Elimination is split into the kernels
(Zeebra: the census's lane and field-row kernel; grobx: reduce + backsub) and the rest. Seconds at
2³¹ − 1, Zeebra / grobx, with the ratio; all eleven rows at both fields are in `tables.md` §3.

| Row | Bookkeeping | Symbolic | Elimination: the kernels | Elimination: outside | Interreduction | Call |
|---|---|---|---|---|---|---|
| Chandrasekhar-H 12 | 0.840 / 0.644 (1.30×) | 0.481 / 0.190 (2.54×) | 1.426 / 0.821 (1.74×) | 0.156 / 0.006 | 0.168 / 0.041 (4.07×) | 3.087 / 1.771 |
| Katsura-12 | 0.039 / 0.020 (1.90×) | 0.231 / 0.079 (2.92×) | 1.046 / 0.667 (1.57×) | 0.082 / 0.001 | 0.080 / 0.015 (5.48×) | 1.485 / 0.815 |
| Eco-12 | 0.160 / 0.076 (2.10×) | 0.152 / 0.044 (3.47×) | 0.562 / 0.352 (1.60×) | 0.029 / 0.001 | 0.054 / 0.035 (1.53×) | 0.958 / 0.518 |
| Eco-13 | 0.777 / 0.318 (2.44×) | 0.791 / 0.192 (4.13×) | 4.059 / 2.367 (1.71×) | 0.143 / 0.004 | 0.246 / 0.194 (1.27×) | 6.043 / 3.111 |
| MQ-11 | 0.012 / 0.010 (1.21×) | 0.160 / 0.047 (3.38×) | 0.500 / 0.499 (1.00×) | 0.058 / 0.001 | 0.156 / 0.032 (4.86×) | 0.888 / 0.616 |

The same stages as a share of Zeebra's call, and what each is over grobx's (Zeebra − grobx seconds,
over Zeebra's call):

| Row | Bookkeeping | Symbolic | The kernels | Elimination outside | Interreduction | Whole call over grobx's |
|---|---|---|---|---|---|--:|
| Chandrasekhar-H 12 | 27.2%, +6.3% | 15.6%, +9.4% | 46.2%, +19.6% | 5.1%, +4.9% | 5.5%, +4.1% | 42.7% |
| Katsura-12 | 2.6%, +1.2% | 15.6%, +10.2% | 70.5%, +25.5% | 5.5%, +5.5% | 5.4%, +4.4% | 45.1% |
| Eco-12 | 16.7%, +8.8% | 15.9%, +11.3% | 58.7%, +21.9% | 3.0%, +2.9% | 5.7%, +2.0% | 45.9% |
| Eco-13 | 12.9%, +7.6% | 13.1%, +9.9% | 67.2%, +28.0% | 2.4%, +2.3% | 4.1%, +0.9% | 48.5% |
| MQ-11 | 1.4%, +0.2% | 18.0%, +12.7% | 56.3%, +0.1% | 6.5%, +6.5% | 17.6%, +14.0% | 30.7% |

grobx's call also holds its basis text (1.1–4.7% of it, 9.6% on Noon-9), which Zeebra's call has
no counterpart of; the excess figures above do not credit it. What is left of either call after
the four stages is under 1% (1.5% on Noon-9).

Four readings:

1. **The kernels are the largest gap on three families**: 17–39% of Zeebra's call is kernel time
   over grobx's reduce + backsub on Chandrasekhar-H, Katsura and Eco. On dense MQ-11 the kernels
   are level, and on MQ-12 they are 1.28× grobx's (15% of the call).
2. **Symbolic preprocessing is 2.4–4.1× grobx's on every row** and 9–13% of the call over it. Per
   matrix entry Zeebra spends 9.2–14.7 ns and grobx 2.5–5.4 ns (`tables.md` §3c); on
   Chandrasekhar-H the two build the same 10.8 M, 40.8 M and 153.5 M entries.
3. **Bookkeeping is large on Chandrasekhar-H in both engines** (25–28% of Zeebra's call, 36–40%
   of grobx's) and only 1.2–1.3× grobx's there. It is 2.1–2.4× on Eco.
4. **Final interreduction is 4.1–6.0× grobx's off Eco** but 3–7% of the call there; on dense MQ
   it is 15–18%. On Eco, where grobx's interreduction matrix is about four times Zeebra's
   (`m38-31bit-counts.md` §5), it is 1.3–1.5×.

**Across the fields (B3).** The stages outside elimination cost each engine the same at either
field: on Chandrasekhar-H 12 Zeebra's bookkeeping, symbolic and interreduction are 0.840, 0.481
and 0.168 s at 2³¹ − 1 and 0.849, 0.488 and 0.172 s at 2⁶⁴ − 59, and grobx's 0.644, 0.190, 0.041
against 0.649, 0.193, 0.062. Elimination is what moves:

| Row | Zeebra elimination, 2⁶⁴ − 59 → 2³¹ − 1 (s) | Factor | grobx | Factor |
|---|---|--:|---|--:|
| Chandrasekhar-H 12 | 2.384 → 1.582 | 1.5× | 4.276 → 0.827 | 5.2× |
| Katsura-12 | 2.068 → 1.129 | 1.8× | 4.851 → 0.668 | 7.3× |
| Eco-13 | 6.744 → 4.202 | 1.6× | 9.253 → 2.371 | 3.9× |
| MQ-11 | 2.396 → 0.558 | 4.3× | 4.844 → 0.500 | 9.7× |

So B3 holds as stated, and it is half of the picture. Zeebra's stages outside elimination are
2–5× grobx's at both fields; at 64 bits a 1.4–2.3× lead in elimination hides them, and at 31 bits
that lead becomes a 1.6–2.0× deficit off dense MQ.

## 5. Time per product

A grobx charge counts a pivot row's whole length, lead included; Zeebra's products plus its pivot
applications are on that footing (`m38-31bit-counts.md` §1, whose totals these records reproduce
exactly). Kernel seconds over that count, at 2³¹ − 1:

| Row | Zeebra products + applications (M) | grobx charges (M) | Work, Z ÷ g | Zeebra kernels, ns | of which sparse arm | dense arm | grobx reduce + backsub, ns/charge | Z ÷ g |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | 275.7 | 275.2 | 1.00 | 1.01 | 0.98 | 0.58 | 0.60 | 1.68 |
| Chandrasekhar-H 12 | 1,493.9 | 1,492.2 | 1.00 | 0.95 | 0.93 | 0.64 | 0.55 | 1.73 |
| Chandrasekhar-H 13 | 8,109.2 | 8,102.5 | 1.00 | 0.97 | 0.95 | 0.77 | 0.55 | 1.76 |
| Katsura-12 | 1,461.7 | 1,740.1 | 0.84 | 0.72 | 0.80 | 0.53 | 0.38 | 1.87 |
| Katsura-13 | 11,436.6 | 12,416.6 | 0.92 | 0.83 | 0.84 | 0.71 | 0.39 | 2.14 |
| Eco-12 | 589.0 | 522.4 | 1.13 | 0.95 | 0.95 | 0.57 | 0.67 | 1.42 |
| Eco-13 | 4,334.5 | 3,801.9 | 1.14 | 0.94 | 0.93 | 0.61 | 0.62 | 1.50 |
| MQ-11 | 1,746.2 | 1,763.0 | 0.99 | 0.29 | 0.81 | 0.26 | 0.28 | 1.01 |
| MQ-12 | 12,274.5 | 12,309.7 | 1.00 | 0.35 | 0.76 | 0.33 | 0.27 | 1.28 |

- **The sparse arm costs 0.80–0.98 ns a product; grobx's whole kernel costs 0.38–0.67 ns a
  charge** on the rows where Zeebra is on that arm. This is `m38-31bit-counts.md` §9's open
  question, answered: on Chandrasekhar-H, where the work is identical, the difference is the
  kernel and its surroundings, not the work.
- **The dense arm is at grobx's rate on MQ-11** (0.26 against 0.28 ns) and slower on MQ-12 (0.33
  against 0.27). Off MQ a dense product costs 0.53–0.77 ns: the arm visits 3.1–3.5 cells for
  each (#1414 §4).
- **At 2⁶⁴ − 59 the order reverses**: Zeebra's elimination is 1.37–1.67 ns a tail product and
  grobx's 2.43–2.88 ns a charge (`tables.md` §4).
- Noon is 5–6 ns a product in both engines; its 17–129 M products are not where its time is.

## 6. The plan's §2c, re-taken

Zeebra's call less the census's kernel share, over grobx's whole call. One job, one field, one
commit, where the plan's table mixed two of each.

| Row | Zeebra exact (s) | Kernels, of the call | Zeebra outside the kernels (s) | grobx exact, whole call (s) | **Outside ÷ grobx** | Plan's estimate | E31 | E31, sparse arm free | E31, kernels at grobx's seconds |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| Chandrasekhar-H 11 | 0.654 | 42.4% | 0.377 | 0.380 | **0.99** | – | 1.72 | 1.13 | 1.43 |
| Chandrasekhar-H 12 | 3.113 | 46.2% | 1.676 | 1.771 | **0.95** | 1.06 | 1.76 | 1.05 | 1.41 |
| Chandrasekhar-H 13 | 15.919 | 49.9% | 7.981 | 9.541 | **0.84** | – | 1.67 | 0.92 | 1.31 |
| Katsura-12 | 1.490 | 70.5% | 0.440 | 0.815 | **0.54** | 0.71 | 1.83 | 0.95 | 1.36 |
| Katsura-13 | 12.048 | 80.1% | 2.397 | 5.547 | **0.43** | – | 2.17 | 0.73 | 1.32 |
| Eco-12 | 0.968 | 58.7% | 0.400 | 0.518 | **0.77** | 0.98 | 1.87 | 0.90 | 1.46 |
| Eco-13 | 6.201 | 67.2% | 2.036 | 3.111 | **0.65** | 0.74 | 1.99 | 0.74 | 1.44 |
| MQ-11 | 0.903 | 56.3% | 0.394 | 0.616 | **0.64** | 0.82 | 1.47 | 1.40 | 1.47 |
| MQ-12 | 6.189 | 69.7% | 1.877 | 3.920 | **0.48** | – | 1.58 | 1.53 | 1.34 |
| Noon-9 | 0.892 | 11.9% | 0.786 | 0.551 | **1.43** | – | 1.62 | 1.62 | 1.61 |

The last two columns are arithmetic on the row and not measurements: the sparse arm's share
removed, and Zeebra's kernels set to grobx's reduce + backsub seconds.

- **The time outside the kernel is smaller than the plan estimated on every row it listed**, by
  0.09–0.21 of grobx's call. The plan's risk clause reads "well under 0.7 of grobx's call": that
  holds on Katsura and dense MQ, is borderline on Eco, and does not hold on Chandrasekhar-H.
- **A free sparse arm would put seven of nine scored rows at or under 1.13**, against the plan's
  estimate of 0.88–1.19 on four. Nobody has a free arm; the column is a ceiling.
- **Kernels at grobx's rate leave 1.31–1.47.** That is the part N's stages own: 18–28% of the
  call over grobx's, spread over symbolic, bookkeeping, interreduction and elimination outside
  the kernels.

## 7. The plan's §6 rules

### The split rule

"S's build and pinned read keep theirs only if A's re-take has the sparse arm at 30% or more of
the call on two families and S's step 1 passes." **Met on three families**, every read row of
each: Chandrasekhar-H 34.6%, 40.1%, 45.1%; Katsura 47.9%, 66.5%; Eco 51.8%, 63.1%. Dense MQ is
3.3–4.3% and Noon has no sparse arm. The other half of the rule is S's screen (#1572), not read
here.

R's entry rule (the arm at 40% or more on two families with S on) is met at Z0 on Katsura and
Eco, and on Chandrasekhar-H 12 and 13 but not 11. It has to be re-read with S on.

### N's go rule, by stage

"The stage at 10% or more of the call on two families and at least twice grobx's seconds for the
same stage." A family qualifies when every read row of it does. Each cell: share of Zeebra's
call, Zeebra ÷ grobx. Noon is shown and not counted: the plan leaves it to #1416, and on Noon-10
grobx hands over to its plain route.

| Stage | Chandrasekhar-H 11 / 12 / 13 | Katsura-12 / 13 | Eco-12 / 13 | MQ-11 / 12 | Noon-9 | Families | Rule |
|---|---|---|---|---|---|---|---|
| **Symbolic** | 19.5%, 2.8× / 15.6%, 2.5× / 14.3%, 2.7× | 15.6%, 2.9× / 12.5%, 3.2× | 15.9%, 3.5× / 13.1%, 4.1× | 18.0%, 3.4× / **9.7%**, 2.4× | 46.6%, 2.3× | Chandrasekhar-H, Katsura, Eco | **go** |
| Bookkeeping | 25.1%, 1.2× / 27.2%, 1.3× / 28.3%, 1.2× | 2.6%, 1.9× / 1.4%, 2.3× | 16.7%, 2.1× / 12.9%, 2.4× | 1.4%, 1.2× / 1.0%, 1.8× | 24.5%, 1.3× | Eco | no-go |
| Interreduction | 6.9%, 4.1× / 5.5%, 4.1× / 4.1%, 4.3× | 5.4%, 5.5× / 3.1%, 6.0× | 5.7%, 1.5× / 4.1%, 1.3× | 17.6%, 4.9× / 15.4%, 4.9× | 15.2%, 2.9× | dense MQ (and Noon) | no-go |
| Elimination outside the kernels | 5.5% / 5.1% / 2.8% | 5.5% / 2.8% | 3.0% / 2.4% | 6.5% / 4.1% | 0% | none | no-go |
| Elimination, the kernels (S's) | 42.4%, 1.7× / 46.2%, 1.7× / 49.9%, 1.8× | 70.5%, 1.6× / 80.1%, 2.0× | 58.7%, 1.6× / 67.2%, 1.7× | 56.3%, 1.0× / 69.7%, 1.3× | 11.9%, 1.1× | none at 2× | S's package |

**One stage qualifies.** The plan's risk "the remainder may be spread thin" is what the read
found: the stages outside the kernels are together 18–28% of the call over grobx's, and only
symbolic passes alone. Two near misses, each one family short:

- **Final interreduction** qualifies on dense MQ and on Noon. If Noon-9 counts as a family, it is
  a go; under the plan's §2 it does not.
- **Bookkeeping** qualifies on Eco. On Chandrasekhar-H it is the second-largest stage of the
  call but only 1.2–1.3× grobx's, so the 2× clause fails there.

### The ranking: seconds over grobx's, on two families

Zeebra − grobx seconds as a share of Zeebra's call, mean over a family's rows; ranked by the
second-largest family, which is what a stage offers on two.

| Rank | Stage | Chandrasekhar-H | Katsura | Eco | dense MQ | Rule |
|--:|---|--:|--:|--:|--:|---|
| – | Elimination, the kernels (S) | 19.4% | 32.4% | 25.0% | 7.6% | S's package |
| 1 | Symbolic preprocessing | 10.3% | 9.4% | 10.6% | 9.2% | go |
| 2 | Bookkeeping | 5.0% | 1.0% | 8.2% | 0.4% | no-go (Eco only) |
| 3 | Elimination outside the kernels | 4.3% | 4.1% | 2.6% | 5.3% | no-go (under 10% of the call) |
| 4 | Final interreduction | 4.2% | 3.5% | 1.4% | 13.1% | no-go (dense MQ only) |

Rank 3's comparator is a floor: grobx's only clock for work outside its kernel is decode, and its
reduce clock holds whatever setup its reduction does.

### Where each stage lives

Line numbers are at `a70aa22a`. Three of the four stages are different functions of one file.

| Stage | Files | Functions |
|---|---|---|
| Symbolic preprocessing | `src/grobner/sigf4/engine.rs`, `src/grobner/sigf4/table.rs`, `src/grobner/sigf4/lead_index.rs` | `Engine::symbolic` (1344–1550), `Engine::reducer` (1103–1148), `View::products` and `intern_times` (213–350); `MonomialTable` |
| Bookkeeping | `src/grobner/sigf4/engine.rs`, `src/grobner/sigf4/signature.rs` | `Engine::batch`'s selection (1169–1250) and insertion tail (1300–1340), `rewriter`, `reject_by_syzygy`, `rank` (1014–1170), `insert`, `pairs`, `insert_koszul` (2313–2500); `SyzygyStore` |
| Final interreduction | `src/grobner/sigf4/interreduce.rs`; the call in `engine.rs::run_as` (about 640–680 and 760–780) | `interreduce_in_columns`, `minimal`; the fallback `engine.rs::interreduce` (883) into `src/grobner/f4/interreduce.rs` |
| Elimination outside the kernels | `src/grobner/sigf4/engine.rs`, `src/grobner/sigf4/claim.rs` | `Engine::eliminate` (1597–2070), `claim`, `settle`, `promotion` (2133–2310), `ReducerBlock` (2638–2800) |
| The kernels (S) | `src/linalg/lane.rs`; `engine.rs` `Workspace::reduce*` (2798–3200) | `reduce_in`, `apply`, `LaneRow::from_monic` and `to_field` |

- **Symbolic and #1410 collide**: both edit `table.rs` and `Engine::symbolic`. Sequential.
- **Interreduction runs beside anything**: it has its own file and about forty lines of `run_as`.
- **Bookkeeping and symbolic share `engine.rs` and the table's reducer cache**
  (`table.reducer`, `set_reducer`), which `Engine::reducer` reads from inside symbolic.
- `main` has moved since Z0: #1569 (packed monomial keys in the symbolic stage), #1570 (an
  exponent-level index in the syzygy store) and #1571 (final interreduction in the lane) merged
  behind switches while this ran. The line numbers above are Z0's, and none of the three is in
  these figures.

## 8. The two sessions

| Session | Attempts | Flagged | Verdict |
|---|--:|--:|---|
| `4866bb130ad1` | 440 | 99 (22.5%), all by the clock rule | void |
| `ff0c8984703a` | 440 | 14 (3.2%): 14 by the clock rule, 2 of those also by load | read here |

In the first session the cycle-counted clock fell 3–10% below its arm's median for three
stretches of 20 to 60 attempts, with no compiler, no foreign time on the bench CPUs and load
under 2.5. The 20% rule voids it. Its unflagged attempts agree with the second session: E31 by
row is within 0.05 on ten rows and 0.11 on Katsura-13 (2.062 against 2.172, on three samples a
side), and E64 within 0.007 on every row (`tables.md` §0). The second session stopped once at
attempt 406, `mode-refused` on load 4.53, and was resumed 15 minutes later when the load fell.

## 9. Limits

- **Development rows at 2³¹ − 1 and 2⁶⁴ − 59 only.** BabyBear, the scored untouched field, is
  I's to read.
- **Zeebra's kernel seconds are a share from an instrumented attempt applied to an
  uninstrumented call.** The census attempt runs 1–7% slower, and its kernel share is taken
  inside it. The elimination clock of the uninstrumented arm bounds the kernels from above and
  agrees: on Eco-12, elimination 0.591 s against kernels 0.562 s.
- **An arm's time includes the scan to the next nonzero column**, as in #1414.
- **grobx's stages are its own clocks under M33's mapping.** Its encode is counted in symbolic
  (0.004–0.05 s on the scored rows) and its decode in elimination. Moving either changes no
  verdict.
- **grobx's symbolic figure per entry is per entry of the matrix**, not per entry built: it
  takes 21–69% of its rows from the previous round's matrix (`m38-31bit-counts.md` §4).
- **"Family qualifies" is read as every read row of the family.** With "any row", symbolic also
  qualifies on dense MQ and nothing else changes.
- **Why grobx's charge is cheaper is not measured here.** `m38-31bit-counts.md` §8 reads its
  step from source (one accumulator a column, four target rows a band); S's screen prices it.

## 10. Budget

Two sessions of 82 minutes each, 2.75 bench hours, of the package's 4; the reservation was held
for 3.0 hours, 15 minutes of it waiting out the load refusal. The initial experiment and the one
corrective iteration are both spent: the corrective iteration was the whole re-run the void rule
asks for.

## Reproduce

See [`research/1568-m38-attribution/README.md`](../../research/1568-m38-attribution/README.md).

## Instrument retired

The research features this note names (`research-lane-census`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
