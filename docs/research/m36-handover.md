# Signature prefix, then Monte Carlo F4: the handover is rejected (#1324)

**Verdict:** rejected. The handover failed the development count at every tested boundary.

**Status:** M36 package D. Rejected on the development count; the bench-host read was not spent.
The entry point stays as a research function (`research-sigf4`), not a route.
**Measured at:** `8c4de347` (tag `measured/1324-handover`), `cargo build --release --features
research-sigf4 --example m34_matrix` (thin LTO), rustc 1.99.1, Threadripper PRO 5995WX, one
worker per attempt. Product counts are deterministic. Every wall is an **unpinned development
figure**: eight attempts ran side by side on CPUs 40–47, beside other sessions' builds and outside
a reservation. Walls compare arms within a row and nothing more.
**Data:** [`research/1324-m36-handover/`](../../research/1324-m36-handover/README.md).
**Plan:** [`MILESTONE-PROBABILISTIC-SOLVING.md`](../MILESTONE-PROBABILISTIC-SOLVING.md) §3 (B2).

## 1. Result

`f4_handover` runs the signature engine to the end of a chosen degree and gives the elements at
minimal leads, with the inputs, to Monte Carlo conventional F4 (#1326, #1322). On every
development row counted, at every boundary, it is slower than the **exact** signature engine. So
is Monte Carlo conventional F4 on its own.

| Row (2^31 − 1 unless said) | Signature, exact | Monte Carlo F4 | Best handover (boundary) | Best handover ÷ signature |
|---|---:|---:|---:|---:|
| Eco-12 | 1.48 s | 3.66 s | 2.83 s (7) | 1.91 |
| Eco-13 | 11.84 s | 18.91 s | 14.16 s (8) | 1.20 |
| Eco-12 / Goldilocks | 2.42 s | 3.86 s | 3.16 s (7) | 1.31 |
| Chandrasekhar-H 11 | 0.93 s | 3.38 s | 3.39 s (3) | 3.65 |
| Chandrasekhar-H 12 | 4.17 s | 15.34 s | 15.41 s (3) | 3.70 |
| Chandrasekhar-H 13 | 21.64 s | stopped | stopped | — |
| Katsura-12 | 2.14 s | 9.85 s | 7.50 s (9) | 3.50 |
| Dense MQ 11 | 1.70 s | 5.36 s | 4.99 s (9) | 2.94 |

Seed 1; boundaries 2 to 9 were tried. Every completed attempt's basis digest equals the exact
one, at seeds 1, 2 and 3 where repeated (§3). On Chandrasekhar-H 13 the conventional leg stops at
the shipping `TooManyNonzeros` limit from every boundary up to 9.

## 2. Reading it against the gate

#1324's gate was 1.15× over the best existing Zeebra probabilistic route on Eco, with controls
within 1.05×. Against Monte Carlo F4 the handover gains 1.29× on Eco-12 and 1.14–1.34× on Eco-13
across three seeds, at boundary 7 or 8. A fixed boundary of 8 costs Chandrasekhar-H 1.22–1.28×,
so no single degree passes the controls, and the only online rule on the carry path
(`Boundary::LeadFall`) never fires before the signature run ends on six of the eight rows.

The gate's comparand is the wrong one, though. A probabilistic route that loses to the exact
engine has no use, and on these rows the exact signature engine is Zeebra's fastest route by
1.2× to 3.7×. The rule the count supports is therefore **no handover**: on a system the dispatcher
sends to the signature engine, the probabilistic entry point should run that engine.

## 3. Why the products do not turn into time

Eco-13, coefficient products in millions:

| Boundary | Signature prefix | Screening in the leg | Sum | Wall |
|---|---:|---:|---:|---:|
| 2 | 0 | 3,963 | 3,963 | 18.5 s |
| 6 | 22 | 3,369 | 3,391 | 16.5 s |
| 7 | 130 | 2,990 | 3,120 | 14.5 s |
| 8 | 493 | 2,624 | 3,117 | 14.2 s |
| 9 | 1,342 | 2,106 | 3,448 | 15.5 s |
| whole run (signature, exact) | 4,311 | — | 4,311 | 11.8 s |

The handover does remove products: 3.1 G at boundary 8 against 4.3 G for the whole signature
run, 28% fewer. It still takes 20% longer. The conventional leg pays for what the signature
engine does not: symbolic preprocessing of the full pair set (34–39% of Monte Carlo F4's wall,
[`m36-screening-census.md`](m36-screening-census.md)), and combinations whose support is the
union of a block's rows, which cost about two rows each to reduce. The screening count also
leaves out the leg's final interreduction.

Repeats at boundaries 7 and 8, seeds 2 and 3: Eco-12 2.91–3.09 s against 1.51 s, Eco-13
15.19–16.01 s against 11.57 s, Katsura-12 8.10–10.24 s against 2.34 s.

## 4. What this changes for M36

- **D is closed as rejected.** If package B's go rule failed, D was to become a route-selection
  study; this is that study's answer on the development rows, whatever the go rule reads.
- **The probabilistic quadrants depend on package C.** On R1, R2 and R3 development rows the
  screened conventional route is 1.6× to 4.6× slower than the exact signature route at one
  worker. The signature engine spends 55.9% of Eco-13's products on zero rows
  ([`m35-gap-profile.md`](m35-gap-profile.md) §1); only a signature-side test (#1319, #1323)
  removes them without leaving that engine.
- **Package A's probabilistic arm.** `--engine mc` is the only probabilistic arm today. The
  five-score read should report it beside the exact arm on every row, so that a row where the
  exact engine is the better probabilistic answer is visible.

## 5. Not done

- No reserved, pinned read. The margins here (1.2× at the closest row, over 3× on four) are
  larger than this box's side-by-side noise, which the seed repeats put near 10%.
- Katsura-11 is not in the M36 panel and was not run. Untouched rows were not run.
- 64-bit primes beyond Eco-12 at Goldilocks. Counted since on dense MQ and Eco-13:
  [`m37-handover-64-bit.md`](m37-handover-64-bit.md) (#1417).
