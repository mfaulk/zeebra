# The M36 panel (#1333)

**Verdict:** reference. Records the M36 panel and its selection rules.

**Measured at:** `a99610ad` (`m34_matrix`, reference digests and band times) and `9dbe9a7c`
(`sig_f4_study`, counts; the library differs only by #1337's opt-in fault injection). grobx is
0.155.1 at `8005a2a`. One worker, macOS aarch64, development rows only.

**Across profiles:** the Zeebra times come from the thin-LTO release build and the counts from the
fat-LTO one. Counts do not depend on the profile, and the times are used only as a band check.

This proposes the panel of [plan §5](../MILESTONE-PROBABILISTIC-SOLVING.md) for package A (#1321) to
freeze. The declaration, generators, records and full tables are in
[`research/1333-m36-panel/`](../../research/1333-m36-panel/README.md).

## The panel

52 scored rows at 2⁶⁴ − 59, 2⁶⁴ − 353, Goldilocks and 2³¹ − 1:

| Regime | Rows |
|---|---|
| R1 | Chandrasekhar-H 11–14 |
| R2 | Katsura 12–13, Eco 12–14 |
| R3 | dense MQ11 and MQ12 (`mq-full-N-s0`, the frozen wide-corpus `mq-random-N`) |
| R4 | Noon 9 and 10 |

**Untouched** is every row at 2⁶⁴ − 353, plus Chandrasekhar-H 14, Katsura-13 and Eco-14 at
2⁶⁴ − 59. That is M35's confirmation set, kept as it was, with its 2⁶⁴ − 353 support extended to R3
and R4. That gives 16 untouched rows and 36 development rows. The 18 records this panel shares with
M34, #1162 and #1189 have identical digests.

## What the counts chose

The selection rule was committed before any count was read. A rung joins when every development
row completes within 150 s on the laptop, on both Zeebra's exact route and grobx's default.

- **R3 gained one rung, not two.** At MQ13 and MQ14 Zeebra stops on the shipping 512 MB
  live-entry budget at every field. grobx hits the 300 s cap at 64 bits and completes at 2³¹ − 1 in
  13 s and 91 s. MQ11 → MQ12 is 1.74 G → 12.3 G coefficient products.
- **R4 is Noon,** the one public family with an application origin in #1189's panel besides
  Chandrasekhar-H, which is R1 already. Noon 11 stops on the same budget while grobx completes it in
  78–199 s. The alternative left for A is Chandrasekhar-H at BabyBear and KoalaBear.
- **The live-entry budget is the frontier,** inside the declared regimes as well. Chandrasekhar-H 14
  and Eco-14 at Goldilocks and 2³¹ − 1 stop on it, so 4 of the 36 development rows have no
  reference digest yet. Package G owns this (#1291, #1186).
- On the 11 ladder rows that completed on both sides, Zeebra and grobx agree by `basis_m33`.
