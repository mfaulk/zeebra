# M36 at Z0: the five scores on the development rows (#1321)

**Verdict:** rejected. The M36 baseline fails the go rule for more screening work and the parallel probabilistic gate.

**Status:** M36 package A. All five scores are missed or unread at Z0. Package B's go rule is not
met.
**Measured at:** Zeebra `4ab1027c` (tag `measured/1321-z0`), `m34_matrix` built from
`git archive` of that tag with `--profile release-fat`; grobx `8005a2a1` through
`tools/external/grobx-driver`, stock and with the #1332 gates patch (identity `8f5391d9…`, arm
`grobx-gated`, a *modified* build). Threadripper PRO 5995WX, CPUs 8–23, `tools/bench-job` in
**publication mode** under the exclusive reservation, 2026-11-30. Jobs `cc7c066fd30e` (probe),
`f2a66391fefe` (plain-only), `968eb940defa` (timed, 5 repetitions), `89b108c06951` (certified),
`daa39ea0743e` (three long rows, 1 repetition). 4 of 1,296 attempts were flagged contaminated
and are excluded. 4.47 bench hours of the package's 5.
**Data:** [`research/1321-m36-a/`](../../research/1321-m36-a/README.md).
**Plan:** [`MILESTONE-PROBABILISTIC-SOLVING.md`](../MILESTONE-PROBABILISTIC-SOLVING.md) §4–§6.

## 1. Result

Arms: Zeebra exact is the dispatcher (`--engine adaptive`); Zeebra probabilistic is Monte Carlo
conventional F4 (`--engine mc`, whole-call failure bound 2⁻³² stated on every reply). grobx runs
at one thread in every arm. Every completed arm on a row returns the same basis digest.

| Score | Arms | Verdict at Z0 |
|---|---|---|
| Q1 | probabilistic, 1 worker ÷ grobx default | Missed. 1.36–2.59 at the 64-bit primes, 6.2–9.7 at 2³¹ − 1, and 15 of 36 rows stop on a budget |
| Q2a | exact, 1 worker ÷ `grobx-certified` | Missed on completion only: 3 rows stop. On the other 33, `grobx-certified` is still running at twice Zeebra's median (R < 0.5) |
| Q2b | exact, 1 worker ÷ grobx gated | Missed. Met row by row at the 64-bit primes except Noon-9 (0.37–1.09); 1.70–2.28 at 2³¹ − 1 except Noon-10 |
| Q3 | probabilistic, 16 workers ÷ grobx default | Missed. The second condition fails: probabilistic ÷ exact at 16 workers is 1.14–5.50, never below 0.87 |
| Q4a | exact, 16 workers ÷ `grobx-certified` | As Q2a |
| Q4b | exact, 16 workers ÷ grobx gated | Missed: 3 rows stop, and 11 rows above 1.10 (2³¹ − 1 and Noon-9) |
| P | point pipelines | Not read: no grobx point arm exists (#1327) |

The scored table with paired-bootstrap intervals is
[`score.md`](../../research/1321-m36-a/score.md).

Three findings decide the rest of the milestone:

1. **The exact arm is Zeebra's best answer to grobx's probabilistic default.** Exact ÷ grobx
   default at one worker is 0.98–1.06 on Chandrasekhar-H and Katsura at the 64-bit primes, where
   the probabilistic arm is 1.97–2.59.
2. **The 31-bit field is the largest gap.** Off Noon, grobx is 2.5–8× faster at 2³¹ − 1 than at a 64-bit
   prime on the same system; Zeebra's probabilistic arm is 1.03–1.23× faster. Exact ÷ grobx
   default there is 1.79–3.76 (Noon-10: 0.63).
3. **Completion.** The probabilistic arm stops on the shipping budget (32M nonzeros, or 200,000
   columns on Noon-10) on 15 of 36 rows. The exact arm stops on 3: Eco-14 at Goldilocks and
   Chandrasekhar-H 14 at both fields read, at 1 and at 16 workers. grobx completes all 36.

## 2. The arms side by side

Median seconds of the call, 5 repetitions (`n` is 1 on the three long rows). `stop` is a budget
stop. The two grobx columns are the Zeebra times that a ratio of 1.00 corresponds to, which
packages B–H gate against. Exact and probabilistic results are in separate columns; grobx
default is probabilistic with no stated bound, grobx gated is exact.

| Row | Exact, 1 | Prob., 1 | Exact, 16 | Prob., 16 | grobx default | grobx gated | n | Exact ÷ default | Exact ÷ gated | Exact@16 ÷ default | Prob. ÷ exact @16 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12@goldilocks | 1.77 | 2.72 | 1.36 | 2.07 | 1.54 | 1.62 | 5 | 1.15 | 1.09 | 0.89 | 1.52 |
| eco-12@m31 | 1.06 | 2.43 | 0.99 | 1.80 | 0.35 | 0.52 | 5 | 2.99 | 2.03 | 2.79 | 1.82 |
| eco-12@w59 | 1.69 | 2.63 | 1.33 | 2.01 | 1.53 | 1.62 | 5 | 1.11 | 1.04 | 0.87 | 1.51 |
| eco-13@goldilocks | 11.80 | 13.47 | 7.94 | 9.51 | 8.35 | 11.08 | 5 | 1.41 | 1.06 | 0.95 | 1.20 |
| eco-13@m31 | 6.52 | 11.74 | 5.08 | 7.85 | 1.73 | 3.14 | 5 | 3.76 | 2.08 | 2.93 | 1.54 |
| eco-13@w59 | 11.62 | 12.92 | 7.83 | 8.95 | 8.36 | 10.83 | 5 | 1.39 | 1.07 | 0.94 | 1.14 |
| eco-14@goldilocks | stop | stop | stop | stop | 80.81 | 97.04 | 1 | — | — | — | — |
| eco-14@m31 | 51.80 | stop | 34.35 | stop | 15.48 | 25.78 | 5 | 3.35 | 2.01 | 2.22 | — |
| gen-chandrasekhar-h-11@goldilocks | 1.03 | 2.51 | 0.66 | 1.75 | 0.97 | 1.01 | 5 | 1.06 | 1.01 | 0.68 | 2.63 |
| gen-chandrasekhar-h-11@m31 | 0.75 | 2.36 | 0.64 | 1.61 | 0.38 | 0.38 | 5 | 1.99 | 1.97 | 1.71 | 2.50 |
| gen-chandrasekhar-h-11@w59 | 1.02 | 2.45 | 0.66 | 1.71 | 0.97 | 1.01 | 5 | 1.04 | 1.00 | 0.68 | 2.58 |
| gen-chandrasekhar-h-12@goldilocks | 5.08 | 11.33 | 2.57 | 6.93 | 4.90 | 5.26 | 5 | 1.04 | 0.97 | 0.52 | 2.70 |
| gen-chandrasekhar-h-12@m31 | 3.30 | 10.88 | 2.47 | 6.53 | 1.77 | 1.78 | 5 | 1.87 | 1.85 | 1.39 | 2.65 |
| gen-chandrasekhar-h-12@w59 | 4.90 | 11.10 | 2.55 | 6.77 | 4.89 | 5.25 | 5 | 1.00 | 0.93 | 0.52 | 2.65 |
| gen-chandrasekhar-h-13@goldilocks | 25.84 | stop | 11.65 | stop | 25.94 | 28.57 | 5 | 1.00 | 0.90 | 0.45 | — |
| gen-chandrasekhar-h-13@m31 | 17.07 | stop | 11.19 | stop | 9.52 | 9.64 | 5 | 1.79 | 1.77 | 1.17 | — |
| gen-chandrasekhar-h-13@w59 | 25.61 | stop | 11.61 | stop | 25.94 | 28.57 | 5 | 0.99 | 0.90 | 0.45 | — |
| gen-chandrasekhar-h-14@goldilocks | stop | stop | stop | stop | 145.56 | 163.88 | 1 | — | — | — | — |
| gen-chandrasekhar-h-14@m31 | stop | stop | stop | stop | 57.62 | 58.66 | 1 | — | — | — | — |
| katsura-12@goldilocks | 3.67 | 7.35 | 1.08 | 5.81 | 3.59 | 5.01 | 5 | 1.02 | 0.73 | 0.30 | 5.36 |
| katsura-12@m31 | 1.64 | 6.51 | 0.91 | 5.00 | 0.70 | 0.82 | 5 | 2.33 | 1.99 | 1.29 | 5.50 |
| katsura-12@w59 | 3.50 | 7.07 | 1.07 | 5.55 | 3.59 | 4.99 | 5 | 0.98 | 0.70 | 0.30 | 5.19 |
| katsura-13@goldilocks | 26.37 | stop | 5.34 | stop | 26.40 | 35.75 | 5 | 1.00 | 0.74 | 0.20 | — |
| katsura-13@m31 | 12.80 | stop | 4.35 | stop | 4.91 | 5.66 | 5 | 2.60 | 2.26 | 0.89 | — |
| mq-full-11-s0@goldilocks | 3.89 | 4.79 | 0.89 | 3.64 | 2.78 | 5.15 | 5 | 1.40 | 0.75 | 0.32 | 4.08 |
| mq-full-11-s0@m31 | 1.04 | 3.85 | 0.72 | 2.75 | 0.40 | 0.61 | 5 | 2.64 | 1.70 | 1.82 | 3.80 |
| mq-full-11-s0@w59 | 3.84 | 4.54 | 0.90 | 3.44 | 2.78 | 5.15 | 5 | 1.38 | 0.75 | 0.32 | 3.82 |
| mq-full-12-s0@goldilocks | 27.76 | 27.34 | 4.52 | 21.53 | 19.48 | 36.04 | 5 | 1.43 | 0.77 | 0.23 | 4.76 |
| mq-full-12-s0@m31 | 6.91 | 22.25 | 3.26 | 16.69 | 2.39 | 3.93 | 5 | 2.90 | 1.76 | 1.37 | 5.12 |
| mq-full-12-s0@w59 | 26.22 | 26.35 | 4.47 | 20.50 | 19.45 | 36.01 | 5 | 1.35 | 0.73 | 0.23 | 4.59 |
| noon-10@goldilocks | 10.18 | stop | 9.98 | stop | 19.19 | 27.26 | 5 | 0.53 | 0.37 | 0.52 | — |
| noon-10@m31 | 10.10 | stop | 9.92 | stop | 16.02 | 20.06 | 5 | 0.63 | 0.50 | 0.62 | — |
| noon-10@w59 | 10.13 | stop | 9.91 | stop | 19.18 | 27.30 | 5 | 0.53 | 0.37 | 0.52 | — |
| noon-9@goldilocks | 1.27 | stop | 1.33 | stop | 0.63 | 0.62 | 5 | 2.01 | 2.05 | 2.11 | — |
| noon-9@m31 | 1.25 | stop | 1.31 | stop | 0.55 | 0.55 | 5 | 2.28 | 2.28 | 2.38 | — |
| noon-9@w59 | 1.27 | stop | 1.32 | stop | 0.63 | 0.62 | 5 | 2.00 | 2.04 | 2.08 | — |

`@w59` is 2⁶⁴ − 59, `@m31` is 2³¹ − 1. The exact arm at 16 workers is compared with grobx at one
thread, as the plan defines Q3 and Q4.

## 3. Package B's go rule: not met

The rule (plan §6): Monte Carlo conventional F4 within 1.25× of grobx plain-only on two regimes.
grobx plain-only is the stock driver with `signatures: false`; each of its replies is checked to
have run plain-only. Median of 3, one worker.

| Regime | 64-bit primes | 2³¹ − 1 |
|---|---|---|
| R1 Chandrasekhar-H | H-11 1.11–1.15; H-12 1.25–1.28; H-13, H-14 stop | 4.63–4.78; H-13, H-14 stop |
| R2 Katsura, Eco | Katsura-12 0.82–0.84; Eco-12 1.71–1.76; Eco-13 1.55–1.61; Katsura-13, Eco-14 stop | 5.07–6.87 |
| R3 dense MQ | MQ-11 0.89–0.93; MQ-12 0.76–0.78 | 4.51–5.00 |
| R4 Noon | stop | stop |

One regime passes (R3, at the 64-bit primes only). By the plan this rescopes D to route
selection; D's handover was measured and rejected separately
([`m36-handover.md`](m36-handover.md)).

## 4. Stage attribution

Zeebra's own stage clocks (`--stages`) on the probabilistic arm's median attempt, as a share of
the call. The per-row table is [`plain.md`](../../research/1321-m36-a/plain.md). grobx's report
carries no stage clocks, so the attribution is one-sided.

| Family (64-bit primes) | Symbolic | Elimination | Interreduction | Construction | Other |
|---|---:|---:|---:|---:|---:|
| Chandrasekhar-H 11–12 | 39–45% | 27–31% | 8–10% | 5–6% | 15–16% |
| Eco 12–13 | 34–38% | 35–51% | 4–19% | 4–5% | 5–7% |
| Katsura 12 | 26–28% | 56–58% | 5% | 4% | 7% |
| Dense MQ 11–12 | 21–27% | 53–65% | 5–8% | 4–5% | 5–7% |

- Where the route is within 1.25× of grobx plain-only (MQ, Katsura-12), elimination is over half
  the call. Where it is behind (Chandrasekhar-H, Eco), symbolic preprocessing is 34–45%.
- At 2³¹ − 1 the shares barely move and the call is 3–19% shorter, while grobx's is 4–7× shorter.
  The route has no 31-bit lane to speak of.

## 5. What this decides

| Package | Decision from this read |
|---|---|
| B (#1322) | Go rule not met. Cheaper screening cannot reach Q1 on this route: symbolic preprocessing and the missing 31-bit lane are outside what screening touches |
| D (#1324) | Already rejected on counts; the rescoped route-selection question is answered by §2: select the exact arm |
| E (#1289, #1325) | Rejected. Probabilistic ÷ exact at 16 workers is 1.14–5.50 on every row both complete |
| G | The budget stops in §1 item 3 are the completion frontier: Eco-14 at 64 bits and Chandrasekhar-H 14 stop on the 32M-nonzero budget on every Zeebra arm |
| I (#1328) | Reads the untouched rows and the comparand columns. The 31-bit lane is the gap to carry into the next milestone |

## 6. Limits

- Development rows only. The untouched rows are not read here.
- The three long rows have one repetition, so no interval; their only use is that grobx completes
  and Zeebra stops.
- `grobx-certified` was truncated on every row, so Q2a and Q4a say only that R is below 0.5.
- Q3 and Q4 put Zeebra at 16 workers against grobx at one thread.
