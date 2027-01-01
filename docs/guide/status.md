# Status: what is implemented

What Zeebra implements and how it stands against other engines. The root
[README](../../README.md) is a landing page and carries none of this detail. This page is updated
when a milestone is integrated, not by each pull request: a result is recorded in its own note
under [`docs/research/`](../research/).

## Competitive standing

The figures from M36 on are of the exact dispatcher, `GradedEngine::Adaptive`
(`m34_matrix --engine adaptive`). Since M40 (#1354) it is the default: `F4Options::default()` and
the command line run it ([F4 guide](f4.md#through-the-conventional-entry-points)). Before M40 they
ran conventional F4.

Zeebra is competitive and its standing is mixed. In M45's panel it is ahead of grobx on all eight
workstation rows at 32 workers and behind it on five of them at 8 workers and at one; M46 repeated
the panel's 32-worker cells on a second day and every cell ranks the same. msolve 0.12.0's
conventional F4 leads Zeebra on planted MQ and bilinear rows by doing each coefficient product
faster: Zeebra's band kernel spends 1.16–1.19 cycles a product at 2³¹ − 1 against msolve's
0.64–0.67, and a 32-bit band cell (M48) did not close it. M48's final tree (measured at
`f68e790b` beside 0.12.0, released as 0.13.0) takes the Poseidon2 AIR chain's basis
1.43–1.64 times faster again at 8 workers, which puts Zeebra ahead of msolve as it ships at every
height (0.97 at height 1, 0.36 at height 4) and 1.6–2.4× behind grobx. It takes held-out bilinear
4×12 at 32 workers to 0.88 of 0.12.0 by running the signature batch's serial maps on the worker
team, and leaves bilinear 8×8 and planted MQ-20 at 0.94–0.99. It holds one matched frontier lead,
on a row whose answer also follows by substitution. It has outperformed Singular on benchmarks
such as Katsura-11 and random MQ systems. The
[competitive board](../../research/competitive/COMPETITIVE.md) records every attempt, including
those that failed or hit a limit.

| Geometric mean, Zeebra ÷ comparand, M43's workstation rows (M45 panel) | 1 worker | 8 workers | 32 workers, one session |
|---|--:|--:|--:|
| grobx 0.202.2 | 0.905 (7 rows) | 0.760 (8 rows) | 0.224 (8 rows) |
| msolve 0.12.0, as it ships | 0.986 (6 rows) | 0.688 (6 rows) | 0.502 (6 rows) |
| msolve 0.12.0, `--signature-f4 0` | 1.369 (6 rows) | 1.521 (6 rows) | 1.346 (6 rows) |

Below 1 Zeebra is faster. The 32-worker column is the session of 2026-12-26; M46 repeated its
twenty cells on another day and each ranks the same in both
([protocol §7.5](../research/external-comparison-protocol.md#75-a-comparand-cell-that-moves-between-sessions-2139),
[`m46-a-baseline.md`](../research/m46-a-baseline.md)).

- **M33**, the [M33 integration report](../MILESTONE-COMPETITIVE-BENCHMARKING.md#172-competitive-scoreboard):
  grobx stays 1.08–1.48× ahead at one worker on wide primes (2.35× on a held-out random MQ row),
  and msolve 1.9–2.8× ahead on MQ10 at 4–8 workers. Zeebra beat msolve on Katsura-11 at 8 workers,
  but that win did not hold on the held-out rows.
- **M34**, [generalizable selection](../MILESTONE-GENERALIZABLE-SELECTION.md): measured whether
  choosing among Zeebra's algorithms per input pays, and looked for one class of systems where
  Zeebra leads. Its
  [integration report](../MILESTONE-GENERALIZABLE-SELECTION.md#18-integration-report-m34-i-1046)
  found no selection headroom robust enough to build a selector on
  ([findings](../research/m34-selection-findings.md)), and no confirmed competitive class.
- **M48**, [product rate](../MILESTONE-PRODUCT-RATE.md#6-integration-report-2631), scored
  *Minimum*, with the *Exceptional* panel clause met (measured at `f68e790b`, released as 0.13.0,
  beside the frozen baseline `8c8b6836`, 0.12.0; bench host, `--release`, publication mode on
  reserved cores; two sessions on different days for every 32-worker cell; guards under #2590's
  layout protocol; grobx 0.202.2 and msolve 0.12.0):
  - Held-out bilinear 4×12 at 32 workers reads 0.887 and 0.881 of 0.12.0 against a bar of 0.85,
    and planted MQ-20 at 2³¹ − 1 at 8 workers 0.987 against 0.80: both missed. The product gap to
    msolve is the elimination kernel's inner loop, and the one build aimed at it was rejected.
  - Sparse basis terms on wide rings make the AIR chain's basis 1.47, 1.60, 1.43 and 1.64 times
    faster at heights 1–4 at 8 workers; against msolve as it ships it reads 0.97, 0.63, 0.44 and
    0.36, against grobx 1.61–2.41.
  - On the standing panel the mean against msolve `--signature-f4 0` over the workstation rows
    is 0.957 at 8 workers and 0.801 and 0.808 at 32 in two sessions (0.12.0: 0.970; 0.855, 0.915).
  - Bilinear 9×9 projects at 7.7 h at 32 workers: no attempt. Every guard cell passes under the
    protocol before the freeze; on a second day one 32-worker cell's layout read was short and
    stays due.
- **M46**, [working cores](../MILESTONE-WORKING-CORES.md#6-integration-report-2460), scored
  *Minimum* with one guard cell over its bar (measured at `fdc3dc22`, released as 0.12.0, beside
  the frozen baseline `4d6333ae`, 0.11.0; bench host, `--release`, publication mode on reserved
  cores; two sessions on different days for every 32-worker cell; grobx 0.202.2 and msolve 0.12.0):
  - A census of the signature engine's ranked cascade found one worker of 32 computing for 72.5%
    of the pass on bilinear 8×8. A second lane, which lets a row serve later rows from its
    announcement, takes bilinear 8×8 at 32 workers to 0.592 and 0.592 of 0.11.0 at BabyBear
    (813 s to 482 s) and 0.427 and 0.433 at Goldilocks (2,681 s to 1,147 s). Held-out bilinear
    4×12 reads 0.886 and 0.886 against a bar of 0.80: missed.
  - Six changes to conventional F4's bookkeeping on wide rings make the Poseidon2 AIR chain's
    basis 2.35, 2.56, 2.65 and 2.71 times faster at heights 1–4 at 8 workers, at the same peak
    memory. Against msolve as it ships it reads 1.43, 1.01, 0.63 and 0.59; against grobx
    2.4–4.0.
  - msolve's conventional F4 does not do fewer coefficient products than Zeebra; it does each
    2.4–5.4× faster. Eight options became defaults, five behind a rule on the input.
  - Of 72 guard cells 71 are inside 1.02 of 0.11.0; `katsura-13@babybear` at 8 workers reads
    1.0204 [1.014, 1.024] (#2590).
- **M45**, [defaults and leads](../MILESTONE-DEFAULTS-AND-LEADS.md#6-integration-report-2281),
  scored *Minimum* (measured at `1d0cf1e0`, and at the release candidate `5eb4e3a7` for the
  guards, beside the milestone's frozen baseline `7c194615`, bench host, `--release`, publication
  mode on reserved cores; grobx 0.202.2 and msolve 0.12.0 in the same jobs, msolve in two arms):
  - Every one of the 35 performance switches that were off by default has a verdict: 5 are
    defaults, 8 are removed, 19 stay opt-in with a blocking row each and 3 were not read. With a
    sixth rule, the ranked cascade on bilinear shapes, the no-flag tree is 0.568 of the baseline
    on held-out bilinear 4×12 at 8 workers and 0.525 at 32 (nine or more pairs), and the AIR chain's point
    takes 0.05–0.07 of the baseline's time. 32 ÷ 8 on that bilinear row is 0.675 against a target
    of 0.60, which is why the milestone did not score *Successful*.
  - Against grobx on M43's eight workstation rows the geometric mean is 0.224 at 32 workers
    (one session), 0.760 at 8 and 0.905 at one (seven rows; on the eighth, Poseidon2 R_P = 3,
    Zeebra completes in 1,682.6 s and grobx stops at the 1,740 s wall, one attempt each). Zeebra
    is ahead on all eight at 32 and behind on planted MQ-20, MQ-14 and MinRank at 8 and at one.
  - msolve 0.12.0 is 1.2–3.6× faster than 0.11.0 at 32 workers on the four rows both versions
    read. Against it as it ships the mean is 0.50 at 32 workers (0.20 against 0.11.0 on the
    shared cells), 0.69 at 8 and 0.99 at one. Its conventional F4 (`--signature-f4 0`) leads
    Zeebra by 2.3–4.0× on planted MQ-20 and 1.5–3.3× on bilinear 4×12; over the six rows it
    accepts the mean is 1.35 at 32 workers.
  - On the Poseidon2 AIR chain's basis Zeebra is 5–11× behind grobx and 1.4–8.9× behind msolve
    at heights 1–4. The default point entry returns a verified point on heights 1 and 2 in
    0.45–0.50 of grobx's lex pipeline, nine pairs a cell.
  - One matched lead at 32 workers, four hours and 256 GiB: Feistel-MiMC r10 by the lex route
    completes in 18.05 s where grobx, the only applicable comparand, is stopped at the wall. The
    row is a chain whose lex basis also follows by back-substitution in 1.5 s, so the lead
    reflects grobx's change of order on this shape and not the row's difficulty. On single grobx
    attempts, bilinear 8×8 at Goldilocks is 0.281 of grobx, the D = 16,807 point 0.028 and
    dense MQ-16 at Goldilocks 0.306. Poseidon2 R_P = 4 and bilinear 9×9 were not attempted.
- **M44**, [breaking the four-hour barrier](../MILESTONE-FOUR-HOUR-BARRIER.md#6-integration-report-2161),
  scored *Minimum* (measured at `7c194615` beside the milestone's frozen baseline `9b61b171`,
  bench host, `--release`, publication mode on reserved cores; grobx 0.202.1 and msolve 0.11.0):
  - Goldilocks Poseidon2 R_P = 4 and BabyBear bilinear 9×9 still stop at four hours and 256 GiB at
    32 workers for Zeebra, grobx and msolve alike. No rung separates the engines at matched worker
    counts.
  - Package D's four F4 options are on by default: the AIR chain call is 2.48–5.90× faster than the
    baseline at heights 1–3. On M40's 24 guard rows the final tree is 0.555–1.011 of the baseline,
    with the same bases.
  - On the held-out seed, nine pairs a cell: bilinear 4×12 is 0.752 of the baseline at 32 workers,
    and 0.479 with the opt-in ranked cascade, whose 32 ÷ 8 is 0.554. Planted MQ-20 at GF(31) is
    0.271; Poseidon2 R_P = 3 is 0.960 (basis) and 0.982 (point task).
- **M43**, [the parallel frontier](../MILESTONE-PARALLEL-FRONTIER.md#13-integration-report-1911),
  reported as *remainder halved* and *level at 32*: the small-prime lane, a team for the
  signature pair loop and the `sparse_cubic_linear` route on by default (measured at `6c1e9ad3`
  beside the milestone's frozen baseline `9b61b171`, bench host, `--release`, publication mode
  on reserved cores; grobx 0.202.1 and msolve 0.11.0 in the same jobs; nine pairs on the level
  rows, three elsewhere):
  - Planted MQ-20 at 32 workers against grobx at 32: 1.00 at 2³¹ − 1 and 0.93 at GF(31) of the
    grobx cells read at the baseline, from 1.67 and 3.57 (0.59 and 0.49 against grobx's slower
    cells in the same session, #2139). The one-thread remainder of the call is 0.18 of the
    baseline's on both rows.
  - 32 workers take 0.33–0.51 of the 8-worker time on six workstation rows and 0.73 on bilinear
    4×12, where msolve leads at 32 workers by 1.20.
  - The frontier: planted MQ-22 at 2³¹ − 1, planted MQ-24 at GF(31) and MinRank d=2 q = 11
    complete for Zeebra, grobx and msolve alike (single attempts at `b49e7e85`, 4-hour tier);
    Poseidon2 R_P = 4 and bilinear 9×9 stop at the wall for Zeebra and for the comparand that
    ran them. No rung separates the engines.
  - On M40's 24 guard rows at 1 and 8 workers the final tree is 0.537–1.005 of the baseline,
    with the same bases.
- **M42**, [solving at scale](../MILESTONE-SOLVING-AT-SCALE.md#13-integration-report-1807),
  reported as *rules*: three routing rules and a team of sixteen for the Wiedemann route adopted
  (measured at `73c40399` beside the milestone's frozen baseline `610eb940`, bench host,
  `--release`, dev mode on reserved cores; grobx 0.202.1's exact lex pipeline at 8 workers run
  in the same jobs; nine pairs on the held-out rows, three or fewer elsewhere):
  - Poseidon2 at Goldilocks, quotient dimension 2,401: a verified point in 4.2 s against
    grobx's 29.0 s, 0.146 [0.145, 0.146] of it on a held-out seed, from 1.03–1.06 at the
    baseline. At dimension 16,807 the default route returns a verified point in 326.5 s at 32
    workers (one read, a development seed), where no pipeline did before.
  - The milestone's bar, 0.67 on held-out rows of two families, is **not met**. Poseidon2 at
    KoalaBear is 1.45 of grobx's pipeline (#1878), and planted MQ at GF(31) 2.21.
  - Three more changes are merged and off by default: a routing rule for dense conversion
    (Katsura-13 in 18 s against 150 s, Katsura-14 in 121 s where the default stops at 64 GiB), a
    memory bound for the classical walk, and a team for the signature pair loop (1.09–1.33× at
    32 workers on three rows).
  - One row is slower than at the baseline: sparse conversion of Feistel-MiMC at nine rounds,
    1.10 at every count (#1864).
  - Bilinear 8×8 at BabyBear and MinRank d=3 at q=9 complete for the first time, under a 4-hour,
    256 GiB tier at the baseline tree. Poseidon2 R_P=4 and the AIR chain at height 2 do not.
  - On six workstation rows the final tree is 0.989–1.004 of the baseline with the same bases;
    32 workers take 0.30–0.50 of the 8-worker time on five and 0.79 on bilinear. On 13 BabyBear
    guard rows it is 0.978–1.022; the 2⁶⁴ − 59 guard rows were not read at the final tree.
- **M41**, [workstation scale](../MILESTONE-WORKSTATION-SCALE.md#13-integration-report-1737),
  reported as *research delivered*: no engine change adopted (measured at `ec045bdb` beside the
  milestone's frozen baseline `8acc419b`, bench host, `--release`; grobx 0.202.1 and msolve
  0.11.0 figures from the baseline's session; three repetitions a cell):
  - The first read on rows that need the machine: 29 rows in dense and planted MQ, bilinear,
    MinRank, Poseidon2 and a Plonky3 AIR chain take 60 s or more at one worker or 8 GiB.
    Seven were confirmed at 1 to 64 workers.
  - With each engine at its fastest count up to 32 workers, Zeebra takes 0.14–1.00 of grobx's
    exact time on three 31-bit rows (mean 0.45) and 0.18–0.34 on two Goldilocks rows (0.25).
    grobx is slower at 32 threads than at 8 or 16 on every one. At one worker grobx leads on
    dense MQ-14 (1.58) and planted MQ-20 (1.32).
  - At small fields Zeebra is behind grobx: 2.23× on planted MQ-20 at GF(31) and 4.19× on
    MinRank at GF(32003), and 0.98 of msolve's time on the two. On MinRank the dispatcher
    holds the team to eight workers (#1784).
  - 32 workers take 0.33–0.50 of the 8-worker time on four of six rows; bilinear is 0.79. From
    32 to 64 the call gains 1.19–1.45× on three rows of four. No 64-worker figure is clean
    (#1762).
  - Limits can now be derived from one stated memory ceiling (`--memory-ceiling`), and a stop
    names its resource.
  - Three counts each stopped a build: bookkeeping on the team, per-worker memory (1–4% of
    peak), and dense MQ's interreduction lane (1.11–1.15× at one worker against a 1.15× bar).
  - Order conversion on dense systems stops at quotient dimension 8,192 inside 64 GiB, in
    operator construction; Katsura-14 converts in 1,286 s with a 117 GiB peak.
  - The final tree is within 1.6% of the baseline on every panel cell and returns the same
    bases; no M40 row is slower than 0.985 of it.
- **M40**, [the serial stages](../MILESTONE-SERIAL-STAGES.md#13-integration-report-1657), reported
  as *X31 narrowed*: five changes adopted and the exact dispatcher made the default (measured at
  `420b39ee`, untouched BabyBear rows, bench host, both sides built with `--release`, grobx
  0.202.1, three repetitions a cell):
  - Symbolic preprocessing, the parallel cascade's band, the cascade's kept rows and final
    interreduction now run on the worker team, all on by default. This read is the first of the
    combined default. Paired against the milestone's frozen baseline it is 1.29–2.41× faster at
    8 workers on every row, and 1.001–1.024× at one worker. Peak memory at 8 workers is up to
    1.22× the baseline's (Eco-13).
  - With each engine at its fastest count, the exact dispatcher is 1.01–1.57× behind grobx's
    exact arm on ten rows. It is ahead on Katsura-13 (0.87) and Noon-10 (0.27), and Noon-9 is at
    1.66. M39 read 2.0–3.0× on twelve. Regime means: Chandrasekhar-H 1.48, Katsura and Eco 1.14,
    dense MQ 1.10.
  - 8 workers are faster than one on every row (0.20–0.78 of the one-worker time); Eco was slower
    at 8 than at 1.
  - At one worker it is 0.96–1.60× behind grobx's exact arm (Noon-10 0.31), as before: the
    milestone did not build for one worker.
  - At 2⁶⁴ − 59 no row is slower than the baseline at one worker (0.987–1.030). With each engine at
    its fastest count Zeebra is ahead on ten of eleven rows (0.19–0.78), Noon-9 aside (1.46).
  - Bookkeeping is the largest part still on one thread: 56% of Chandrasekhar-H 13's 8-worker call.
  - Against msolve 0.11.0 at GF(65521), exact against exact, process wall on both sides (reported):
    Zeebra's command line is 0.23–0.70 of msolve's time at one worker on ten of twelve rows and
    0.60–0.87 with each at its fastest count. Cyclic-7 and Cyclic-8 are 2.6–14.4× behind.
- **M39**, [bands, row reuse and where the workers stall](../MILESTONE-BAND-ELIMINATION.md#13-integration-report-1610),
  reported as *band*: one change adopted (measured at `55320494`, untouched BabyBear rows, bench
  host, both sides built with `--release`, grobx 0.202.1):
  - The four-row band is on by default. At BabyBear and one worker the exact dispatcher is
    1.02–1.66× behind grobx's exact arm, Noon-10 aside (0.33), where M38 read 1.43–2.16×, and
    1.02–2.72× behind its default. Katsura-13, Eco-14 and Chandrasekhar-H 14 are within 6% of
    the exact arm.
  - Paired against the milestone's frozen baseline the band is 1.26× on Chandrasekhar-H, 1.52×
    on Eco and 1.75× on Katsura. It does not move Noon, and dense MQ stays at 1.50 and 1.66×
    behind, with dense MQ-12 2% slower than the baseline (#1643).
  - No row at 2⁶⁴ − 59 is more than 0.6% slower than the baseline (eleven rows).
  - With each engine at its fastest count the exact dispatcher is 2.0–3.0× behind grobx's exact
    arm on twelve of thirteen rows (reported, not scored). The band runs at one worker only, so
    on Eco one worker is now Zeebra's fastest count (#1641).
  - The multicore deficit is attributed by stage at 2³¹ − 1 (measured at `33d3a80a`): at 8
    workers 62–83% of Zeebra's call is serial, and symbolic preprocessing is the first or second
    serial part on every row.
  - Row reuse (1.03–1.04× against a bar of 1.05×) and packed monomial keys were read and not
    adopted; both stay off.
- **M38**, [the exact 31-bit quadrant](../MILESTONE-SPARSE-LANE.md#13-integration-report-1573),
  reported as research delivered with nothing adopted (measured at `a12af7bd`, untouched BabyBear
  rows, bench host, both sides built with `--release`). grobx is now 0.202.1, multi-threaded,
  and its exact arm is its own `exact_reduction` option, where M37's was a modified build:
  - At BabyBear and one worker the exact dispatcher is 1.43–2.16× behind grobx's exact arm and
    1.43–3.70× behind its default, Noon-10 aside (0.34 and 0.42). This is M37's standing re-read
    against the new version, not a change in Zeebra, and it is a little worse on most rows.
  - With grobx at 8 threads the exact dispatcher is 2.1–3.5× behind its exact arm at Zeebra's own
    best worker count, and 1.7–9.1× behind its default, on twelve of thirteen rows (reported, not
    scored). grobx gains more from 8 threads than Zeebra does from 4, 8 or 16 workers.
  - The gap is attributed by stage at 2³¹ − 1 (measured at `a70aa22a`): the work is the same,
    Zeebra's elimination kernel costs 1.4–2.1× grobx's per product on three families, and
    symbolic preprocessing costs 2.4–4.1× grobx's on every row.
  - Every build entered was rejected by its pre-declared rule: no one-row form of the 31-bit
    sparse step reached 1.25× (best 1.15×), and packed monomial keys gained 1.03–1.08× against a
    bar of 1.05× on two families. Six switches merged off by default, and with them off `main`
    is 1.0–4.6% slower than the milestone's frozen baseline at one worker (#1602).
  - At GF(65521) grobx's exact arm is 1.89–2.78× ahead on four rows and msolve 0.11.0's exact
    mode 4.5–7.1× behind Zeebra (measured at `e1afad9d`).
- **M37**, [prime-field throughput](../MILESTONE-PRIME-FIELD-THROUGHPUT.md#13-integration-report-1425),
  closed as research delivered (measured at `66549b26`, untouched rows, bench host, both sides
  built with `--release`):
  - At 64-bit primes the exact dispatcher takes 0.28–0.84 of the time of grobx with its random
    tests closed, at one worker, on every row but Noon-9 (1.56). Against grobx's probabilistic
    default it is at 0.40–1.05, Noon-9 aside (1.55).
  - At the 31-bit field (BabyBear) it is 1.29–2.07× behind grobx with its random tests closed and
    1.32–3.58× behind grobx's default, Noon-10 aside. This is the largest gap.
  - At 16 workers against grobx 0.155.1's one thread it was at 0.09–0.67 at 64 bits and
    0.59–1.72 at BabyBear, Noon-9 aside. This is not a standing: grobx 0.202.1 is
    multi-threaded, and M38 voided the comparison
    ([M38 §2a](../MILESTONE-SPARSE-LANE.md#2a-grobx-02021)); M38 and M39 above give the
    multicore reads against grobx's threads.
  - Peak memory is 0.75–1.46× grobx's on six of eight memory cells when the basis is returned as
    rows over shared columns (`f4_columns_reported`); Eco-13 is at 1.58 and 2.63. With the default
    output it is 2.05–3.67×.
  - Against msolve 0.11.0's exact mode at BabyBear, Zeebra's exact arm takes 0.10–0.35 of the time
    at one worker. The table sets Zeebra's in-process call clock beside msolve's process wall
    (startup and printing included), on one msolve attempt a cell
    ([M37 §13.5](../MILESTONE-PRIME-FIELD-THROUGHPUT.md#135-unscored-comparand-column)), so it
    is unscored and favours Zeebra by msolve's startup.
- **M36**, [probabilistic solving](../MILESTONE-PROBABILISTIC-SOLVING.md#13-integration-report-1328),
  closed as research delivered with its probabilistic target missed (measured at `c1dc7157`,
  untouched rows, 64-bit primes, bench host):
  - No probabilistic route in Zeebra beats its exact signature route. Monte Carlo conventional F4
    is 1.34–2.46× behind grobx's default at one worker and slower than Zeebra's exact arm at 16.
  - The exact dispatcher against grobx's probabilistic default, one worker: 0.92–1.03 on
    Chandrasekhar-H and Katsura, 1.11–1.40 on Eco, 1.34–1.38 on dense MQ, 0.49 on Noon-10 and
    1.86 on Noon-9.
  - Against grobx with its random tests closed, an exact comparison, Zeebra is at or under 1.06
    on every row but Noon-9 (1.92). At 16 workers against grobx 0.155.1's one thread it was 0.12–0.82,
    Noon-9 aside, a comparison void since grobx 0.202.1 (M38 §2a).
  - The largest gap is the 31-bit field: 1.79–3.76× behind grobx's default at 2³¹ − 1 (measured
    at `4ab1027c`, development rows).
  - Eco-14 and Chandrasekhar-H 14 now complete under the default 3 GB live budget.
- **M35**, [finite-field competitiveness](../MILESTONE-FINITE-FIELD-COMPETITIVENESS.md), closed
  as research delivered with its competitive target missed: close the one-worker gap to grobx on
  prime-field reduced bases by improving the engines themselves, through exact certified zero skipping, carrying signature work into
  conventional F4, and narrower matrix storage. The exact correctness guarantee is unchanged.

### M35 notes

- The development-mode [baseline](../research/m35-baseline.md) puts most of the structured-row
  gap at p ≈ 2³¹, where grobx's 31-bit lane gains and Zeebra does not. The largest residual gap is
  dense MQ.
- The plan was [amended](../MILESTONE-FINITE-FIELD-COMPETITIVENESS.md#21-amendment-1-2026-11-27)
  on that evidence: it adds a lane for 31-bit primes (Mersenne31, BabyBear, KoalaBear) and cheaper
  signature pair bookkeeping, and scores conditional mechanisms on a regime gate and a dispatch
  gate.
- The 31-bit lane ([design note](../research/31-bit-lane.md)) is a 1.3–1.9× one-worker gain on
  Katsura, Eco and Chandrasekhar-H at 2³¹ − 1 and BabyBear
  ([regime read](../../research/1183-m35-lane31/README.md)). It is on by default in the signature
  engine, which `GradedEngine::Adaptive` dispatches to, under a per-batch reuse rule that keeps it
  off the rows it slows. Since M46 it is also on by default on conventional F4's forward pass
  (`F4Lanes::recommended()` sets `prime31_lane` and `prime64_lane`,
  [`m46-r-rules.md`](../research/m46-r-rules.md)); `F4Lanes::baseline()` keeps both off.
- `GradedEngine::Adaptive` still keeps inputs with spread generator degrees on conventional F4
  (`ShippingReason::DegreeSpread`). A narrower refusal was read twice on held-out rows and not
  adopted ([note](../research/degree-spread-dispatch.md), measured at `4ab1027c` against
  `76a024c9`). Dense mixed-degree inputs ran at 0.15× of the default at one worker and 0.34× at 16
  on the signature engine, but 14 short 16-worker cells never reached nine clean pairs, so its
  gate was not shown. The one-worker exception for near-homogeneous inputs (Cyclic) is faster and
  peaks at up to 1.19× the memory, over the 1.15× bound.
- An opt-in Monte Carlo zero-skipping mode for conventional F4 (`f4_monte_carlo`) returns a
  distinct result type that carries its stated error bound, and certification makes its output
  exact ([note](../research/monte-carlo-zero-skipping.md)). It is never a default.
- Making it exact is not cheap. Even batched as F4 matrices, the final check costs 1.2–1.8× the
  whole exact solve on Eco-12, sparse MQ10 and Katsura-11. No batch-level exact check is cheaper
  than reducing the batch, so the exact randomized route is closed where the Hilbert count does
  not apply ([note](../research/randomized-zero-acceptance.md)).
- A [profile of the gap M35 left](../research/m35-gap-profile.md) counts where the work goes: rows
  that reduce to zero take 39–77% of the signature engine's coefficient products on Eco, Katsura
  and Chandrasekhar-H, and Chandrasekhar-H 14 stops in final interreduction on a fixed budget, not
  on scaling.
- A research prototype of FFLAS-style blocked dense elimination on F4's dense residual is in, not
  wired into either engine. Laptop development figures put it only 1.1–1.6× ahead of the lane
  kernel on that residual, so the dense-MQ gap is in how much work there is, not in the arithmetic
  ([note](../research/blocked-dense-elimination.md)).
- The signature engine holds its basis terms as monomial-table ids (`SigF4Options::id_terms`,
  on by default since #1240), which gives bit-identical bases. With the basis returned as a
  `ColumnBasis`, the library's peak is 38–52% lower on twenty development rows and no row is
  slower ([note](../research/m37-id-terms-default.md)).
- A matrix-level comparison against FFLAS-FFPACK, SpaSM, M4RI and FLINT (separate processes,
  verified entry for entry before timing) has a laptop development read: on pinned F4 batches
  Zeebra's elimination is ahead of all four. It is behind on dense small-prime and 64-bit matrices
  and on GF(2) dense, and the general `Matrix` rank and product are 4–23× behind. The pinned read
  waits for the bench host ([note](../research/linear-algebra-comparands.md)).
- A panel of structured rows at BabyBear, KoalaBear, Mersenne31 and Goldilocks has a laptop
  development read against grobx for the grevlex basis, the lex basis and one point. grobx is
  2–9× faster on the grevlex basis at the three 31-bit fields. BN254 and BLS12-381 are capability
  rows: Zeebra completes every grevlex basis there, and grobx cannot run them
  ([note](../research/ao-field-panel.md)).
- Conventional F4 can stop on a limit and resume: `f4_resumable` returns a versioned, checksummed
  checkpoint, and resuming from it returns the same reduced basis as an uninterrupted run. A stop
  between batches resumes on the same trajectory as well
  ([guide](grobner-bases.md#stopping-on-a-limit-and-resuming),
  [note](../research/f4-checkpoint-resume.md)). Periodic crash checkpoints and the signature
  engine come next.

### Benchmark corpus

The [corpus lineage contract](../research/corpus-lineage.md) defines instance provenance and
evaluation splits. Validate a catalog with `python3 tools/corpus_lineage.py validate CATALOG.json`,
or check for leakage with `python3 tools/corpus_lineage.py check CATALOG.json SPLIT.json`. The
[retained-corpus audit](../../research/corpus-lineage/README.md) records known relationships and
unresolved metadata without running solvers. The
[M34 public application panel](../../research/m34-public-corpus/README.md) admits exact
SymbolicData systems and two generated application families (Chandrasekhar H-equation, multisite
phosphorylation) as lineage-checked catalog records, and the
[controlled structural families](../../research/m34-structural-corpus/README.md) add seeded
generators that each vary one structural property.

## Implemented

- [x] Big Integers
- [x] Integer Factoring
- [x] Finite Field Arithmetic for Large Finite Fields
- [x] Univariate and Multivariate Polynomials over Finite Fields
- [x] Linear Algebra over Finite Fields
- [x] Number-Theoretic Transform (FFT over Finite Fields)
- [x] Grobner Bases
- [x] Polynomial System Solving via Grobner Basis Algorithms
- [x] Sparse Linear Algebra over Finite Fields
- [x] F4 Grobner Bases
- [x] Gebauer-Moller and chain criteria, structured elimination, adaptive linear algebra
- [x] Bit-packed GF(2) elimination in F4 behind a density dispatch: 1.5x–3.9x on dense Boolean MQ,
      sparse controls unchanged ([#777](../research/characteristic-two-linear-algebra.md))
- [x] F4 forward elimination on up to 16 worker threads behind a per-batch gate: 3.8x–4.0x
      complete F4 on MQ10, 1.5x–4.3x on held-out Katsura and Cyclic, small systems unchanged and
      bases identical ([#752](../research/parallel-forward.md))
- [x] F4 symbolic preprocessing on up to 16 worker threads, deterministic by a serial canonical
      merge: 0.748x complete F4 on Eco-12 and 0.78–0.82x on MQ11, MQ10 and held-out Katsura-11 at
      16 workers, small systems within 3%, peak RSS within 1.07x, bases identical (measured at
      `ad61fb15`; [#861](../research/m30-parallel-interning.md)). In the M30 final cohort, against
      the M30 freeze run interleaved: 0.767x on Eco-12, 0.81x on MQ11 and MQ10, 0.78–0.81x on the
      held-out Katsura-11 rows, one worker 0.975–1.000x, identical algebra and bases (measured at
      `e4826153`; [M30 report](../MILESTONE-SIGNATURE-SYMBOLIC-F4.md) §15)
- [x] A research-only signature F4 (`research-sigf4`, a separate engine for graded orders): sound
      criteria cut coefficient work 9.7x on Eco-12, 11.7x on MQ11 and 22.8x on Katsura-11 against
      shipping F4, with identical bases. It is not faster in wall time on Eco-12 at 16 workers and
      does not ship ([#857](../research/m30-sigf4-prototype.md); M30 report §15.4)
- [x] Opt-in signature F4, `grobner::f4_signature`, with a pre-solve dispatch to the shipping F4
      for small inputs and spread degrees: 0.712x complete wall on Eco-12 and 0.44x on Katsura-11 and
      MQ11 against shipping F4 at 16 workers, controls within 1.05x at 1 and 16 workers, peak RSS
      within 1.02x, bases identical and certified; MQ10 is 1.6–1.75x slower through it (measured at
      `5bd0db63`; [#905](../research/m31-sigf4-dispatch.md)). Shipping F4 stays the default. In the
      M31 final cohort, beside the M31 freeze: 0.737x on Eco-12, 0.45x on Katsura-11 and MQ11,
      0.68x of grobx's raw randomized one-worker wall on MQ11 and parity with it on Eco-12, identical
      certified bases (measured at `8715c8ed`; [M31 report](../MILESTONE-COMPETITIVE-SIGNATURE-F4.md)
      §15)
- [x] A worker-aware dispatch for `f4_signature` (M32): MQ10 goes to the shipping F4 from four
      workers (0.58–0.63x of M31's path at 16 workers), every signature-routed row stays level with
      M31, and `F4Reduction::graded_engine` routes the ordinary interface through it, opt-in. The
      parallel symbolic stage did not pass its gate, so Eco-12 is unchanged at 0.732x shipping F4.
      Graded-lex is unqualified (#961), the one-worker live budget is uncharged (#962), and the
      crossover band misroutes two held-out rows (#978). Shipping F4 stays the default (#937;
      measured at `9c24a24f`; [M32 report](../MILESTONE-ADAPTIVE-F4.md) §15)
- [x] FGLM monomial-order conversion and fallible zero-dimensional solving
- [x] Differential testing of the zero-dimensional pipeline against Singular
- [x] That oracle over an extension field: a differential case names a field rather than a
      characteristic, and the irreducible polynomial the two sides reduce by is asserted to agree
      rather than conventionally shared
- [x] Batched border reduction and adaptive operator storage: 14x on katsura-7's conversion
- [x] 254- and 255-bit prime fields, with F4, FGLM and solving over them end to end
- [x] Two-adic roots of unity without factoring `q - 1`, so the NTT runs over the wide fields
- [x] Batch inversion by Montgomery's trick: the inverse NTT now costs what the forward one does
- [x] Graeffe-transform root finding: one root at degree `3^13` over KoalaBear in 3.1 s, against an
      extrapolated 57 hours for the quadratic finder
- [x] Lenstra's elliptic curve method, with an explicit effort budget that can report the cofactors
      it could not split
- [x] The bivariate resultant's Sylvester determinants in parallel: 92–95% efficiency out to 32
      cores, with the resultant byte-identical at every worker count and the concurrency recorded in
      every `Environment`
- [x] The whole solving pipeline in characteristic two, over GF(2) and GF(2^8), and field equations
      `x^q - x` that make a quotient dimension count base-field points
- [x] Text input and exhaustive enumeration over an extension field, on a settled split between the
      integer embedding `FiniteField::new` and the element index `KnownOrder::element_at`
- [x] A contract for driving external Gröbner engines as subprocesses, which separates "this tool
      cannot represent the input" from "this tool was slower", and refuses to quote a ratio against
      a comparand that could not accept the problem
- [x] Multivariate multiplication that collects as it multiplies, so the live set is bounded by the
      product's size and not by the term-product count: the six-round symbolic build from 57.0 GB
      peak resident to 0.32 GB, 179x, for byte-identical output
- [x] Dense bivariate products by Kronecker substitution through the NTT, `multiply_bivariate`:
      99x the dense triangle on a degree-243 cube, and a degree-729 cube in 0.65 s
- [x] That dense accumulator generalized past two variables, which turned out to pay: 1.3x–5.4x
      over the hashing route at three, four and five variables and 8.4x on a trivariate pair dense
      in two variables and linear in the third, with the box-versus-simplex crossover measured
      rather than argued — and one shape where generalizing the layout *loses*, found the same way
- [x] Multivariate `Add`, `Sub` and `scale` collecting into an operand's own map, so a sum that
      cancels to one term out of 11 476 a side allocates nothing at all where materializing held
      594 KB, and an owned accumulator grows in place
- [x] A cross-library corpus whose ideal equivalence is checked before any timing is published —
      Katsura, Cyclic, random MQ and planted MQ, extensible by a caller's own rungs — with the Katsura indexing and affine-versus-homogenized Cyclic conventions
      resolved against msolve's own distributed input files — now at **two** reference
      characteristics, `2^31 − 1` and `GF(32003)`, each rung frozen at each, because a rung at
      another prime is another ideal and not the same one under a parameter
- [x] The ladder to `katsura-11` and `cyclic-10`, with the quotient dimension **asserted** per rung
      against the published record rather than merely reported: `2^(N−1)` exact at eight consecutive
      Katsura rungs, 70/156/**924** for Cyclic against Björck–Fröberg and Backelin–Fröberg, and the
      cyclic dimension class from Backelin's squarefree criterion — and a **measured ceiling** at
      `cyclic-9`, set by the F4 basis crossing its live-entry budget, which is a bound that crosses
      at the same counter on any machine rather than a wall clock
- [x] Symbolic preprocessing's monomial queue deduplicated on push rather than on pop:
      `fukuoka-mq-III-n20-seed0`'s peak RSS 9.1x lower and its runtime 10% shorter, with the
      symbolic closure checked unchanged batch by batch rather than inferred from the basis
- [x] A published 2 400x conversion gap on a cipher-derived system attributed by measuring the same
      system at three characteristics: this crate's conversion/basis ratio is flat to 12% across a 47-bit range of
      primes where the reference's moves 7.3x, so the gap is the reference's field arithmetic — and
      msolve on this machine is 35x faster than either
- [x] The Sylvester determinant's cost law measured over five matrix orders instead of two: cubic to
      within the measurement above L2 — `2.9953 ± 0.0285`, worst residual 3.7% — and no cache
      cliff, since order 4 374's 153 MB matrix exceeds L3 and still fits the law. The budget guard
      takes the larger of the fitted and cubic laws, because a model that under-predicts authorizes
      a run nobody costed
- [x] Two measured same-machine losses in different subsystems, which is what the comparison was
      for: order conversion ~30x behind msolve, and the basis stage 4.11x behind Singular on random
      MQ — the corpus family closest in shape to a cryptanalytic system
- [x] A competitive board that refuses a ratio against a comparand's own startup floor, measured at
      35.91 ms for Singular, 10.29 ms for msolve and 10.36 ms for Sagebrush from the board's own
      rows — and that states its own roster and counts what its gates excluded, so a run that
      silently lost an engine cannot read as a run that never had it. Each ratio also carries the
      corpus's own **provenance** verdict: a problem with no recorded ideal equivalence is refused
      in the cell rather than omitted, and a ratio resting on a single external engine renders
      `NOT CORROBORATED` beside it (#518)
- [x] The board populated to **five libraries**: 180 measured records over the whole corpus ladder
      x both tasks x Zeebra, Singular 4.4.1, msolve 0.11.0, Groebner.jl 0.10.11 and Sagebrush, one
      row per process under the benchmark lock, all four externals agreeing term-for-term before any
      timing was taken. Of 116 pairs, 89 are disqualified by a startup floor and 19 are ones a
      conclusion may rest on: **13 losses, 1 win**. On random MQ at 10 variables this crate is the
      **slowest of the five** — 348x behind Groebner.jl, 119x behind msolve, 87x behind Sagebrush,
      4.1x behind Singular, every engine agreeing on the answer. And the classical families turn out
      to decide something after all: 15.9x behind Groebner.jl on katsura-7 and 6.2x on cyclic-6,
      where against Singular alone they could decide nothing because Singular was starting up
      through all of it
- [x] Multivariate composition: `x_i -> g_i(x_i)` for univariate `g_i`, and the general form that
      substitutes a polynomial in all `N` variables for each one — so a permutation round can be
      written the way it is defined, with the substituted powers memoized and formed by repeated
      squaring
- [x] Multivariate GCD by recursive primitive PRS, with content, primitive part, the formal partial
      derivative and squarefree decomposition on top of it — the GCD's defining property checked by
      exhaustive enumeration over a small ring rather than against a reference implementation
- [x] Squarefree decomposition in characteristic `p`, where the derivative is blind to every
      multiplicity `p` divides: the invisible part is a `p`-th power, so its root is taken exactly
      and recursed on, and the zero polynomial is the only refusal left
- [x] Collins' subresultant PRS beside the primitive one, which becomes the reference: one exact
      division per Euclidean step rather than a recursive content GCD, with the two routes asserted
      equal exhaustively and the saving stated as an operation count rather than a timing
- [x] Reed-Solomon codes over an FFT domain: encoding, erasure recovery, and a Euclidean
      decoder that verifies its correction rather than returning the nearest codeword
- [x] General-purpose system transforms — affine elimination, specialization with slice solving
      that keeps a slice's emptiness apart from the system's, and reversible variable reordering —
      and generic experiment records, under `grobner::transform` and `grobner::record`

The cryptanalysis research that used to live in `grobner::research` — cipher models, CICO
formulations, a challenge registry and scoreboard, attack cost models — left the crate in #668.
Its entries above are removed; the history is in git at `9532a9a2`.
