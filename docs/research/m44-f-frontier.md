# M44 F: the matched four-hour frontier on Poseidon2 R_P = 4 and bilinear 9×9 (#2159, #2138)

**Verdict:** reference: no completion on either primary row, and no matched frontier lead; #2138's cells give grobx four of five missing outcomes (one time stop).
At 32 workers under the selected tier (4 h, 256 GiB), **every applicable solver stops on time on both
primary rows. No solver completes either one, so neither row shows a lead.**
- Goldilocks Poseidon2 R_P = 4: Zeebra and grobx stop on time. msolve does not support the field.
- BabyBear bilinear 9×9: Zeebra and grobx stop on time. msolve's M43 F time stop is reused.

- #2138's comparand cells (§4): grobx completes AIR heights 3 and 4 at 16 workers (22.8 s, 39.5 s) and
  MQ-16 Goldilocks at 16 (10,971 s). It stops on time on Feistel-MiMC r10 by the lex route at 8, a row
  Zeebra completed in 69.2 s at 32 in M43 F. The worker counts differ, so this is not a matched lead.
  Bilinear 8×8 Goldilocks was not run: c1 reached its declared aggregate cap first.

No attempt hit the memory ceiling. Every attempt is single, and no time below is a speed claim.
**Status:** M44 package F, staged 2026-12-18. f1 and f2 ran 2026-12-18 11:25–19:11 UTC, z ran
2026-12-18 19:28 to 2026-12-19 03:13 UTC, and c1 and its re-run ran 2026-12-22/23. Every attempt is
clean.
**Measured at:** Zeebra `2d4da7d0847b4de78a8737c92c339313d18e1947` (`main` after #2250, the final
integrated tree), `m34_matrix` SHA-256 `1feea6cc…`, `--release` (thin LTO, 16 codegen units),
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, empty target directory, rustc 1.99.1. The comparand runner is
Z0's `comparand_arm` (`9b61b171`, `58ac8f09…`). grobx 0.202.1 `0ac297af` runs through driver
`9d23bd71…`, and msolve 0.11.0 is `557470de…`.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB). All jobs
are `tools/bench-job` publication jobs on CPUs 8–39 (CCDs 1–4), attended.
**Records:** [`research/2159-frontier/`](../../research/2159-frontier/README.md). Journals are under
`/buildcache/bench-jobs/{ca82d380e338,04f474ad5a78,a16c94bf827f,723e15cc1b54,5bb942ea26ca}/`.
**Issue:** #2159, #2138. Plan: [`MILESTONE-FOUR-HOUR-BARRIER.md`](../MILESTONE-FOUR-HOUR-BARRIER.md) §3 F.

## 1. Declared before any attempt

- **Rows.** These are M43 F's records, re-checked against `research/1442-campaign/manifest.json`'s
  frozen identity: `poseidon2-rf2-rp4-s0@goldilocks` and `bilinear-9x9-s1@babybear`.
- **Arms.** Each solver has one 32-worker arm per row at the selected tier: solver wall 13,920 s
  inside a 14,400 s job wall, and a 256 GiB ceiling.
  - Zeebra runs `m34_matrix --task gb --engine adaptive --stages --heartbeat --memory-ceiling`.
    9×9 adds `--ranked-cascade --band-width 8`: the switch from #2137 and the width #2250 read as
    0.950× on bilinear 8×8 BabyBear. Both stay opt-in, so R_P = 4 runs the default route.
  - grobx runs `mode: raw` with `exact_reduction: true`.
  - msolve runs `-g 2 -l 2` (#1593).
- **Reuse.** msolve 9×9 at 32 is M43 F's attempt `f566f7279ce1`, by owner decision on #2159. It has
  the same msolve binary, tier, worker count and CPU mask; only the runner differs (`b49e7e85`).
  No other attempt is reused.
- **Budget.** See #2159's ledger: f1 4.02 h, f2 4.18 h, z 8.03 h, and c1 8.53 h worst case.

## 2. Outcomes

Clocks: Zeebra's call wall (`main_ns`), and for a comparand its process wall, since a comparand
that times out reports no solve clock. Peaks are the solver process's own.

| Row | Solver | Outcome | Clock | Peak | Last completed | Stop |
|---|---|---|--:|--:|---|---|
| R_P = 4, Goldilocks | Zeebra | time stop | 13,930 s | 37.8 GiB | 29 batches, 2,583 elements, largest matrix 243,285 rows; batch 30 open 1,757 s | `TimeBudgetExceeded`, harness |
| | grobx @32 | time stop | 13,922 s | 20.4 GiB | not reported by the driver | supervisor at the wall |
| | msolve | unsupported | – | – | – | `characteristic<2147483648` (typed refusal, nothing spawned) |
| 9×9, BabyBear | Zeebra (ranked, band 8) | time stop | 13,930 s | 127.6 GiB | 9 batches to degree 9, 46,997 elements; degree 10 eliminated, its bookkeeping open 1,027 s; 138 M pairs pending | `TimeBudgetExceeded`, harness |
| | grobx @32 | time stop | 13,923 s | 35.7 GiB | not reported by the driver | supervisor at the wall |
| | msolve @32 (M43 F, reused) | time stop | the wall | 131.1 GiB | – | wall |

- **No resource failure.** Every stop is a time stop, and the largest peak is 131.1 GiB of 256.
- **No verification is possible:** no attempt returned a basis, so no digest exists.
- **R_P = 4, Zeebra:** elimination is 12,118 s of the 13,920 s, and batch 30 is open at the stop. This
  is M43 F's stop again, at the same batch count, element count and largest matrix (M43 F:
  `m43-f-frontier.md` §2.1).

## 3. The ranked cascade was live in the 9×9 Zeebra arm

The 9×9 stop's counts (9 batches, 46,997 elements, 138,186,012 pending pairs) equal M43 F's
switch-off stop. That looked like a dead flag, so it was checked in development mode on CPUs 40–63,
with no reservation. These are development figures.

- **BabyBear 4×12, 16 workers.**
  - On `2d4da7d0` (`1feea6cc…`), `--ranked-cascade` with or without `--band-width 8` takes 17.7 s
    with 6,532 band rows. Without the switch, or with `--no-ranked-cascade`, it takes 24.0 s with
    20,187 band rows.
  - #2137's binary (`7e10f19d`, `1ce0fd33…`) with the switch reads 17.5 s and 6,532 band rows.
  - All five runs return the same digest, `4067d57a…`. The switch takes effect on both binaries.
- **BabyBear 9×9, 24 workers, 1,200 s, `--ranked-cascade`.** Both binaries publish their ninth
  batch at 855–867 s and stop in the degree-10 elimination with identical counts (9 batches,
  46,997 elements, 138,186,012 pending). Those counts are simply the state after degree 9, whatever
  the route. M43 F reached it at 4,459 s, and the cascade at about 860 s.

**The attempt is a valid ranked-cascade outcome.** It spent about 12,150 s in the degree-10
elimination. #2137 spent 11,217 s there with four-row bands and an older tree, so this is about
8% slower, from one attempt each, not a comparison. The batch's bookkeeping was then open for
1,027 s when the 13,920 s solver wall fell. #2137 finished degree 10 at about 14,204 s, under its
longer 14,340 s solver wall. Neither reached degree 11, which #2137 §8.3 puts at 13–16 h. No bug
was filed: nothing between `7e10f19d` and `2d4da7d0` disables the switch.

## 4. #2138's cells

Jobs `723e15cc1b54` (c1, run 2026-12-22 to 2026-12-23) and `5bb942ea26ca` (the AIR height-3 re-run, §5). grobx 0.202.1 at the selected tier,
one attempt each. Zeebra's column is M43 F's (`b49e7e85`, 32 workers, one attempt), quoted from #2138
for context only: the worker counts differ, so no row is a matched comparison.

| Row | grobx workers | grobx outcome | Process wall | Solver peak | Zeebra (M43 F, @32) |
|---|--:|---|--:|--:|---|
| `poseidon2-air-chain-3@babybear` | 16 | completed (`5bb942ea26ca:0:0`) | 22.8 s | 24.0 GiB | completed, 23.5 s |
| `poseidon2-air-chain-4@babybear` | 16 | completed (`723e15cc1b54:1:0`) | 39.5 s | 42.0 GiB | completed, 54.1 s |
| `feistel-mimc-r10@w59` (lex) | 8 | **time stop** (`723e15cc1b54:2:0`), killed at the job wall, no reply | 14,341 s | 12.1 GiB | completed, 69.2 s |
| `mq-full-16-s0@goldilocks` | 16 | completed (`723e15cc1b54:3:0`) | 10,971 s | 128.9 GiB | completed, 2,168.3 s |
| `bilinear-8x8-s1@goldilocks` | 16 | **not run**: c1 stopped at its declared aggregate cap (30,720 s) | – | – | completed, 4,929.0 s |

- **Verification.** grobx's completed attempts each report one basis digest (AIR 3 `3c98edf3…`, AIR 4
  `c6e78a0f…`, MQ-16 `a4916110…`). They are single attempts and are not cross-checked against Zeebra's
  bases here, so they count as reach, not as verified agreement.
- **Feistel-MiMC r10.** This is the only row where Zeebra completes and grobx does not, but grobx
  ran on 8 workers and Zeebra on 32. msolve was not entered, since `comparand_arm` reads `T-GB` rows
  only. It is therefore not the plan's *matched competitive frontier lead* (§4: matched worker
  counts), and only one family has it.
- **Still missing:** grobx on bilinear 8×8 Goldilocks, and MQ-16 at 2³¹ − 1 (`c2`, unfunded). Both stay
  on #2138.

## 5. Deviations

- The AIR driver `2258840b…` was deleted by the nightly buildcache sweep on 2026-12-18, before c1
  ran, so c1 (`e40b83147f9e`) was cancelled. A rebuild by #2151's recipe (a `git archive` of
  `bffdecae`'s `tools/external/grobx-driver`, `RUSTFLAGS='-C target-cpu=x86-64-v3'`,
  `CARGO_INCREMENTAL=0`, an empty target directory, toolchain 1.99.1) **reproduces SHA-256
  `2258840b…` byte for byte**, with build stamp `c87f85a92818…`. It is kept at
  `/buildcache/cargo-target/zeebra-2151-driver/comparands/grobx-driver` under a `.sweep-keep`
  marker. c1 was resubmitted as `723e15cc1b54` with the same cells.
- Between the 2026-12-21 and 2026-12-22 sweeps everything under `/buildcache/cargo-target` was
  deleted, `.sweep-keep` directories included (the sweeper's journal shows them pinned, so it was not
  the sweeper). c1's first attempt (AIR height 3) then failed in 21 s on the missing driver. The job was
  cancelled, the driver rebuilt again by the same recipe (SHA-256 `2258840b…` again), the grobx driver
  `9d23bd71…`, Z0's `comparand_arm` `58ac8f09…` and c1's inputs restored from the job's own `bin/` and
  `inputs/` copies (each SHA-checked), and c1 resumed. A failed attempt is not re-run on resume, so
  AIR height 3 ran as its own one-cell job, `5bb942ea26ca`, with the same arm.
- c1 stopped at its aggregate cap before bilinear 8×8 Goldilocks (§4). It was not resubmitted:
  F's budget was spent.
