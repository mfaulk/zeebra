# M46 I: the integration read on the final tree, session 1 (#2460)

**Verdict:** pending: provisional, one scored session of two, so no 32-worker cell ranks yet. On the no-flag final tree against Z0, session 1 reads held-out bilinear 4×12 at **0.871** [0.869, 0.874] at 32 workers on nine pairs, which misses the 0.80 of *Successful*; bilinear 8×8 at BabyBear at **0.578** [0.574, 0.583] on five pairs, inside both the 0.80 and the 0.67 bars; and bilinear 8×8 at Goldilocks at **0.428** [0.426, 0.429] on five pairs, inside 0.67. The AIR chain's basis at 8 workers is 2.02, 2.28, 2.22 and 2.42 times faster at heights 1–4 with the digests unchanged, which meets *Successful*'s 2× at heights 1 and 2 and misses *Strong*'s 4×; it is still behind msolve as it ships at heights 1 and 2 (1.66 and 1.15) and ahead at 3 and 4 (0.75 and 0.67). Two gates of plan §4 are not clean: the four AIR rows peak at 1.11–1.17 of Z0, over the 1.10 bound (#2555, the team setup of #2475), and one guard cell of 72 has its median over 1.02, Katsura-12 at BabyBear at 8 workers, 1.021 [1.014, 1.028] on nine pairs. #2339 is decided: #2517 is merged after a publication read put both Katsura rows inside 1.02. On this session M46 stands at Minimum.
**Status:** M46 package I, stage 1 of 2. Jobs declared in `research/2460-integration/plan.py`, `research/2457-second-lane/scored.py` and `research/1916-wide-ring/pinned_manifest.py` and pushed before their attempts; session 1 read 2026-12-27 20:24Z to 2026-12-28 06:51Z (local 2026-12-27 15:24 to 2026-12-28 01:51; the Goldilocks job alone ran past local midnight). Session 2 is staged (§8).
**Measured at:** the final tree `7dcccdebefd01479da403b18bd819ea952634f3f` (`main` at #2517's merge), `m34_matrix` SHA-256 `ea81fd7931e8f0c6621ae55f611820ddc7c6ab1c67509f6aa540fb013e4f59b7`, a `--release` build from a `git archive` of the commit into an empty target directory (`research/2457-second-lane/build.sh`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`), with no flag; beside Z0 `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`, SHA-256 `13aef68b…441b`) from the pinned store, not rebuilt. §2 alone: `main` at `fe51d5a6e842d8e9964ea7961971e5c0b70b070b` (`a9e8bfcd…d05a`) against #2517 rebased onto it, `5f9153d3c637d78a3f8d17b87221c0aa27d72e7c` (`0d444896…fe34`). §7 alone, development mode: `32726d7c88909bf8efa917edfe30b9d8bbdeb090` (#2280's commits on the final tree, `--features research-band-trace`, `f50dadbb…c330`). grobx 0.202.2 `4062aef6` (scored driver `eba286ec…456d`) and msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`) as it ships, through `comparand_arm` `7256d4c4…548e` (`559a2b7f`), in §4 only.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, SMT siblings idle), `tools/bench-job` publication mode, unattended under the `zeebra-bench-drain` unit, arms rotated one place a repetition, no retries. No attempt of any job had a compiler on the machine.
**Records:** [`research/2460-integration/`](../../research/2460-integration/README.md); every figure of §2–§6 is in its generated [`tables.md`](../../research/2460-integration/tables.md).
**Issue:** #2460, with the scored read of #2457 and the pinned read #1916 owed; tracker #2461. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §4 and §5.

## 1. Declared before any attempt

- **The final tree** is `main` as it stood when #2339 was decided, one commit: `7dcccdeb`. It holds C's second lane (#2518), W's six wide-ring builds (#1916), R's rule flips (#2525) and the point probe on the team (#2517). `main` is not followed past it.
- **Arms.** `z0` and `final`, neither with a flag, in one job, rotated, so a repetition is a pair. A cell's figure is the median of the paired `call_ns` ratio `final` ÷ `z0` with its 95% bootstrap interval; below 1 the final tree is faster.
- **Gates** (plan §4): no guard above 1.02 of Z0 (*over* is a median above it, **fail** an interval wholly above it); median paired peak ratio at most 1.10 and no pair above 1.25; one basis digest a row; nine clean pairs for a speed claim on a held-out row, five on a row whose pair costs more than 20 minutes if every pair is on one side of the bar. T32 ÷ T8 is reported and scores nothing.
- **A 32-worker cell ranks from two sessions on different days** (protocol §7.5). This note is session 1.
- **A cell holding a flagged attempt is read once more**, and a guard cell above 1.015 on three pairs is read to nine, as M45's integration read did.

## 2. #2339: the point probe on the team is merged

Draft #2517 read 3.3–3.6× on the AIR chain's point and 0.961 and 0.940 on two Katsura rows in a development A/B beside other sessions. The same rows as a publication job, two independently built binaries, 8 workers, the point task, change ÷ `main`:

| Row | Pairs | `main` (ms) | with #2517 (ms) | Ratio [95%] | Peak ratio, median |
|---|--:|--:|--:|--:|--:|
| `babybear/katsura-12` | 9 | 1,529 | 1,536 | 1.004 [1.000, 1.006] | 0.997 |
| `m31/katsura-7` | 54 | 5 | 5 | 0.994 [0.989, 0.999] | 0.999 |
| `babybear/poseidon2-air-chain-1` | 9 | 59 | 17 | 0.289 [0.279, 0.292] | 1.001 |
| `babybear/poseidon2-air-chain-2` | 9 | 173 | 48 | 0.280 [0.278, 0.281] | 1.001 |

- Both Katsura rows are inside 1.02 with their whole interval, so the development read's losses were not the change. One point a row.
- Katsura-7 is a 5 ms call. Its first nine pairs read 0.987 [0.910, 1.052]; 45 more pairs of that row alone were declared and read before the decision (`probe-k7`).
- #2517 was merged as `7dcccdeb` with CI green on the rebased branch. The AIR point is 3.46 and 3.57 times faster than `main` before it.

## 3. The scored cells of C, session 1

| Cell | Workers | Pairs | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Pairs' range | T32 ÷ T8, Z0 / final | Peak ratio, median / worst | Bar |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| held-out bilinear 4×12 s8014, BabyBear | 8 | 9 | 16.955 | 16.071 | 0.947 [0.945, 0.951] | 0.942–0.952 | | 1.001 / 1.004 | none |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 9 | 11.476 | 9.998 | **0.871** [0.869, 0.874] | 0.861–0.878 | 0.677 / 0.624 | 0.987 / 1.022 | 0.80: **missed** |
| bilinear 8×8 s1, BabyBear | 32 | 5 | 812.97 | 469.54 | **0.578** [0.574, 0.583] | 0.574–0.583 | | 1.000 / 1.006 | 0.80 and 0.67: inside, session 1 |
| bilinear 8×8 s1, Goldilocks | 32 | 5 | 2,676.6 | 1,144.8 | **0.428** [0.426, 0.429] | 0.426–0.429 | | 1.041 / 1.104 | 0.67: inside, session 1 |

- **4×12 misses.** Every one of nine pairs is between 0.861 and 0.878. The second lane's development read was 0.904 of `main` on this row; the call is 10.0 s where the bar is 9.19 s.
- **8×8 at BabyBear is inside both bars on all five pairs**, 813 s to 470 s, with one digest and the same peak (28.07 and 27.85 GiB).
- **T32 ÷ T8** on the held-out row is 0.624 [0.620, 0.626] on the final tree and 0.677 [0.676, 0.680] on Z0.
- **8×8 at Goldilocks is inside 0.67 on all five pairs**, 2,677 s to 1,145 s, a larger gain than at BabyBear, with the digest M45 recorded for Zeebra and grobx (`91fbdf8d…`). Its peak is 32.5 GiB on Z0 and 34.4 GiB on the final tree: median ratio 1.041, worst pair 1.104, inside both bounds.
- No attempt of these jobs was flagged.

## 4. The AIR chain's basis at 8 workers

Nine pairs a row against Z0 (`pinned_manifest.py`, job `6b451a564ab1`):

| Height | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Pairs' range | Times faster | Peak, Z0 / final (GiB) | Peak ratio, median / worst | One digest |
|---|--:|--:|--:|--:|--:|--:|--:|---|
| 1 | 0.604 | 0.299 | 0.494 [0.489, 0.498] | 0.488–0.499 | 2.02 | 2.31 / 2.59 | **1.121** / 1.122 | yes |
| 2 | 2.589 | 1.134 | 0.439 [0.436, 0.443] | 0.436–0.444 | 2.28 | 8.39 / 9.35 | **1.114** / 1.114 | yes |
| 3 | 5.188 | 2.332 | 0.450 [0.445, 0.451] | 0.443–0.453 | 2.22 | 14.68 / 17.26 | **1.174** / 1.176 | yes |
| 4 | 11.199 | 4.634 | 0.414 [0.412, 0.418] | 0.412–0.420 | 2.42 | 31.75 / 35.21 | **1.107** / 1.109 | yes |

- **The 2× of *Successful* holds at heights 1 and 2 on the clock**, height 1 by a little: its slowest pair is 0.499. The 4× of *Strong* is missed at every height.
- **The peak gate is missed on all four rows**, 1.107–1.174 against 1.10. The journals of #1916's two development jobs carry the solver's peak for every step: each step before the setup on the caller's team (#2475) has Z0's peak to the digit and each step from it on has the higher one (+0.28, +0.98, +2.55 and +3.45 GiB). The builds note reported no memory. Filed as #2555.

Three pairs a row beside the comparands (job `f48fb643767c`); below 1 Zeebra is faster:

| Height | Final (s) | grobx (s) | Final ÷ grobx [95%] | msolve (s) | Final ÷ msolve [95%] | Standing against msolve |
|---|--:|--:|--:|--:|--:|---|
| 1 | 0.300 | 0.109 | 2.718 [2.710, 2.771] | 0.180 | 1.664 [1.640, 1.667] | behind |
| 2 | 1.133 | 0.301 | 3.754 [3.723, 3.765] | 0.990 | 1.145 [1.116, 1.145] | behind |
| 3 | 2.306 | 0.587 | 3.931 [3.899, 3.932] | 3.070 | 0.750 [0.749, 0.752] | ahead |
| 4 | 4.615 | 1.025 | 4.495 [4.466, 4.522] | 6.920 | 0.668 [0.667, 0.670] | ahead |

- **Against msolve as it ships the chain is behind at heights 1 and 2 and ahead at 3 and 4**; M45 was behind at all four (3.4, 2.6, 1.7 and 1.6). Against grobx it is 2.7–4.5 times behind, from 5.6–10.9.
- Zeebra's digest is grobx's at every height, and msolve's basis has Zeebra's size (314, 612, 910, 1,208). The comparands peak at 0.06–0.26 GiB (grobx) and 0.20–3.81 GiB (msolve) where Zeebra holds 2.6–35.2 GiB.
- These are 8-worker cells from one job, so protocol §7.5's second session does not apply to them.

## 5. Guards

M40's 24 rows at 1, 8 and 32 workers, three pairs a cell (`guards`), then one re-read of the five cells with a flagged attempt (`guards-reread`, three more pairs) and six more pairs of the four cells above 1.015 (`guards-near`). 510 attempts, 498 timed.

| Workers | Cells | Lowest | Median | Highest | Over 1.02 |
|--:|--:|--:|--:|--:|--:|
| 1 | 24 | 0.888 | 1.000 | 1.011 | 0 |
| 8 | 24 | 0.934 | 1.000 | 1.021 | 1 |
| 32 | 24 | 0.992 | 0.999 | 1.015 | 0 |

- **One cell is over: `katsura-12@babybear` at 8 workers, 1.021 [1.014, 1.028] on nine pairs** (0.361 s to 0.368 s, worst pair 1.031). Its interval reaches below 1.02, so it is *over* and not a **fail** by the gate's wording; the same row reads 1.010 at one worker and 0.996 at 32. It read 1.010 on M45's release candidate and 1.021 [1.016, 1.026] on this read's first three pairs. It is not bisected here.
- The other three re-read cells settled under the bar: `w59/mq-full-12-s0` at 32, 1.015 [0.989, 1.034]; `katsura-13@babybear` at one worker, 1.011 [1.007, 1.023]; `eco-13@babybear` at 32, 1.009 [0.994, 1.016].
- **Peaks.** Worst median peak ratio 1.073. One pair is above 1.25: an `eco-13@babybear` attempt of the final tree at 32 workers peaks at 427 MiB where its other eight peak at 297–306 MiB, with the same `peak_live_entries` (4,691,260) and a normal clock. That is the executable's text mapped in 2 MiB pages, which [`m46-r-rules.md`](m46-r-rules.md) §2 measured at about one process in 500 in every arm (#2470); the cell's median is 1.004.
- **Digests.** One basis digest a row across both arms and every clean attempt, 24 rows.
- **Flags.** 12 of 510 attempts (2.4%): ten on a bench clock 3.3–4.2% off the session median and two on a busy SMT sibling, all but two at 32 workers. Every cell holds at least three clean pairs.

## 6. Tier clauses after session 1

| Clause | Bar | Session 1 | Standing |
|---|---|---|---|
| *Successful*: held-out 4×12 at 32 workers | ≤ 0.80, nine pairs | 0.871 [0.869, 0.874] | **missed** |
| *Successful*: 8×8 at BabyBear at 32 workers | ≤ 0.80, five pairs | 0.578 [0.574, 0.583] | inside; ranks after session 2 |
| *Successful*: AIR heights 1 and 2 at 8 workers | ≥ 2×, digests unchanged | 2.02× and 2.28× | met on the clock; peak gate missed (#2555) |
| *Strong*: 8×8 at both fields | ≤ 0.67 | BabyBear 0.578; Goldilocks 0.428 | inside at both; ranks after session 2 |
| *Strong*: AIR heights 1–4, and not behind msolve | ≥ 4× | 2.02–2.42×; behind at heights 1 and 2 | **missed** |
| *Strong*: three switches leave R as rule-gated defaults | ≥ 3 | five behind a rule ([`m46-r-rules.md`](m46-r-rules.md) §7), not re-read here | met by R's read |

*Successful* is missed on its first clause whatever session 2 reads, so M46 stands at Minimum.

## 7. K's blocked sweep on the second lane

Plan §3 C asks for one pair of K's blocked two-pass sweep ([`m45-k-band-kernel.md`](m45-k-band-kernel.md) §7) on the new scheduler: K attributed its live 0.988 to starved cascade workers, and that was an inference. Branch `research/2457-k-reread` rebased onto the final tree without a conflict and compiled. One development pair on bilinear 8×8 at BabyBear, 32 workers on CPUs 8–39 with CCDs 1–4 reserved, between the publication jobs, one binary, the blocked arm under `ZEEBRA_BAND_BLOCK=d65536`:

| Arm | Call (s) | CPU (s) | Peak RSS (GiB) | Basis digest |
|---|--:|--:|--:|---|
| shipped | 460.79 | 12,397 | 27.84 | `b7363eee…` |
| blocked, dense pivots only | 464.23 | 12,499 | 27.80 | `b7363eee…` |
| shipped ÷ blocked | **0.993** | | | equal |

- **The blocked sweep still gains nothing on the call**, 0.993 on one pair against M45's 0.988, with the scored job's digest. Read nothing from the 0.7% either way.
- **The attribution is not confirmed, and this pair cannot refute it either.** The second lane took the call from 813 s to 470 s and its CPU from 23,738 s to 12,397 s, but it also removed the ranked band sweep (#2518), so a ranked pass no longer sweeps bands and the blocked sweep acts in phase A only, where K's replay read about 1.0×. The cascade K's 2.45× was measured on is no longer a band sweep.
- No kernel lands, as in M45. The instrument stays on its branch; nothing of it is on `main`.

## 8. Session 2, staged

Not submitted. The manifests are in `research/2460-integration/jobs/` and name the same binaries by hash; each may be submitted only on a local calendar day after its session-1 job ran.

| Job | Manifest | Pairs | Estimate (h) |
|---|---|--:|--:|
| held-out 4×12 at 8 and 32 | `scored-h412-s2.json` | 9 | 0.15 |
| 8×8 at BabyBear at 32 | `scored-b8bb-s2.json` | 5 | 1.85 |
| 8×8 at Goldilocks at 32 | `scored-b8gl-s2.json` | 3 | 3.25 |
| the 24 guards at 32 | `guards-s2.json` | 3 | 0.25 |

The AIR cells are 8-worker cells and are not repeated.

## 9. Hours

Child wall of this stage, publication mode but for K:

| Job | Id | Attempts | Timed | Child wall (s) | Hours |
|---|---|--:|--:|--:|--:|
| `probe`, `probe-k7` | `6dcc121fcc26`, `2f75a0aaede6` | 162 | 162 | 227 | 0.06 |
| `guards` | `a0a76abae7b4` | 432 | 425 | 2,574 | 0.71 |
| `scored-h412-s1` | `d27d12cb90ad` | 36 | 36 | 527 | 0.15 |
| `air` | `6b451a564ab1` | 72 | 72 | 1,273 | 0.35 |
| `air-comparands` | `f48fb643767c` | 36 | 36 | 698 | 0.19 |
| `scored-b8bb-s1` | `71b4796bba79` | 10 | 10 | 6,651 | 1.85 |
| `guards-reread`, `guards-near` | `c319bae5e3f2`, `d5d74115efc0` | 78 | 73 | 333 | 0.09 |
| K's re-read, development mode | – | 2 | 2 | 971 | 0.27 |
| `scored-b8gl-s1` | `3c0e7bc6fa35` | 10 | 10 | 19,369 | 5.38 |
| **Stage 1** | | 838 | 826 | **32,623** | **9.06** |

- Four builds (`base`, `cand`, `final`, K's) ran before the session, each with `bench-job quiet-needed` at 1, and are not child wall of a measurement.
- Session 2 as staged is about 5.5 hours (§8), so the two scored sessions come to about 14.6 of the 22 hours left for them. With about 17 hours spent by the packages before this stage, M46 is near 26 of its 60 after session 1.

## 10. Changed after staging

- **`probe-k7`** was added after `probe` was scored (§2).
- **`guards-reread` and `guards-near`** were added after `guards` was scored and pushed before their attempts (§5). The re-read is three pairs a cell, not one.
- **The reservation was dropped twice between jobs**, for 69 s at 22:24Z and 134 s at 00:55Z, when the drain released CCDs 1–4 before taking the next job; no attempt ran in either gap and each job started under publication mode's own start check.
- **The estimates of `guards` and `guards-s2`** were raised from 2,700 s and 900 s to 3,000 s and 1,100 s before submission, for margin under the aggregate cap.
- **The Goldilocks job ran past local midnight**: 2026-12-27 20:27 to 2026-12-28 01:51 local, the second attempt of its fourth pair and its fifth pair on 2026-12-28. Every other job of the session ended by 20:08 local on 2026-12-27. Session 2 of the Goldilocks cell therefore waits for a local day after 2026-12-28 if a session is dated by its last attempt, and is free on 2026-12-28 if it is dated by its first; that is the owner's call and is not taken here.

## 11. Not read

- Session 2 of every 32-worker cell.
- The cause of `katsura-12@babybear`'s 1.021 at 8 workers, and whether #2555's peak can be returned without the step's time.
- The guards at 1 and 8 workers are one session, which is all the protocol asks of them.
- The AIR chain against msolve `--signature-f4 0`, and every comparand cell at 1 and 32 workers.
- R's rule-gated defaults were read by R's own pinned job on `4110063b`; this read times the flipped tree on the guards and the scored cells only.
- 0.12.0 is not cut, `docs/guide/status.md` is not rewritten and no commit is tagged: stage 2.
