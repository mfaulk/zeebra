# M46 I: the integration read on the final tree (#2460)

**Verdict:** adopted: the final tree is released as 0.12.0 with one guard cell disclosed over its bar. On the no-flag final tree against Z0, in two sessions on different days, held-out bilinear 4×12 at 32 workers reads **0.886** and **0.886** on nine pairs each, which misses the 0.80 of *Successful*; bilinear 8×8 at BabyBear reads **0.592** and **0.592** on five pairs each and bilinear 8×8 at Goldilocks **0.427** and **0.433** on three pairs each, all inside 0.67. The AIR chain's basis at 8 workers is 2.35, 2.56, 2.65 and 2.71 times faster at heights 1–4 with the digests unchanged and the peak at 0.996–1.000 of Z0: *Successful*'s 2× holds at heights 1 and 2 and *Strong*'s 4× is missed. Of the 72 guard cells 71 pass; `katsura-13@babybear` at 8 workers is over by its median, 1.0204 [1.014, 1.024] on nine pairs. Plan §4 conditions every tier on all guards passing, so by the letter each clause below stands with that one exception outstanding: with it named, M46 meets *Minimum*, misses *Successful* on the 4×12 clause alone, and meets two of *Strong*'s three clauses.
**Status:** M46 package I, complete. Jobs declared in `research/2460-integration/plan.py`, `research/2457-second-lane/scored.py` and `research/1916-wide-ring/pinned_manifest.py` and pushed before their attempts. Session 1 on 2026-12-28 (local 05:43 to 13:09, 10:43Z to 18:09Z); session 2 on 2026-12-29 (local 00:00 to 05:50, 05:00Z to 10:50Z). An earlier session on the first final tree is §9 and scores nothing.
**Measured at:** the final tree `fdc3dc22f6ebabe0b97a06c65af65274c140dca4` (`main` at #2523's merge, tag `measured/m46-final-tree`), `m34_matrix` SHA-256 `1203e360e17b63af960f9c395a48d544d50799a14064ae05639d9634f45b7d77`, a `--release --locked` build from a `git archive` of the commit into an empty target directory (`research/2457-second-lane/build.sh`, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`), with no flag; beside Z0 `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`, SHA-256 `13aef68bbaa3bf997c985d1891aa9bd98f4e4e011f7ea18ae872030d4c0c441b`) from the pinned store, not rebuilt. §9 alone: the first final tree `7dcccdebefd01479da403b18bd819ea952634f3f` (tag `measured/m46-first-final-tree`, `ea81fd79…59b7`). §2 alone: `main` at `fe51d5a6e842d8e9964ea7961971e5c0b70b070b` (`a9e8bfcd…d05a`) against #2517 rebased onto it, `5f9153d3c637d78a3f8d17b87221c0aa27d72e7c` (`0d444896…fe34`). §8 alone, development mode: `32726d7c88909bf8efa917edfe30b9d8bbdeb090` (#2280's commits on the first final tree, `--features research-band-trace`, `f50dadbb…c330`). grobx 0.202.2 `4062aef6` (scored driver `eba286ec…456d`) and msolve 0.12.0 `ee8e27aa` (`dd49faeb…242f`) as it ships, through `comparand_arm` `7256d4c4…548e` (`559a2b7f`), in §4 only.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), CCDs 1–4 reserved (CPUs 8–39, SMT siblings idle), `tools/bench-job` publication mode, unattended under the `zeebra-bench-drain` unit, arms rotated one place a repetition, no retries. No attempt of any job had a compiler on the machine.
**Records:** [`research/2460-integration/`](../../research/2460-integration/README.md); the figures of §3–§6 are in its generated `tables-s1.md`, `tables-s2.md`, `scored-s1.md`, `scored-s2.md` and `comparands.md`, and §9's in `preview/`.
**Issue:** #2460, with the scored read of #2457 and the pinned read #1916 owed; tracker #2461. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §4 and §5; the report is its §6.

## 1. Declared before any attempt

- **The final tree** is `main` one commit after the gate fix of #2555 (`335808ed`): `fdc3dc22`, the merge of #2523, which retires the cascade census instrument, so that the measured tree is the released tree. `335808ed` is the last commit of `main` that carried the instrument. The tree holds C's second lane (#2518), W's six wide-ring builds (#1916), R's rule flips (#2525), the point probe on the team (#2517) and the setup that allocates on the calling thread (#2584). `main` is not followed past it.
- **Arms.** `z0` and `final`, neither with a flag, in one job, rotated, so a repetition is a pair. A cell's figure is the median of the paired `call_ns` ratio `final` ÷ `z0` with its 95% bootstrap interval; below 1 the final tree is faster.
- **Gates** (plan §4): no guard above 1.02 of Z0 (*over* is a median above it, **fail** an interval wholly above it); median paired peak ratio at most 1.10 and no pair above 1.25; one basis digest a row; nine clean pairs for a speed claim on a held-out row, five on a row whose pair costs more than 20 minutes if every pair is on one side of the bar. T32 ÷ T8 is reported and scores nothing.
- **A 32-worker cell ranks from two sessions on different local days** (protocol §7.5), and a session is dated by every one of its attempts: session 2 of a row was submitted only on a local day after the last attempt of that row's session 1.
- **Pairs.** Held-out 4×12 nine a session; 8×8 at BabyBear five a session; 8×8 at Goldilocks three a session, six in all, because one pair is 64 minutes; the guards three a cell, with `katsura-12@babybear` at 8 workers, the cell that was over on the first final tree, declared at nine.
- **A cell holding a flagged attempt is read once more**, and a guard cell above 1.015 on three pairs is read to nine, as M45's integration read did. Nothing is read past that.

## 2. #2339: the point probe on the team is merged

Draft #2517 read 3.3–3.6× on the AIR chain's point and 0.961 and 0.940 on two Katsura rows in a development A/B beside other sessions. The same rows as a publication job, two independently built binaries, 8 workers, the point task, change ÷ `main` (2026-12-27, jobs `6dcc121fcc26` and `2f75a0aaede6`; records in `preview/records.jsonl.gz`):

| Row | Pairs | `main` (ms) | with #2517 (ms) | Ratio [95%] | Peak ratio, median |
|---|--:|--:|--:|--:|--:|
| `babybear/katsura-12` | 9 | 1,529 | 1,536 | 1.004 [1.000, 1.006] | 0.997 |
| `m31/katsura-7` | 54 | 5 | 5 | 0.994 [0.989, 0.999] | 0.999 |
| `babybear/poseidon2-air-chain-1` | 9 | 59 | 17 | 0.289 [0.279, 0.292] | 1.001 |
| `babybear/poseidon2-air-chain-2` | 9 | 173 | 48 | 0.280 [0.278, 0.281] | 1.001 |

- Both Katsura rows are inside 1.02 with their whole interval, so the development read's losses were not the change. One point a row.
- Katsura-7 is a 5 ms call. Its first nine pairs read 0.987 [0.910, 1.052]; 45 more pairs of that row alone were declared and read before the decision (`probe-k7`).
- #2517 was merged as `7dcccdeb` with CI green on the rebased branch. The AIR point is 3.46 and 3.57 times faster than `main` before it.

## 3. The scored cells of C, both sessions

| Cell | Workers | Session | Pairs | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Pairs' range | Peak ratio, median / worst | Bar |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| held-out bilinear 4×12 s8014, BabyBear | 8 | 1 | 9 | 16.947 | 16.257 | 0.960 [0.957, 0.962] | 0.953–0.964 | 1.003 / 1.010 | none |
| | 8 | 2 | 9 | 16.986 | 16.264 | 0.957 [0.955, 0.984] | 0.954–0.989 | 1.004 / 1.006 | none |
| held-out bilinear 4×12 s8014, BabyBear | 32 | 1 | 9 | 11.472 | 10.160 | **0.886** [0.883, 0.892] | 0.880–0.895 | 1.003 / 1.020 | 0.80: **missed** |
| | 32 | 2 | 9 | 11.474 | 10.167 | **0.886** [0.885, 0.889] | 0.884–0.927 | 1.005 / 1.024 | 0.80: **missed** |
| bilinear 8×8 s1, BabyBear | 32 | 1 | 5 | 813.45 | 481.59 | **0.592** [0.588, 0.594] | 0.588–0.594 | 1.001 / 1.008 | 0.80 and 0.67: inside |
| | 32 | 2 | 5 | 814.96 | 481.07 | **0.592** [0.589, 0.595] | 0.589–0.595 | 1.001 / 1.007 | 0.80 and 0.67: inside |
| bilinear 8×8 s1, Goldilocks | 32 | 1 | 3 | 2,681.4 | 1,147.2 | **0.427** [0.425, 0.428] | 0.425–0.428 | 1.023 / 1.062 | 0.67: inside |
| | 32 | 2 | 3 | 2,685.8 | 1,161.6 | **0.433** [0.431, 0.434] | 0.431–0.434 | 1.039 / 1.066 | 0.67: inside |

- **4×12 misses in both sessions.** Every pair of session 1 is between 0.880 and 0.895 and every pair of session 2 between 0.884 and 0.927 (eight of the nine at 0.884–0.889; one attempt of the final tree ran 10.65 s). The call is 10.2 s where the bar is 9.18 s. The second lane's development read was 0.904 of `main` on this row.
- **8×8 at BabyBear is inside both bars on all ten pairs**, 813 s to 482 s, with one digest and the same peak (28.06 and 28.07 GiB).
- **8×8 at Goldilocks is inside 0.67 on all six pairs**, 2,681 s to 1,147 s, a larger gain than at BabyBear, with the digest M45 recorded for Zeebra and grobx. Its peak is 32.5 GiB on Z0 and 33.9 GiB on the final tree, inside both bounds. Six pairs in two sessions is the five-pair rule's count with one to spare, and all six are on one side.
- **T32 ÷ T8** on the held-out row is 0.625 [0.623, 0.626] on the final tree and 0.678 [0.673, 0.680] on Z0 in session 1 (0.625 [0.608, 0.627] and 0.675 [0.673, 0.677] in session 2).
- The two sessions rank every 32-worker cell the same way, and no cell is unstable in protocol §7.5's sense: the two medians of a cell differ by 0.000 on 4×12 and on 8×8 at BabyBear and by 0.006 on 8×8 at Goldilocks (1,147 s and 1,162 s).
- No attempt of these jobs was flagged in session 1 or in session 2.

## 4. The AIR chain's basis at 8 workers

Nine pairs a row against Z0 (`pinned_manifest.py`, job `46dfe1e28b28`; height 1 had one attempt flagged on the bench clock and was read once more, `98fff6a2838f`, so it holds 17 pairs):

| Height | Pairs | Z0 (s) | Final (s) | Final ÷ Z0 [95%] | Pairs' range | Times faster | Peak, Z0 / final (GiB) | Peak ratio, median / worst | One digest |
|---|--:|--:|--:|--:|--:|--:|--:|--:|---|
| 1 | 17 | 0.605 | 0.257 | 0.426 [0.423, 0.428] | 0.418–0.433 | 2.35 | 2.31 / 2.30 | 0.999 / 1.000 | yes |
| 2 | 9 | 2.603 | 1.022 | 0.391 [0.389, 0.395] | 0.387–0.399 | 2.56 | 8.39 / 8.37 | 0.997 / 0.997 | yes |
| 3 | 9 | 5.182 | 1.958 | 0.377 [0.377, 0.383] | 0.374–0.386 | 2.65 | 14.68 / 14.68 | 1.000 / 1.000 | yes |
| 4 | 9 | 11.190 | 4.128 | 0.369 [0.367, 0.370] | 0.365–0.372 | 2.71 | 31.75 / 31.74 | 0.996 / 1.000 | yes |

- **The 2× of *Successful* holds at heights 1 and 2** on every pair. The 4× of *Strong* is missed at every height.
- **The peak gate holds**: 0.996–1.000 of Z0. The first final tree peaked at 1.107–1.174 (§9); [`2555-setup-peak.md`](2555-setup-peak.md) found the cause and the same change made the chain faster, from 2.02–2.42× to 2.35–2.71×.

Three pairs a row beside the comparands (job `732459b432f5`); below 1 Zeebra is faster:

| Height | Final (s) | grobx (s) | Final ÷ grobx [95%] | msolve (s) | Final ÷ msolve [95%] | Standing against msolve |
|---|--:|--:|--:|--:|--:|---|
| 1 | 0.258 | 0.110 | 2.377 [2.312, 2.398] | 0.180 | 1.433 [1.431, 1.452] | behind |
| 2 | 1.020 | 0.293 | 3.477 [3.471, 3.516] | 1.010 | 1.010 [1.010, 1.018] | behind, by 1% |
| 3 | 1.951 | 0.579 | 3.369 [3.339, 3.434] | 3.110 | 0.626 [0.626, 0.630] | ahead |
| 4 | 4.124 | 1.037 | 3.975 [3.963, 4.007] | 6.980 | 0.590 [0.589, 0.593] | ahead |

- **Against msolve as it ships the chain is behind at height 1, level at height 2 and ahead at 3 and 4**; M45 was behind at all four (3.4, 2.6, 1.7 and 1.6). Against grobx it is 2.4–4.0 times behind, from 5.6–10.9.
- Zeebra's digest is grobx's at every height, and msolve's basis has Zeebra's size (314, 612, 910, 1,208). The comparands peak at 0.06–0.27 GiB (grobx) and 0.20–3.81 GiB (msolve) where Zeebra holds 2.3–31.6 GiB.
- These are 8-worker cells from one job, so protocol §7.5's second session does not apply to them. msolve reports its time to 10 ms.

## 5. Guards

M40's 24 rows at 1, 8 and 32 workers, three pairs a cell (`guards`), `katsura-12@babybear` at 8 workers to nine (`guards-near`, declared with it), one re-read of the six cells with a flagged attempt (`guards-reread`, three more pairs) and six more pairs of the four cells above 1.015 on three pairs (`guards-near`, second job). 528 attempts, 517 timed. Session 2 repeats the 24 cells at 32 workers (`guards-s2`).

| Workers | Session | Cells | Lowest | Median | Highest | Over 1.02 |
|--:|--:|--:|--:|--:|--:|--:|
| 1 | 1 | 24 | 0.880 | 0.994 | 1.015 | 0 |
| 8 | 1 | 24 | 0.913 | 0.996 | 1.020 | 1 |
| 32 | 1 | 24 | 0.963 | 1.000 | 1.010 | 0 |
| 32 | 2 | 24 | 0.981 | 0.998 | 1.015 | 0 | |

- **71 of 72 cells pass. `katsura-13@babybear` at 8 workers is over by its median: 1.0204 [1.014, 1.024] on nine pairs** (1.580 s to 1.612 s; pairs 1.0125–1.0276). The interval reaches below 1.02, so by the gate's wording it is *over* and not a **fail**; it is not rounded to a pass here. Its first three pairs read 1.021, and the six declared for a cell above 1.015 left it where it was. Nothing more was read: nine pairs was the declared rule.
- **What the excess is, as an inference and not a finding.** The same row reads 1.010 [0.998, 1.021] at one worker and 1.005 [1.001, 1.024] at 32 on nine pairs each, and `katsura-13` over the 59-bit prime reads 0.999 at 8 workers. On the first final tree a different row was over, `katsura-12@babybear` at 8 workers at 1.021 (§9); that row reads **0.977** [0.975, 0.990] on nine pairs here, and [`2555-setup-peak.md`](2555-setup-peak.md) §3 measured it moving by 1.019 between two trees whose difference is off its route. A 2% move that comes and goes on a row as unrelated code changes is the size and behaviour of a change in binary layout. Against that reading: `katsura-13@babybear` at 8 workers was already at 1.015 [1.013, 1.021] on the first final tree's three pairs, so the row has sat within half a percent of the bar on both trees, and a real cost of 1.5–2% on it at this count is not excluded. No build here varied layout alone. #2590 asks for a guard protocol that can tell the two apart and for this cell to be re-read on the next baseline.
- The other three cells read to nine settled under the bar: `katsura-13@babybear` at one worker and at 32 (above), and `w59/mq-full-11-s0` at 32, 1.010 [0.998, 1.016].
- **Peaks.** Worst median peak ratio 1.036 (`gen-chandrasekhar-h-11@babybear` at 8 workers). One pair is above 1.25: a `w59/eco-12` attempt of the final tree at 32 workers peaks at 211 MiB where the cell's other five attempts peak at 97–99 MiB, with the solver's own `peak_bytes` unchanged (92,975,104 against 92,741,632–94,433,280) and a normal clock. That is the executable's text mapped in 2 MiB pages, which [`m46-r-rules.md`](m46-r-rules.md) §2 measured at about one process in 500 in every arm (#2470); the cell's median is 1.026.
- **Digests.** One basis digest a row across both arms and every clean attempt, 24 rows, in both sessions.
- **Flags.** 11 of 528 guard attempts in session 1: nine on a bench clock 3.0–6.0% off the session median and two on a busy SMT sibling, all but one at 32 workers. Four of the re-read's 36 attempts were flagged again. Every cell holds at least three clean pairs but two 32-worker cells that hold two in the first job and are completed by the re-read.
- **Session 2 at 32 workers:** all 24 cells pass; the highest is `katsura-13@babybear` at 1.015 [1.005, 1.022] on three pairs (median 1.0147, so under the 1.015 at which a cell is read to nine). Four of 144 attempts were flagged on the bench clock and their four cells read once more (`guards-reread-s2`, none flagged). Worst median peak ratio 1.054, worst pair 1.067.

## 6. Tier clauses

Plan §4 asks for each tier's evidence "on the no-flag final tree with all guards passing". One guard cell of 72 is over (§5). Each clause is therefore reported as it reads, with that exception outstanding against every line; no tier is called met without it.

| Clause | Bar | Session 1 | Session 2 | Result |
|---|---|---|---|---|
| *Minimum*: the census with each candidate's projected saving | published | [`m46-c-census.md`](m46-c-census.md) | | met |
| *Minimum*: #1916's counts | published | [`1916-wide-ring-counts.md`](1916-wide-ring-counts.md) | | met |
| *Minimum*: the panel's 32-worker second session | read | [`m46-a-baseline.md`](m46-a-baseline.md), #2439 | | met; the AIR rows' 32-worker panel cells excepted, which were not in the three jobs repeated |
| *Minimum*: Phase 0 merged, no scored read beside a compile | | #2442, #2421, #2449 merged; no attempt of a scored job had a compiler on the machine | | met |
| *Successful*: held-out 4×12 at 32 workers | ≤ 0.80, nine pairs | 0.886 [0.883, 0.892] | 0.886 | **missed** |
| *Successful*: 8×8 at BabyBear at 32 workers | ≤ 0.80, five pairs | 0.592 [0.588, 0.594] | 0.592 | met |
| *Successful*: AIR heights 1 and 2 at 8 workers | ≥ 2×, digests unchanged | 2.35× and 2.56× | not a 32-worker cell | met |
| *Strong*: 8×8 at both fields | ≤ 0.67 | 0.592; Goldilocks 0.427 | 0.592; 0.433 | met |
| *Strong*: AIR heights 1–4, and not behind msolve as it ships | ≥ 4× | 2.35–2.71×; behind at height 1 (1.43) and by 1% at height 2 | | **missed** |
| *Strong*: three switches leave R as rule-gated defaults | ≥ 3 | five behind a rule ([`m46-r-rules.md`](m46-r-rules.md) §7), read by R on `4110063b` | | met by R's read |
| *Exceptional* | 9×9 inside 4 h, or F's go rule with the panel mean at or below 1.0 | not attempted: 8×8 at 482 s does not project 9×9 inside the tier, and no panel mean was projected | | not claimed |
| Every tier: all guards passing | 72 cells ≤ 1.02 | 71 pass; `katsura-13@babybear` at 8 workers 1.0204 [1.014, 1.024] | 32-worker cells: highest 1.015, none over | **one cell over** |

**Scored: Minimum**, with the guard exception named. *Successful* is missed on its first clause in both sessions whatever the guard reads; its other two clauses and two of *Strong*'s three are met.

## 7. Hours

Child wall of this stage on the final tree, publication mode:

| Job | Id | Attempts | Timed | Child wall (s) | Hours |
|---|---|--:|--:|--:|--:|
| `guards`, `guards-near` | `67392ef6aeac`, `75f04a8baecf` | 444 | 437 | 2,583 | 0.72 |
| `scored-h412-s1` | `3ebaada8003d` | 36 | 36 | 530 | 0.15 |
| `air`, `air-reread` | `46dfe1e28b28`, `98fff6a2838f` | 90 | 89 | 1,340 | 0.37 |
| `air-comparands` | `732459b432f5` | 36 | 36 | 713 | 0.20 |
| `scored-b8bb-s1` | `0ecb0230c18d` | 10 | 10 | 6,711 | 1.86 |
| `scored-b8gl-s1` | `4046a25b29a2` | 6 | 6 | 11,649 | 3.24 |
| `guards-reread`, `guards-near` | `ec81cc469b22`, `fbb619c1ad83` | 84 | 80 | 192 | 0.05 |
| **Session 1** | | 706 | 694 | **23,718** | **6.59** |
| `guards-s2`, `guards-reread-s2` | `41adb1d8e48c`, `9823da5b35e4` | 168 | 164 | 492 | 0.14 |
| `scored-h412-s2` | `ed3efc831c06` | 36 | 36 | 532 | 0.15 |
| `scored-b8bb-s2` | `8b81b13f58b5` | 10 | 10 | 6,723 | 1.87 |
| `scored-b8gl-s2` | `966b0fa648e6` | 6 | 6 | 11,718 | 3.25 |
| **Session 2** | | 220 | 216 | **19,465** | **5.41** |
| **Both sessions** | | 926 | 910 | **43,183** | **12.00** |

The milestone's ledger is in the report, [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §6.9.

## 8. K's blocked sweep on the second lane

Plan §3 C asks for one pair of K's blocked two-pass sweep ([`m45-k-band-kernel.md`](m45-k-band-kernel.md) §7) on the new scheduler: K attributed its live 0.988 to starved cascade workers, and that was an inference. Branch `research/2457-k-reread` rebased onto the first final tree without a conflict and compiled. One development pair on bilinear 8×8 at BabyBear, 32 workers on CPUs 8–39 with CCDs 1–4 reserved, between the publication jobs of 2026-12-27, one binary, the blocked arm under `ZEEBRA_BAND_BLOCK=d65536`:

| Arm | Call (s) | CPU (s) | Peak RSS (GiB) | Basis digest |
|---|--:|--:|--:|---|
| shipped | 460.79 | 12,397 | 27.84 | `b7363eee…` |
| blocked, dense pivots only | 464.23 | 12,499 | 27.80 | `b7363eee…` |
| shipped ÷ blocked | **0.993** | | | equal |

- **The blocked sweep still gains nothing on the call**, 0.993 on one pair against M45's 0.988, with the scored job's digest. Read nothing from the 0.7% either way.
- **The attribution is not confirmed, and this pair cannot refute it either.** The second lane took the call from 813 s to 470 s and its CPU from 23,738 s to 12,397 s, but it also removed the ranked band sweep (#2518), so a ranked pass no longer sweeps bands and the blocked sweep acts in phase A only, where K's replay read about 1.0×. The cascade K's 2.45× was measured on is no longer a band sweep.
- No kernel lands, as in M45. The instrument stays on its branch; nothing of it is on `main`. It was not repeated on the final tree: nothing between the two trees touches the sweep.

## 9. The first final tree: a preview that scores nothing

The first freeze was `7dcccdeb`, `main` at #2517's merge. One session was read on it on 2026-12-27 and 2026-12-28 (20:24Z to 06:51Z; 9.06 h of child wall; `preview/`), and two gates were not clean, so the tree was not released and none of its figures is scored:

| Cell | First final tree ÷ Z0 | Final tree ÷ Z0, session 1 |
|---|--:|--:|
| held-out 4×12 at 8 / 32 workers, nine pairs | 0.947 / 0.871 | 0.960 / 0.886 |
| 8×8 at BabyBear at 32, five pairs | 0.578 (469.5 s) | 0.592 (481.6 s) |
| 8×8 at Goldilocks at 32, five pairs / three | 0.428 | 0.427 |
| AIR basis heights 1–4 at 8 workers | 0.494, 0.439, 0.450, 0.414 | 0.426, 0.391, 0.377, 0.369 |
| AIR peak ratio, median | **1.121, 1.114, 1.174, 1.107** | 0.999, 0.997, 1.000, 0.996 |
| `katsura-12@babybear` at 8 workers, nine pairs | **1.021** [1.014, 1.028] | 0.977 [0.975, 0.990] |
| `katsura-13@babybear` at 8 workers | 1.015 [1.013, 1.021], three pairs | **1.020** [1.014, 1.024], nine pairs |

- **The peak gate** was missed on all four AIR rows. The cause was the team setup of #2475, in which each member allocated the copies it built; #2555 moved the allocation to the calling thread (#2584).
- **One guard cell was over**, `katsura-12@babybear` at 8 workers. #2555's note showed no engine change behind it.
- **The bilinear cells are 1.4–2.5% slower on the final tree than on the first** (4×12 at 0.886 against 0.871, 8×8 at BabyBear at 481.6 s against 469.5 s), on different days and with Z0 unchanged in both (813.0 s and 813.5 s). Between the two trees the engine's files change by #2584 (conventional F4's setup in `f4/mod.rs` and `f4/symbolic.rs`, and 40 lines of `util/team.rs`) and by the removal of the census's unarmed marks from `sigf4/claim.rs`, which [`m46-c-census.md`](m46-c-census.md) §6 priced at nothing; the rest is `poly/`, `fft/` and renames. Which of them, or neither, costs the bilinear cells their 1.4–2.5% is not read here. It is the same size as the guard move of §5.
- The comparand standing on the AIR chain was 1.664, 1.145, 0.750 and 0.668 of msolve on the first tree.

## 10. Changed after staging

- **The refreeze**, above: every scored job was declared again against the final tree, and the first tree's manifests and records moved to `preview/`.
- **#2523 was merged before the freeze** and not after the read, so that the released tree is the measured one. The census's unarmed marks are therefore absent from the scored binary.
- **Goldilocks 8×8 is three pairs a session** where the first declaration had five and three.
- **`guards-reread` and the second `guards-near`** were added after `guards` was scored and pushed before their attempts (§5). **`air-reread`** likewise, for height 1's flagged attempt.
- **The #2470 peak excursion** on `w59/eco-12` is reported and not excluded by hand; the cell's median passes with it.
- **`guards-reread-s2`** was added after `guards-s2` was scored and pushed before its attempts; the drain ran it between `scored-h412-s2` and `scored-b8bb-s2`, one job at a time.

## 11. Not read

- The cause of `katsura-13@babybear`'s 1.0204 at 8 workers (#2590), and of the bilinear cells' 1.4–2.5% between the two final trees.
- The guards at 1 and 8 workers are one session, which is all the protocol asks of them.
- The AIR chain against msolve `--signature-f4 0`, every comparand cell at 1 and 32 workers, and the second session of the AIR rows' 32-worker panel cells.
- R's rule-gated defaults were read by R's own pinned job on `4110063b`; this read times the flipped tree on the guards and the scored cells only.
- Bilinear 9×9 and Poseidon2 R_P = 4 (plan, scope decisions).
