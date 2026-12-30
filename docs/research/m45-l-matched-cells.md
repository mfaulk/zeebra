# M45 L: the matched 32-worker cells (#2278)

**Verdict:** reference: one lead and two ratios, at 32 workers and the selected tier (13,920 s on the solve, 256 GiB). **Feistel-MiMC r10 at w59 (lex) is a lead:** Zeebra's no-flag tree completes it in 18.05 s (median of 5 clean attempts, 0.09 GiB), its lex basis has the digest of a basis derived by substitution outside any engine, and grobx 0.202.2, the only applicable comparand, is stopped at the wall with its solve not returned. **Bilinear 8×8 at Goldilocks is a ratio:** 2,691.0 s and 2,694.5 s over two attempts ÷ 9,578.8 s = 0.281, equal basis digests. **The D = 16,807 point is a ratio:** 241.7 s ÷ 8,539.1 s = 0.028, the same verified point. Each ratio stands on one comparand attempt and enters no speed claim. Returned hours: **MQ-16 at Goldilocks is a ratio too:** Zeebra 2,217.4 s ÷ grobx 7,246.2 s = 0.306, equal digests, one attempt each.
**Status:** M45 package L, complete, 2026-12-25. MQ-16 at 2^31 − 1 was not run: the 9.0 h cap of this half does not hold its three comparand arms.
**Measured at:** Zeebra `m34_matrix` at `1d0cf1e03a3961b9b8013c3313f8d113527fd61f` (the final tree of #2277, tag `measured/m45-final-tree`, SHA-256 `3ae82ea4…2101`, `--release`, taken from the pinned store and not rebuilt); the queue and the checks of §3 at `359b4c9c293dcd0d59efaa8a233b3b351703ca35`; runner `lex_arm.py` at `e1933dcf2c1db772011e83e2c65398bfe288e16f` (SHA-256 `63bfe971…60c5`); `comparand_arm` built at `559a2b7f` (SHA-256 `7256d4c4…548e`); grobx 0.202.2 `4062aef6b7e226675071e2732f1f9d59ed50969d` through the scored driver of #2304 (SHA-256 `eba286ec…456d`); msolve 0.12.0 (SHA-256 `dd49faeb…242f`). Bench host, `tools/bench-job` publication jobs on CPUs 8–39 under the exclusive benchlock, 2026-12-24 and 2026-12-25: comparands `0a5174d0cd38`, `6e6aea9518de`, `64f3f752d8ce` and `69e973d7a551`; Zeebra `c462ba7f33ff`, `b01929160806`, `beacc65af7d1`, `441dd90f0385`, `e8b2d4dbd9d5`, `df6b34500d4a` and `8bd97ed7bdd8`. Nothing was built for this study.
**Issue:** #2278; plan [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 L and §4; baseline [`m45-a-baseline.md`](m45-a-baseline.md); the final tree is [`m45-s-combined.md`](m45-s-combined.md)'s. Records: [`research/2278-matched-cells/`](../../research/2278-matched-cells/README.md).

## 1. What a lead needs, and what was run

A lead is a verified Zeebra completion on a cell where every applicable comparand records a time
or memory stop at the same worker count and tier. Every arm here ran at the selected tier: 32
workers, a 13,920 s wall on the engine's own solve (#2163), 256 GiB, inside a 14,400 s job wall. A
comparand has 450 s of output grace. Each (cell, comparand) pair had one attempt. A completion is
a result and was not rerun.

**Zeebra's arm** is the final tree's `m34_matrix` with the tier's limits and no switch:
`--engine adaptive` and `--task lex`, `gb` or `point` by the row's task, with `--stages`, and on
the basis rows `--heartbeat` and `--memory-ceiling`. The point task takes its default route,
`orchestrated`. Each cell reads the record file its comparand arm read, by SHA-256. Its clock is
the library call, `call_ns`; the digest and teardown come after it and are not in it.

msolve is not applicable on any of the three cells. Both fields exceed its bound: Goldilocks is
2^64 − 2^32 + 1 and w59 is 2^64 − 59, and msolve 0.12.0 requires a characteristic below 2^62. The
binary says so on the Feistel-MiMC and bilinear inputs (`characteristic must be < 2^62`, exit 1,
with and without `-g 2`) and the adapter refuses all three records with
`characteristic<4611686018427387904`. Those are development probes on unreserved CPUs. The
bilinear job listed the two msolve arms as cells; the job's aggregate wall refused to start them
after the grobx cell, and they were not resubmitted, since a refusal carries no timing.

## 2. Outcomes

### 2.1 Lead or ratio

Times are each engine's solve: Zeebra's `call_ns`, grobx's `solve_ns`. A ratio is Zeebra ÷ grobx.

| Cell | Zeebra, no flag | grobx 0.202.2 | msolve 0.12.0 | Reading |
|---|---|---|---|---|
| Feistel-MiMC r10, w59, lex basis | completed, 18.05 s (median of 5), 0.09 GiB, verified (§3) | `timeout` at 13,920 s, solve not returned, 11.89 GiB | not applicable | **lead** |
| Bilinear 8×8, Goldilocks, grevlex basis | completed, 2,691.0 s and 2,694.5 s (two attempts), 33.48 GiB at most, same digest as grobx | completed, 9,578.8 s, 16.79 GiB | not applicable | **ratio 0.281**, one comparand attempt |
| Point, D = 16,807, Goldilocks | completed, 241.7 s (median of 3), 7.59 GiB, grobx's point | completed, 8,539.1 s, 12.17 GiB | not applicable | **ratio 0.028**, one comparand attempt |

- **One lead, on one system type.** Whether that meets a tier of plan §4 is #2281's to say, with
  the guards and the held-out row.
- **The two ratios are reach, not speed claims.** Plan §4 asks nine clean pairs on a held-out row
  for a speed claim. Each ratio here has one comparand attempt.
- **What the Feistel-MiMC lead is.** This row's system is a chain: its input is already a grevlex
  basis (Zeebra's basis stage takes 1.3 ms) and the whole call is the change of order at
  D = 59,049. grobx's general route does not finish that inside the wall. The lex basis also
  follows from the input by back-substitution in 1.5 s of single-threaded Python (§3), so the cell
  measures a general engine's conversion at this size and not the difficulty of the row.

### 2.2 Zeebra's attempts

| Cell | Job | Attempt | Call s | Peak RSS | Clean | Answer |
|---|---|---|---:|---:|---|---|
| Feistel-MiMC r10 | `c462ba7f33ff` (void) | 0 | 17.62 | 0.10 GiB | yes | lex digest `0cf2f7ea…e953`, 10 elements |
| | | 1 | 17.99 | 0.09 GiB | yes | the same digest |
| | | 2 | 18.33 | 0.09 GiB | no: clock 3.1% off the session median | the same digest |
| | `b01929160806` | 0 | 17.99 | 0.09 GiB | yes | the same digest |
| | | 1 | 17.27 | 0.09 GiB | yes | the same digest |
| | | 2 | 18.52 | 0.09 GiB | yes | the same digest |
| | | 3 | 18.05 | 0.10 GiB | yes | the same digest |
| | | 4 | 18.09 | 0.09 GiB | yes | the same digest |
| Point | `beacc65af7d1` (void) | 0 | 217.0 | 7.59 GiB | no: a compiler process | the point below |
| | | 1 | 243.1 | 7.58 GiB | yes | the same point |
| | `441dd90f0385` | 0 | 241.7 | 7.58 GiB | yes | the same point |
| | | 1 | 239.4 | 7.59 GiB | yes | the same point |
| | | 2 | 242.7 | 7.57 GiB | yes | the same point |
| Bilinear 8×8 | `e8b2d4dbd9d5` | 0 | 2,694.5 | 33.48 GiB | yes | grevlex digest `91fbdf8d…7957`, 11,845 elements |
| | `df6b34500d4a` | 0 | 2,691.0 | 32.63 GiB | yes | the same digest |
| MQ-16, Goldilocks (§4) | `8bd97ed7bdd8` | 0 | 2,217.4 | 150.31 GiB | yes | grevlex digest `a4916110…27d6`, 18,771 elements |

- **Two sessions are void and were rerun whole,** by `bench-job`'s rule that more than a fifth of
  a session's attempts flagged voids it. The Feistel-MiMC cell's first session had one attempt of three whose bench clock read 3.1% off the session median. The point cell's first session had one
  attempt of two beside a compiler process on the machine. Their figures are listed and are not
  used. The reruns are clean.
- **Feistel-MiMC r10.** The route is the signature engine's, a 1.3 ms grevlex stage and a
  Wiedemann change of order at quotient dimension 59,049. The 10-element lex basis is
  `0cf2f7eac5f1c3794015951f6f6a4f79439f95ddf307eb245a457bfc3fbbe953` in every attempt, the digest
  Zeebra recorded on this row in M43, where the call took 69.2 s on M43's tree (`b49e7e85`).
- **Bilinear 8×8.** The route is the signature engine's, 16 batches; 2,573 s of the first
  attempt's 2,694.5 s is elimination. The two
  attempts are separate one-attempt sessions and differ by 3.5 s. M43 recorded 4,929.0 s on this
  row (`b49e7e85`), so the final tree's call is 0.55 of that one; the two are different sessions
  and that is not a paired ratio.
- **Point.** The call is 106–108 s of grevlex basis and 127–130 s of scalar sequence, and the
  rest under 6 s. Every attempt returns the same point, found by the complete route (the
  propagation probe is inapplicable here and costs 7 µs).

### 2.3 The comparand arms

| Cell | Task | Comparand | Outcome class | Solve s | Peak RSS | Digest or stop reason |
|---|---|---|---|---:|---:|---|
| Feistel-MiMC r10, w59 (`feistel-mimc-r10@w59`) | lex basis (`T-GB-conv`) | grobx 0.202.2 | `timeout` | none (stopped at 13,920) | 11.89 GiB | supervisor stopped it at the wall, `solve_returned: false` |
| | | msolve 0.12.0 | not applicable | | | characteristic ≥ 2^62 |
| Bilinear 8×8, Goldilocks (`bilinear-8x8-s1@goldilocks`) | grevlex basis (`T-GB`) | grobx 0.202.2 | `completed` | 9,578.8 | 16.79 GiB | `basis_reduced_v1` `91fbdf8d176d751eaef8b5c0894f0e8be0bffdfb89e6080e8ea040f0f5987957` |
| | | msolve 0.12.0 (both arms) | not applicable | | | characteristic ≥ 2^62 |
| Point, D = 16,807 (`pt-poseidon2-rf2-rp3-s0@goldilocks`) | lex basis, then one point (`T-PT1`) | grobx 0.202.2 | `completed` | 8,539.1 | 12.17 GiB | basis text SHA-256 `39b4140d198bcb207439366d2f613c5d1841d69062e24448facf696fe010e72a`; one verified point |
| | | msolve 0.12.0 | not applicable | | | characteristic ≥ 2^62 |

All three attempts are clean under `bench-job`'s contamination rule (0 flagged, no compiler, no
other bench job). Solve seconds are the engine's own `solve_ns`; the process walls are 13,921.3 s,
9,743.7 s and 8,539.2 s.

- **Feistel-MiMC r10.** The driver announced `solve_started` and never `solve_returned`. It ran
  one thread for the whole wall in every sample taken (eight, 1,832 s to 13,878 s into the run),
  with RSS rising steadily. The record is a time stop, the only class that leaves a cell
  lead-eligible.
- **Bilinear 8×8.** The digest equals the one Zeebra's arm records in §2.2 and the one it recorded
  on this row in M43 (`research/1910-frontier/records.jsonl.gz`, 11,845 elements).
- **Point.** grobx's report shows two grevlex runs of about 366 s each, the first ending in an
  FGLM `overflow` verdict, then a 7,805.5 s change of order at staircase 16,807. The reply's lex
  basis has 12 elements. Reading the point from it took under a second (parse 0.45 s, roots 0.37 s,
  check 0.11 s; a development read on unreserved CPUs, outside the arm's clock):
  `point_pipeline.py`'s extraction found one candidate, the `poseidon2-goldilocks-rf2-rp3`
  verifier accepted it and rejected its mutations. grobx's arm therefore stops at the lex basis
  and Zeebra's runs to the checked point; the second it leaves out does not move the ratio.

## 3. Verification

| Cell | What was checked | Against | Result |
|---|---|---|---|
| Feistel-MiMC r10 | the lex basis' `reduced-basis-v1` digest, all attempts | a reduced lex basis derived from the input without an engine (`feistel_check.py`, moved out in #2608) | equal, `0cf2f7ea…e953` |
| Bilinear 8×8 | the grevlex basis' `reduced-basis-v1` digest | grobx's digest of its own basis | equal, `91fbdf8d…7957` |
| Point | the 12 coordinates, all attempts | the reference permutation, every input equation, and grobx's point (`point_check.py`) | accepted, each one-coordinate mutation rejected, a zero of all 12 equations, equal to grobx's point |
| MQ-16, Goldilocks | the grevlex basis' `reduced-basis-v1` digest | grobx's digest of its own basis | equal, `a4916110…27d6` |

**The Feistel-MiMC basis has no comparand to agree with, so it is derived.** The row has ten
unknowns and ten equations. The first holds `x2` and a cubic in `x1`; equation *i* holds
`x_{i+1}`, a cubic in `x_i` and `x_{i−1}`, each linear one alone in its term; the last holds a
cubic in `x10` and `x9`. The script refused a record of any other shape. Under lex with
`x1 > … > x10`:

- The last equation gives `x9 = g9(x10)`, and equation *i* then gives `x_{i−1} = g_{i−1}(x10)`
  from `g_i` and `g_{i+1}`, down to `x1`. Each `x_i − g_i` is in the ideal, and equations 2 to 10
  are in the ideal the `x_i − g_i` generate.
- The first equation with `x1 = g1` and `x2 = g2` is one polynomial `e(x10)` of degree 3^10 =
  59,049, in the ideal, and the first equation is in the ideal of `e` and the `x_i − g_i`.

So `{x_i − g_i, e}` generates the input's ideal. Its leading terms `x1, …, x9, x10^59049` are
pairwise coprime and every `g_i` has degree below 59,049, so it is the reduced lex Gröbner basis:
10 elements, 88,591 terms. The script computed it in Python integers and hashed it with
`tools/m34_public_corpus.py`'s `basis_digest`, the definition `m34_matrix`'s digest is held to.
The two digests are equal. The script's own tests checked the substitution on small chains by
enumeration. The script and its tests moved out in #2608; the last commit that carried them is
`d9fdab76`, and their output stays in `research/2278-matched-cells/records/feistel-check.json`.

## 4. Returned hours: MQ-16

The plan gives hours L returns to dense MQ-16 at Goldilocks (`mq-full-16-s0@goldilocks`) at
matched 32 workers, then to MQ-16 at 2^31 − 1. Zeebra ran first, and grobx only because that
attempt completed and verified inside the wall.

| Solver | Job | Outcome | Solve s | Process wall s | Peak RSS | Digest |
|---|---|---|---:|---:|---:|---|
| Zeebra, no flag | `8bd97ed7bdd8` | completed | 2,217.4 | 2,418.5 | 150.31 GiB | `a49161108f7bc62ca5f1a00f282fd8b1e05b6fcf1410d867a9127f2e5aa227d6`, 18,771 elements |
| grobx 0.202.2 | `69e973d7a551` | `completed` | 7,246.2 | 8,563.2 | 128.30 GiB | the same digest |
| msolve 0.12.0, both arms | probe | `refused` | | | | `characteristic<4611686018427387904`, nothing spawned |

- **A ratio, 0.306, not a lead.** grobx completes at 32 workers inside the tier, so the row is
  Zeebra ÷ grobx = 2,217.4 ÷ 7,246.2 on the solve clocks, from one attempt each, both clean. On
  process walls, which add each side's digest (188 s for Zeebra, 1,309 s for grobx's driver), it
  is 0.282.
- **One digest from four runs:** Zeebra and grobx 0.202.2 here, Zeebra in M43 and grobx 0.202.1
  at 16 workers in M44 (`m44-f-frontier.md` §4 listed that pair without comparing it).
- **Against the earlier rows.** Zeebra's call was 2,168.3 s on M43's tree; this session's is
  2.3% above it, in a different session, and no paired read exists. grobx 0.202.1 took a 10,971 s
  process wall at 16 workers in M44; 0.202.2 at 32 takes 8,563.2 s.
- **Zeebra's peak is the higher one,** 150.31 GiB against 128.30 GiB.
- **MQ-16 at 2^31 − 1 was not run.** grobx and both msolve 0.12.0 arms are applicable there.
  After the jobs above 4.07 h of this half's cap were left. `bench-job` charges an attempt's cap
  (4.02 h) before it starts, so after Zeebra's arm not one comparand attempt would have fitted,
  and a lead needs all three to stop.

## 5. Why a second comparand runner

`comparand_arm` reads the grevlex basis of a `T-GB` row and refuses any other. The two lex cells
ran under `research/2278-matched-cells/lex_arm.py`, which applies the same #2163 rule to grobx's
lex request: the request sets `announce_solve`, the supervisor kills a solve that has not returned
at the wall (`timeout`) and gives one that has returned the output grace. Its record is
`lex-arm-2278-v1` with `comparand-arm-v3`'s outcome classes. M44's grobx row on Feistel-MiMC was a
job-wall kill with no reply, which that rule reads as unattributed; this attempt replaces it.

## 6. Budget, and what is not shown

| Half | Jobs | Child wall | Cap |
|---|---|---:|---:|
| Comparand arms of the three cells | `0a5174d0cd38`, `6e6aea9518de`, `64f3f752d8ce` | 8.95 h | 14 h |
| Zeebra's arms and the returned hours | the eight jobs of §2.2 and §4, 17 attempts | 4.93 h | 9.0 h |

- **One comparand attempt a cell.** grobx's two completions and its stop were not repeated. A
  second attempt could move either ratio; it cannot turn the stop into a completion that the
  first attempt did not reach, but it was not tried.
- **One comparand.** msolve cannot represent either field, so each cell has grobx alone. The plan
  counts that as a lead's "at least one applicable comparand".
- **Peaks differ in the other direction.** On bilinear 8×8 Zeebra's peak is about twice grobx's
  (32.63 and 33.48 GiB against 16.79 GiB). Both are far under the tier's 256 GiB.
- **Not run:** MQ-16 at 2^31 − 1, where grobx and both msolve 0.12.0 arms are applicable. A lead
  there needs three stops of up to 3.87 h each.
