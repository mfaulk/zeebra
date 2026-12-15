### 13.9 Deviations, caveats, negative results and follow-ups

**Deviations from the plan.**

- **Issue #1911 asks for M42's P rows and the conversion rows; neither was read.** No package
  of M43 changed a conversion or point-task default (V is rejected), and the two need M42's
  pipeline arms and comparand pipeline beside a nine-pair level read in six hours. Declared
  before the read (`m43-i-integration.md` §1.4). M42's figures stand as M42's, at `73c40399`.
- **56 workers were not read.** Package X did not qualify the arm (#2130), so plan §11.3's
  single integration read above 32 was not taken and no whole-box session ran in M43.
- **One worker is read once a cell**, and Z0 beside it on the four rows L's lane does not
  reach; the lane's two rows are quoted from L's gate. Poseidon2 at one worker and msolve on
  MQ-14 at BabyBear were not read.
- **The level tier is read two ways** (amendment A1, committed after job 1 and before any
  other): paired against grobx in this session, and against package A's grobx cells, because
  grobx's 32-worker call on the planted rows read 1.7–1.9× slower here than at Z0. The tier is
  scored on the reading less favourable to Zeebra.
- **The final runner's build took 11 m 27 s**, over plan §8's ten minutes; `-j24` beside
  another session's build.
- **N built nothing and M built nothing.** N's go rule failed on the default routes at the
  flipped tree, with `setup + settle` at 11.6–11.8% against a declared 12%; the owner let the
  declared figure stand. Their nine hours were returned.
- **F's comparand hours ended at rung 7 of eleven**, so four of Zeebra's completions have no
  comparand outcome and count toward no tier (§13.7).
- **Not read at F:** the regret table (R's read at `0fa5007c` stands; no route default merged
  after it), the frontier, and every scaling row that does not fit a session (bilinear 8×8 at
  BabyBear, MinRank d=3 q=9).

**Caveats on the figures.**

- **grobx's 32-worker cell is not stable across sessions, and it decides how the level tier
  reads.** Its 8-worker cells agree with package A's to 1% on four rows. At 32 workers the
  planted rows read 13.2–13.4 s and 10.4–10.6 s in three jobs here against 7.8 s and 5.6 s in
  package A's, whose job ran beside other sessions; the mode is not the cause (A1's
  diagnostic). grobx is slower at 32 workers than at 8 on four of the six rows read here. A W
  ratio at 32 against 32 measures that as much as it measures Zeebra (#2139).
- **Pair counts.** Nine pairs on three level rows and L's memory cell; three on the panel, the
  remainder and the guards; one at one worker and on Poseidon2's Z0 arm. Only the level rows
  meet the speed-claim rule, and their claim is against Z0, not against grobx.
- **The adoption reads of L, K, R and V are dev mode beside other sessions**, as their notes
  say; this read is the publication-mode confirmation of L and K on the panel, not of R, whose
  rows are not on it.
- **A frontier row is one attempt** and a completion claim (§6).
- **The memory gate has two readings and the plan's wording picks neither** (§13.5).

**Negative results.**

- **Workers pay at 32 is missed a third time, on bilinear alone.** K's team moves it from 0.81
  to 0.73. M's count says a multidegree split is not the rest.
- **N found no single term to build on**: after K, no stage of the remainder holds 10% of the
  32-worker call on both planted rows.
- **V's switch cannot move the row its gate names**, and a dependence team of 16 is slower on
  32 CPUs than on 16 (#2134).
- **No rung separates the engines** (§13.7): *frontier led* is missed with nothing near it.
- **Poseidon2 R_P = 4 and bilinear 9×9 stop at the 4-hour wall**, each on one thread
  (#2136, #2137).
- **X: the 56-worker arm's spread is 3.4× the 32-worker arm's** on nine pairs.
- **#1936's laptop gain on the AIR chain's pair update is not visible on this host** (#2018).

**The merged tree's tests.** On `6c1e9ad3` before any timing: the coverage assertion with
`ZEEBRA_REQUIRE_MSOLVE=1` passes (403 of 403); `tests/external_comparands.rs --ignored` 9 of
9; the runner's examples pass; the optimized suite 4,697 of 4,697; the equality corpus passes.
Of the eleven ignored `grobner::external::` live tests four pass: five fail on drivers the
bench host does not have, and two on contracts that are stale and fail at Z0 as well
(#2135). The nightly of 2026-12-14, on `077b4248`, holds all three flips and is green; #2065,
the failure issue of the night before, is still open.
