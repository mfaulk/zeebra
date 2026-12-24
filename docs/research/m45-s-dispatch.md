# M45 S: the pinned adoption read of the two bilinear dispatch rules (#2275)

**Verdict:** adopted: R1 `bilinear_conventional` passes every gate and should be on by default; R2 `sparse_bilinear_conventional` stays opt-in, losing one fired cell. Neither rule fires on any of M40's 24 guard rows at 1, 8 or 32 workers. R1 fires on the 13 overdetermined Kipnis–Shamir rows and is within 1.10 of the faster forced route on all 39 cells (worst 1.022, a 0.036 s call), 4.6× to over 234× faster than the dispatcher without it. R2 is within 1.10 on 51 of 52 fired cells and loses `bilinear-7x7-s3-m17-d50@babybear` at one worker 2.10× (6.52 s against the signature route's 3.09 s). With both rules on, no guard cell moved more than 1.010 against the same binary or 1.015 against Z0, and every row returned one basis digest from every arm.
**Status:** read done, 2026-12-24. M45 package S, slice S-dispatch. This note changes no default and deletes nothing: the flip and R2's disposition are #2277's.
**Measured at:** the S tree `dc6cdf8892a8ada8ceb8f403dddd7a98cdca1bd0` (tag `measured/m45-s-tree`), `m34_matrix` SHA-256 `e252f5efbadf732d6206c0e29b7c3227f347fec58f2b16eadb46883db9fe2b2c`, against Z0 `7c194615dbc4f5d875fb2a78a1a71ddc3fdb3922` (tag `measured/2161-final`), `m34_matrix` `15273c653ba9271fd4b7ece9b631dfbfdee45973d9f70e471308a4885489aa5a`; both `--release`, from the pinned store, neither built here. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-24, `tools/bench-job` **publication mode** on reserved CCDs 1–4 (CPUs 8–39), an attempt on the first *w* CPUs with the SMT siblings idle. The route census of §1.2 is a development run that solves nothing.
Records: [`research/2275-dispatch-rules/`](../../research/2275-dispatch-rules/) (`records.jsonl.gz`, `tables.md`; jobs `1b4d78f903ea`, `94a947edacad`, `ca7201738645`, `440abc3c590b`, `f61dc1c154a5`, `cacefb73bc76`, `8dfdec8c9004`, `0bda976b9fe4`).
**Issue:** #2275; plan [`MILESTONE-DEFAULTS-AND-LEADS.md`](../MILESTONE-DEFAULTS-AND-LEADS.md) §3 S and §4; baseline [`m45-a-baseline.md`](m45-a-baseline.md). The rules are from [`1850-square-bilinear.md`](1850-square-bilinear.md), [`1850-minrank-dispatch.md`](1850-minrank-dispatch.md), [`1858-sparse-bilinear-dispatch.md`](1858-sparse-bilinear-dispatch.md) and [`1858-sparse-bilinear-refit.md`](1858-sparse-bilinear-refit.md).

## 1. Declared before any attempt

`research/2275-dispatch-rules/plan.py` and six manifests under `jobs/` were pushed to the draft
pull request (`488b6275`) before the first attempt. Two jobs were declared later, each before it
ran: `guard-reread` after the guard pass (`f4d7c78e`) and `r1-rest` when `r1` was cancelled
(`abcfdf83`); both are in §1.5.

### 1.1 The binaries

Every `off`, `f4`, `r1`, `r2` and `both` arm is one binary, the S tree's `m34_matrix`
(`e252f5ef…`), under different flags. `z0` is Z0's (`15273c65…`). Both came from the pinned store
(`tools/pinned_store.py`) and neither was built here.

- **A rule is a flag.** `--bilinear-conventional` and `--sparse-bilinear-conventional` set the
  `SignatureTuning` switches of the same names and nothing else. Neither has a `--no-` form; both
  options default to off, so `off` passes no flag.
- **The forced signature route is the `off` arm.** The S tree's binary is built without
  `research-sigf4`, so it has no `--engine sig`. `--route-only` reads `Signature` for `off` on
  every rule row at 1, 8 and 32 workers (§1.2), so on these rows the dispatcher with both rules
  off starts on the signature route with the team and budgets the dispatcher gives it. #1858's
  reads used the same arm. It is not #1803's forced arm.
- **`off` can still end on conventional F4.** On nine rows the signature route passed its row or
  live-byte budget and the call fell back (§2.4). The time of such an attempt is the signature
  attempt plus the fallback: what a caller gets today with no rule, and never the faster forced
  route of its cell.
- **`f4`** is `--engine f4`, conventional F4 forced with the caller's options: the route both
  rules send a row to.

### 1.2 The route census (nothing is solved)

`routes.py` runs `m34_matrix --route-only` on every row under `off`, `r1`, `r2` and `both` at 1, 8
and 32 workers (`routes.tsv`, 732 cells; a development run with no reservation and no timing).

| Rows | `r1` moves | `r2` moves |
|---|---|---|
| M40's 24 guard rows | none | none |
| 13 overdetermined Kipnis–Shamir rows | all 13, to `Shipping(Bilinear)` | 11, to `Shipping(SparseBilinear)`; not `m6-n6-k4-r3-s1` (13 variables, under the floor of 14) or `m7-n7-k6-r4-s1` (21 generators in 18 variables, 7/6, under 6/5) |
| `gen-phosphorylation-7@p31` | no: the generator-count clause holds it | no |
| 14 seeded sparse rows the refit was fitted on | none | all 14 |
| 9 seeded sparse rows held out from the refit | none | one, `bilinear-6x8-s6-m21-d150` |

- **Neither rule fires on a guard row**, at any of the three counts. Package A inferred this from
  the rows' shapes ([`m45-a-baseline.md`](m45-a-baseline.md) §7); this is the run. All 24 read
  `Signature` under every arm, and none is bilinear.
- Each rule's moves are the same at 1, 8 and 32 workers. With both flags a Kipnis–Shamir row
  keeps the reason `Bilinear`, which is checked first.

### 1.3 Rows

- **Guards.** M40's 24 (13 at BabyBear, 11 at 2⁶⁴ − 59), the files M44 I's guard job read, from
  the pinned store by hash.
- **Kipnis–Shamir.** The 13 rows of M43 R's read, 13 to 26 variables: six shapes #1850's rule
  was fitted on and seven held out. `tools/minrank_corpus.py catalog` wrote them again at M43 R's
  revision, and each file's bytes hash to the SHA-256 M43 R's manifests recorded.
- **`gen-phosphorylation-7@p31`,** the row that failed the rule as first fitted: M43 R's own
  copy, by its recorded hash.
- **Seeded sparse bilinear.** `benchmark_systems::bilinear` at BabyBear, affine and planted, 14
  and 16 variables. #1858's instrument timed these rows in its own process and wrote no catalog.
  `sparse_rows.rs` makes the instrument's generator call on the S tree's library and prints the
  generator text; `rows.py` wraps it as a `corpus-instance-v1` record and takes a row only when
  `--route-only` reads the variables, generators, terms, monomials and both variable sums that
  #1858's records hold for it. 23 of 23 matched. 14 are the fitted rows the refit fires on
  (#1858's note counts 17 cells a count: three rows were read twice); nine are its held-out set.
- All 37 rule rows are in the pinned store (`inputs.json`).

### 1.4 Jobs, arms, repetitions

Publication mode, CCDs 1–4 reserved, arms rotated one place a repetition. Every rule attempt has
`--wall-s 120`; the harness stops it 10 s later and the job at 150 s.

| Job | Rows | Workers | Arms | Repetitions |
|---|---|---|---|--:|
| `guards` | the 24 guard rows | 1, 8 | `z0`, `off`, `both` | 3 |
| `r1` (cancelled at attempt 83 of 393) | 13 Kipnis–Shamir | 1, 8, 32 | `f4`, `r1`; `off` on the nine whose signature route M43 R saw finish inside 20 s; `r2` at 1 and 8 | 3 |
| `r1-rest` (added, §1.5) | the same | 1, 8, 32 | the same, with `r2` on the 11 rows it fires on | 3 |
| `r1-slow` | the four other Kipnis–Shamir rows | 1, 8, 32 | `f4`, `r1`, `off` | 1 |
| `r1-small` | `gen-phosphorylation-7@p31` | 1, 8, 32 | `off`, `r1`, `f4` | 15 |
| `r2` | the 15 seeded rows R2 fires on | 1, 8 | `f4`, `r2`, `off` | 3 |
| `r2-heldout` | the eight held-out seeded rows R2 leaves | 1, 8 | `f4`, `r2`, `off` | 1 |
| `guard-reread` (added, §1.5) | two guard rows | 1 | `z0`, `off`, `both` | 6 |

### 1.5 The gate, the budget and what was cut

- **The gate** is the issue's. A rule is **default** when it is within 1.10 of the faster forced
  route on every cell it fires on and the shared `both` arm moves no guard cell by more than 1.02
  on `both ÷ off` and on `both ÷ z0`, with one basis digest a row. Otherwise it is **kept
  opt-in** with the losing cell named, or **removed** if no cell gains 1.05 over `off`.
- **A stop at the 120 s wall is an outcome, not a time.** It enters no ratio and counts as slower
  than any completed attempt of its cell. A cell where neither forced route finishes is unread.
- **No floor for short calls,** as in M43 R: a cell is over 1.10 or it is not, and its seconds are
  printed beside it.
- **Three pairs are descriptive.** No ratio here is a speed claim (plan §4 asks nine pairs on a
  held-out row for one); each is read against the gate's bound only.
- **Budget: 4.3 child-wall hours**, retries included ([`m45-a-baseline.md`](m45-a-baseline.md)
  §5). Read in full at three repetitions the plan came to about 4.8 h. Two cuts brought the
  estimate to 3.43 h, and the two added jobs raised it to 3.95 h; 3.71 h was spent (§2.1):
  1. **The rows R2 does not fire on are read once** (`r2-heldout`). On them `r2` and `off` are
     one route, so the pair says only that the flag costs nothing. This is the cut the budget
     names first, and it saves about 0.66 h.
  2. **The signature route on the four slow Kipnis–Shamir rows is read once** (`r1-slow`). M43 R
     did not see it finish inside 20 s on any of them; three repetitions of a 120 s stop would
     have cost up to 1.2 h for one outcome. `f4` and `r1` keep three repetitions on those rows
     in `r1`, and get a fourth here.
- **R2 is not read at 32 workers**, the reduction the owner accepted on #2271.
- **`guard-reread` was added after the guard pass,** before any rule job had run. On three pairs
  `gen-chandrasekhar-h-14@babybear` at one worker read 1.0203 on `both ÷ z0` (1.030, 1.020,
  1.017) on a route neither rule changes, and a flagged attempt left
  `gen-chandrasekhar-h-11@babybear` at one worker with two pairs. Six more repetitions of the
  three arms on those two cells pool with `guards`, as M43 R re-read its one guard cell over the
  bound. It stopped at its own aggregate wall after 29 of 36 attempts, so the pooled cells hold
  seven or eight pairs and not nine.
- **`r1` was cancelled and declared again as `r1-rest`.** Its `r2` arm also ran on
  `m7-n7-k6-r4-s1`, which R2 does not fire on, so the arm took the signature route there and
  stopped at the wall: 130 s an attempt in a job estimated at 900 s. It was cancelled at its
  second such attempt, 82 completed attempts in. `r1-rest` is `r1` without `r2` on the two
  Kipnis–Shamir rows R2 leaves; its repetitions pool with `r1`'s completed first pass, which is
  why some cells hold four or five pairs.

## 2. Results

Every table is in [`tables.md`](../../research/2275-dispatch-rules/tables.md), written by
`tables.py` from `records.jsonl.gz`. A ratio is the median of the ratios paired by repetition
inside one job; flagged attempts (38 of 1,414, a clock or a busy sibling) are left out of every
figure and listed there.

### 2.1 The ledger

| Job | Id | Attempts | Complete | Stopped at 120 s | Child wall (h) |
|---|---|--:|--:|--:|--:|
| `guards` | `1b4d78f903ea` | 432 | 432 | 0 | 0.979 |
| `r1` (cancelled) | `94a947edacad` | 83 | 81 | 1 | 0.068 |
| `r1-small` | `ca7201738645` | 135 | 135 | 0 | 0.001 |
| `r2` | `440abc3c590b` | 270 | 255 | 15 | 1.409 |
| `r1-slow` | `f61dc1c154a5` | 36 | 29 | 7 | 0.411 |
| `r2-heldout` | `cacefb73bc76` | 48 | 43 | 5 | 0.326 |
| `r1-rest` | `8dfdec8c9004` | 381 | 381 | 0 | 0.227 |
| `guard-reread` (stopped at its budget) | `0bda976b9fe4` | 29 | 29 | 0 | 0.284 |
| | | 1,414 | 1,385 | 28 | **3.71 of 4.3** |

One attempt of `r1` was cut by the cancel and replied nothing. No job was retried.

### 2.2 Guards: both rules on, on rows neither fires on

24 rows at 1 and 8 workers, 48 cells, three pairs each; the two re-read cells hold seven and
eight.

| Ratio | Worst cell | Worst | Cells over 1.02 |
|---|---|--:|--:|
| `both ÷ off`, one binary | `mq-full-12-s0@babybear` at 1 (6.29 s) | 1.010 [1.004, 1.011] | 0 of 48 |
| `both ÷ z0` | `gen-chandrasekhar-h-14@babybear` at 1 (55.1 s), seven pairs | 1.015 [1.013, 1.020] | 0 of 48 |
| `off ÷ z0`, the S tree with no rule | `katsura-12@babybear` at 8 (0.36 s) | 1.020 | 0 of 48 |

- **The flags cost nothing where they do not fire**, which is every guard row.
- **The re-read cell is inside the bound.** On three pairs `gen-chandrasekhar-h-14@babybear` at
  one worker read 1.0203 on `both ÷ z0`; on seven it reads 1.015. It splits as 1.007 for
  `off ÷ z0`, the S tree against Z0, and 1.009 [1.004, 1.013] for `both ÷ off` over eight
  pairs. The census reads one route for `off` and `both` on this row, so the 0.9% is not a
  route change; it is unexplained, under the bound, and on a 55 s call.
- No cell's median peak moved more than 1.10 on any of the three ratios. One pair of
  `gen-chandrasekhar-h-11@babybear` at one worker has a peak ratio of 2.08 (median 1.001).
- Every guard row returned Z0's digest from all three arms.

### 2.3 R1 `bilinear_conventional`

Fires on the 13 Kipnis–Shamir rows at 1, 8 and 32 workers: 39 cells, two to five clean pairs
each.

| | |
|---|---|
| Fired cells within 1.10 of the faster forced route | **39 of 39** |
| Faster forced route | conventional F4 on all 39 |
| Worst `r1 ÷ f4` | 1.022, `minrank-ks-m7-n7-k4-r4-s2@gf32003` at 32 (0.036 s) |
| Worst on a call over one second | 1.003, `minrank-ks-m9-n9-k6-r5-s1@gf31` at 8 (8.28 s) |
| Fired cells gaining 1.05 over `off` | 39 of 39 |
| Smallest gain over `off` | 4.59×, `minrank-ks-m9-n9-k6-r5-s1@gf31` at 1 (24.6 s against 112.9 s; `off` fell back) |
| Smallest gain where `off` stayed on the signature route | 5.56×, `minrank-ks-m6-n6-k4-r3-s1@gf31` at 8 |
| `off` stopped at 120 s | 7 cells: `m7-n7-k6-r4-s1` and `m8-n8-k6-r4-s1` at every count, `m9-n9-k5-r5-s1@m31` at 1; the rule took 0.51 s to 11.7 s there |

- **The rule is conventional F4 on these rows, to the noise.** It has no cell to lose: the route
  it picks is the faster forced route on every one.
- **`gen-phosphorylation-7@p31`, the row the first fit failed, is left alone.** The rule does not
  fire, and `off ÷ r1` over 15 pairs is 1.005 and 1.008 at 1 and 8 workers and 1.023 over nine
  clean pairs at 32 (a 15 ms call). At 32 workers conventional F4 is 1.8× faster than the
  signature route on it (8 ms against 15 ms), with the rule or without.

### 2.4 R2 `sparse_bilinear_conventional`

Fires on 11 Kipnis–Shamir rows, the 14 seeded rows the refit was fitted on and one held-out
seeded row, at 1 and 8 workers: 52 cells, two to four clean pairs each.

| | |
|---|---|
| Fired cells within 1.10 of the faster forced route | **51 of 52** |
| The losing cell | `bilinear-7x7-s3-m17-d50@babybear` at 1: **2.100** [2.085, 2.121], three pairs; rule 6.52 s, conventional F4 6.47 s, signature route 3.09 s |
| The same row at 8 workers | the rule wins: 1.09 s against the signature route's 2.29 s |
| Worst of the other 51 | 1.023, `minrank-ks-m8-n8-k4-r4-s1@gf31` at 8 (0.061 s) |
| Fired cells gaining 1.05 over `off` | 50 of 52: 47 by paired ratio, three more by medians of unpaired jobs (24.6 s against 112.9 s and the like) |
| The two that do not gain | the losing cell (0.476) and the held-out `bilinear-6x8-s6-m21-d150` at 1 (1.008: the two routes tie at 0.54 s) |
| `off` stopped at 120 s | 5 fired seeded cells and 3 fired Kipnis–Shamir cells; the rule took 0.58 s to 51.9 s there |

- **The loss is the one #1858's refit reported** on its development read (1.83, 2.29 s against
  4.20 s). Pinned, it is 2.10. The signature route stays on its route there and is twice as fast
  as conventional F4 at one worker; at eight the order reverses.
- **Held out, where the rule fires** (`bilinear-6x8-s6-m21-d150`): 1.001 at 1 and 0.993 at 8,
  and a 1.83× gain at 8.
- **Held out, where the rule does not fire** (eight seeded rows, one pair each): `off ÷ r2` is
  0.96 to 1.03, one route under two names. The rule is right to stay out on five of them, where
  the signature route is faster at one worker by 2.2× to 4.6×; at eight the two routes are
  within 1.2 of each other on four and the signature route leads 1.6× on the fifth.
- **What the rule misses.** On `bilinear-7x7-s6-m20-d150` conventional F4 is 25× and 33× faster
  than the route the rule leaves the row on (0.58 s against 14.5 s; 0.28 s against 9.2 s), on
  `bilinear-8x8-s6-m23-d150` 6× and 15×, and on `bilinear-8x8-s6-m20-d150` at 8 it finishes in
  64 s where the signature route stops. Among the Kipnis–Shamir rows it leaves
  `m6-n6-k4-r3-s1` (7.4× and 5.6×) and `m7-n7-k6-r4-s1` (signature route stopped; conventional
  F4 11.7 s and 2.5 s). R1 takes both of those. These are coverage, not regret: the gate reads
  the cells a rule fires on.
- **Where `off` fell back.** On five seeded rows the rule fires on, two it leaves and two
  Kipnis–Shamir rows, the signature route passed its row or live-byte budget and the dispatcher
  finished on conventional F4 (`tables.md` lists the cells). Where such an `off` finished on a
  fired cell it is 4.6× to 412× slower than the rule, so the fallback changes no verdict; it
  means the `off` column there is not a signature-route time.

### 2.5 Verification

61 rows completed an attempt (24 guards, 37 rule rows); all 61 returned one basis digest from
every arm at every worker count. `bilinear-8x8-s6-m20-d150` at one worker is unread: all three
arms stopped at 120 s.

## 3. Verdicts

| Rule | Fires on a guard row | Fired cells within 1.10 | Worst fired cell against the faster forced route | Fired cells gaining 1.05 | Worst guard ratio, `both ÷ off` / `both ÷ z0` | Reads as |
|---|---|--:|---|--:|--:|---|
| R1 `bilinear_conventional` | no | 39 of 39 | 1.022 (`minrank-ks-m7-n7-k4-r4-s2@gf32003` at 32, 0.036 s) | 39 of 39 | 1.010 / 1.015 | **default** |
| R2 `sparse_bilinear_conventional` | no | 51 of 52 | **2.100** (`bilinear-7x7-s3-m17-d50@babybear` at 1, 6.52 s) | 50 of 52 | 1.010 / 1.015 | **kept opt-in** |

- **R1 passes every clause of the gate.** #2277 flips it; nothing here does.
- **R2 fails one clause on one cell** and gains everywhere else it fires, so it is kept, not
  removed. Its losing cell is at one worker only. A worker-count clause would be a new rule and a
  new read, and is not proposed here.
- The guard figures are of the shared arm with both rules on. Since neither rule fires on a
  guard row, they bound each rule alone as well as the pair.

## 4. What this read does not say

- **No speed claim.** Two to five pairs a cell, one pair on the cut cells. Every ratio is read
  against the gate's bound; none is a measured speed-up (plan §4 asks nine pairs).
- **R2 is not read at 32 workers** (accepted on #2271). R1 is.
- **The signature route on the four slow Kipnis–Shamir rows and every arm on the eight held-out
  rows R2 leaves have one repetition.** A stop there is one observation.
- **M44's s8014 held-out rows were not timed.** Neither rule's fit used them; the held-out rows
  here are the ones each rule's own note held out.
- **`off` is the dispatcher with no rule, not a forced signature arm** (§1.1). Where it stayed on
  the signature route the two are one; where it fell back the column is slower than a forced
  conventional F4 and was never the faster forced route.
- **`guard-reread` stopped at its aggregate wall** with 29 of 36 attempts; the last repetition
  of `gen-chandrasekhar-h-14` has no `z0`.
- The census, not the timed arms, is what says a rule does not fire on a guard row at 32
  workers; the guards were timed at 1 and 8.
