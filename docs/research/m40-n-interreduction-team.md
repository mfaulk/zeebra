# M40 N: final interreduction on the team (#1655)

**Verdict:** adopted. Final interreduction runs on the existing worker team.

**Status:** read 2026-12-06; **adopted** under plan §6. N's go rule passed on paper (§1:
final interreduction 1.48×, bookkeeping 1.34–1.41× on A's table), so final interreduction was
built. With `SigF4Options::interreduction_team` on, dense MQ's 8-worker call is **1.423×** Z0's
(MQ-11 1.372×, MQ-12 1.475×). Every kernel row is faster at 8 workers (1.040–1.475×), none is
slower at one (1.000–1.009), and the off-arm rule passes. The switch was merged off and then turned
on at `F4Options::recommended()` and in `SigF4Options::default()`, off at `baseline()`, as S, E and
P's were at adoption.

**Measured at:** the build `c2f53f8d` (tag `measured/1655-interreduction-team`), `m34_matrix`
SHA-256 `f81cc7326366efa80e74796fe06becc44d8e9c92b25fc514c1cbcc7b1416172a`, against Z0 `ddee8418`
(tag `measured/1651-z0`), `m34_matrix` SHA-256
`e8119a5108db94c17036d8da4f537bf18f90a06775fac6df1a2dd56c03d07f0b`, the binary package A
published. The build is a `git archive` of `c2f53f8d` in an empty target directory with
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0 cargo build --release --locked --example m34_matrix`,
rustc 1.99.1 (plan §6, the build rule). §1's go rule is arithmetic on two notes and measures
nothing.

**Mode:** `tools/bench-job` in dev mode, job `e2e4d7ed0c90`, submitted `--unattended` and started
by the drain, CPUs 8–23 of the Threadripper PRO 5995WX under a CCD-scoped reservation, one worker
on CPU 8 and eight on 8–15, 2026-12-06 UTC. 11 repetitions, arms rotated: 440 attempts, 51
flagged, all by the clock rule, mostly at one worker; not void. The corrective iteration, job
`1fc12b3adb75`, is `z0` and `team` at one worker on the five kernel rows only, 11 repetitions:
110 attempts, none flagged. Every figure is from unflagged attempts, paired within a job.

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B4), §4 (package N),
§6 (N's go rule and adoption, the off-arm rule, the one-worker guard), §8.
**Data:** [`research/1655-m40-n/`](../../research/1655-m40-n/README.md); every figure of §3 is
in its generated [`tables.md`](../../research/1655-m40-n/tables.md).

## Outcome

| Question | Answer |
|---|---|
| Go rule (§1) | Passes on both stages: final interreduction 1.48× on dense MQ-12's 8-worker call, bookkeeping 1.34× (bound A) to 1.41× (D) on Chandrasekhar-H 13's. Final interreduction is built |
| The build (§2) | Each minimal element's sweep and build on the team, blocks of seeds in output order; behind `SigF4Options::interreduction_team`, off. Basis and every counter equal on and off at 1, 2, 4 and 8 workers over four fields |
| Off-arm rule (§3) | Passes: `off` ÷ `z0` 0.992–1.005 on the six BabyBear rows, no interval wholly above 1.01 |
| Dense MQ at 8 workers | 1.423× geometric mean (bar 1.05×): MQ-11 1.372×, MQ-12 1.475× |
| Kernel rows at 8 workers | Eco-13 1.040×, Katsura-13 1.071×, Chandrasekhar-H 13 1.073×, dense MQ-12 1.475×, Noon-9 1.128× |
| Kernel rows at 1 worker | 1.000–1.009 (guard 1/1.02 = 0.980) |
| Digests | Equal across all arms on every row |
| Peak RSS at 8 workers | 1.03–1.17× Z0's; Eco-13 the most. N's gate has no memory bar |
| Disposition | **Adopt**: `Closes #1655`. Off by default |
| Bench | 69.1 of 90 minutes: 52.1 for the read, 17.0 for the corrective iteration |

## 1. The go rule, on paper

N's go rule: #1638's bound, applied to package A's stage table, is at least 1.10× on the
8-worker call on its family's kernel row. The bounds are fractions of each stage's one-thread
seconds ([`1638-serial-stage-census.md`](1638-serial-stage-census.md) §3 and §5, laptop counts at
`0bf2ea14`). The seconds are A's 8-worker table at Z0 with the band on
([`m40-a-z0.md`](m40-a-z0.md) §6; `research/1651-m40-a/stage-tables.md` §3, job `b4dc57804ec3`).
The call at the bound is the call less the stage's seconds times one minus the bound.

| Stage, kernel row | call@8, s | stage@8, s | bound | stage at the bound, s | call at the bound, s | on the call |
|---|--:|--:|--:|--:|--:|--:|
| Final interreduction, dense MQ-12 | 2.586 | 0.972 | A 0.138 | 0.134 | 1.748 | **1.48×** |
| | | | B 0.128 | 0.124 | 1.738 | 1.49× |
| Bookkeeping, Chandrasekhar-H 13 | 8.897 | 3.683 | A 0.389 | 1.433 | 6.647 | **1.34×** |
| | | | B 0.369 | 1.359 | 6.573 | 1.35× |
| | | | C 0.306 | 1.127 | 6.341 | 1.40× |
| | | | D 0.299 | 1.101 | 6.315 | 1.41× |

Both stages clear 1.10×. Final interreduction bounds higher under every variant, so it is the one
build. On package T's table, before the band, #1638 read the two level (1.44× and 1.39–1.47×).
The band shortened dense MQ's call and left its interreduction where it was. Posted on #1655 and
#1650 before any code was written.

## 2. The build

`SigF4Options::interreduction_team` (off by default) and its mirror under `Adaptive`,
`F4Lanes::signature_interreduction_team`; `m34_matrix --interreduction-team`.

`Engine::interreduce_in_columns` sweeps each minimal element's tail against the closure's rows
as they were built. No sweep reads another's result (#1638 §2). With the switch on and more than
one worker, the seeds in output order are cut into blocks (`max(seeds / 16, 16 × workers)` seeds
each). Before each block, the rows whose leads lie left of the block's first lead are freed, as
the serial sweep frees them seed by seed. Then the block's seeds are swept and built on the team,
one workspace a worker, each worker taking the next seed. The rows come back in output order. The
closure, the column order and the 31-bit lane's conversion stay on the calling thread. The live
budget is checked after each block against the same peak the serial sweep counts, so a budget
refuses the team sweep where it refuses the serial one.

Tests, written first (`src/grobner/sigf4/interreduce.rs`):

- the basis, as polynomials and as columns, and every work counter equal with the switch on and
  off at 1, 2, 4 and 8 workers, in the field and in the 31-bit lane, on small siblings of the
  kernel rows (Katsura, Eco, Noon, dense quadratics) at 2³¹ − 1, BabyBear, KoalaBear and
  2⁶⁴ − 59; the team is used above one worker and only there;
- a budget the sweep exceeds refuses it on and off alike, with the same fallback basis;
- the dispatcher's mirror reaches the signature engine, off by default; the example's flag
  reaches the adaptive route.

What it costs: up to a block of reduced rows and one workspace a worker are live beside the
matrix. A block's rows are freed only when the next block starts.

## 3. The read

Every arm is `m34_matrix --engine adaptive`: `z0` is Z0's binary; `off` and `team` are this
build's, with default arguments and with `--interreduction-team`; `-w8` is the same at eight
workers. A ratio is the median of the per-repetition ratios over the repetitions both arms
completed unflagged, with a paired-bootstrap 95% interval, and the pairs.

**The off-arm rule** (BabyBear, one worker, `off` ÷ `z0`, above 1 slower). No interval lies
wholly above 1.01: **passes**.

| Row | Z0, s | `off` ÷ `z0` |
|---|--:|--:|
| noon-10 | 6.063 | 1.005 (0.985–1.013), 10 |
| noon-9 | 0.838 | 0.998 (0.990–1.009), 10 |
| gen-chandrasekhar-h-12 | 2.280 | 0.992 (0.980–1.012), 9 |
| katsura-12 | 0.959 | 0.997 (0.982–1.005), 8 |
| eco-12 | 0.643 | 0.993 (0.968–1.000), 7 |
| mq-full-11-s0 | 0.937 | 1.002 (0.993–1.015), 7 |

**Dense MQ, the family's 8-worker call** at 2³¹ − 1 (`z0-w8` ÷ `team-w8`, above 1 faster). The
bar is 1.05× with no row below 1.00×: **met**, geometric mean **1.423×**.

| Row | Z0 at 8, s | `z0-w8` ÷ `team-w8` | `off-w8` ÷ `team-w8`, one binary | peak RSS, `team-w8` ÷ `z0-w8` |
|---|--:|--:|--:|--:|
| mq-full-11-s0 | 0.516 | 1.372 (1.364–1.381), 11 | 1.366 (1.350–1.380), 10 | 1.030 |
| mq-full-12-s0 | 2.637 | 1.475 (1.455–1.487), 11 | 1.460 (1.443–1.476), 11 | 1.097 |

Dense MQ-12's 1.475× is the bound's 1.48× (§1) read: its interreduction, 0.97 s of a 2.64 s call
at Z0, runs at about the bound's fraction of itself on eight workers.

**Every kernel row at 8 workers** is faster with the switch on: Eco-13 1.040×, Katsura-13
1.071×, Chandrasekhar-H 13 1.073×, dense MQ-12 1.475×, Noon-9 1.128× (intervals in
`tables.md`). The one-binary control `off-w8` ÷ `team-w8` agrees on each row to within 0.015,
and `off-w8` reads Z0's time (0.992–1.008). **Peak RSS** at 8 workers is 1.03–1.17× Z0's, Eco-13
highest at 1.173×: a block of reduced rows and eight workspaces are live beside the matrix (§2).
N's gate sets no memory bar; S's 1.10× bar would not be met on Eco-13 and Katsura-13 (1.139×).

**The one-worker guard** (`z0` ÷ `team`, above 1 faster), the first read's and the corrective
iteration's pairs together, each pair within its job. No kernel row is slower than 1.02× of Z0:
**met**.

| Row | Z0 at 1, s | `z0` ÷ `team` |
|---|--:|--:|
| eco-13 | 3.459 | 1.009 (1.006–1.014), 19 |
| katsura-13 | 5.707 | 1.005 (0.997–1.010), 20 |
| gen-chandrasekhar-h-13 | 10.932 | 1.005 (1.001–1.008), 20 |
| mq-full-12-s0 | 6.202 | 1.007 (1.005–1.011), 19 |
| noon-9 | 0.857 | 1.000 (0.990–1.002), 17 |

At one worker the switch takes the serial sweep, so this is the off arm on the kernel rows.

**Why there was a corrective iteration.** `read.py` declared, before any data, a floor of nine
clean pairs per gated ratio. In the first read the clock rule flagged 51 attempts, 45 of them at
one worker, and the guard cells kept 6–9 pairs (Noon-9 6). The plan sets no such floor, but it
was declared, so the corrective iteration re-read only those cells (110 attempts, none flagged).
After it the guard cells hold 17–20 pairs and the 8-worker cells 9–11.

**One change to `read.py` after the read.** As first written, the floor's count also took in the
off arm's ratios, as M39's `research/1607-m39-b/read.py`, which it copies, does. The off-arm
cells hold 7–10 pairs (eco-12 and mq-full-11-s0 at 7). The script now reports the two rules'
least pairs apart, and gates adoption on the adoption ratios. The threshold did not move. The
off-arm rule sets no floor, and its medians are 0.992–1.005, so no row's point estimate is near
1.01. The change is recorded here because it turned the script's last line from "not met" to
"met".

## 4. Budget

1.5 hours were assigned (plan §8). Used **69.1 minutes**:

| Job | What | Started | Ended | Minutes |
|---|---|---|---|--:|
| `e2e4d7ed0c90` | the off arm and the pinned read, 440 attempts | 04:56:53 | 05:49:00 | 52.1 |
| `1fc12b3adb75` | the corrective iteration, 110 attempts | 08:24:17 | 08:41:14 | 17.0 |

The corrective job waited 2.6 hours in the drain's queue behind #1354, #1602 and #1649's
publication jobs. 20.9 minutes are returned.

## 5. What is left

- The switch is off at every preset. Plan §4 makes package D the only writer of the
  dispatcher's defaults and integration (I) the read that confirms them; turning
  `F4Lanes::signature_interreduction_team` on is theirs.
- Peak RSS rises 3–17% at 8 workers. A block holds up to `max(seeds / 16, 16 × workers)` reduced
  rows beside the matrix. Smaller blocks would free the matrix sooner, for more team launches.
  Not measured.
- The 31-bit interreduction lane (`interreduction_lane`, #1571) composes with this switch (#1638
  §3: 0.17 × 0.206 of the stage on dense MQ-12). Both are tested together (§2); the pair is not
  read.

## Reproduce

`research/1655-m40-n/README.md`.
