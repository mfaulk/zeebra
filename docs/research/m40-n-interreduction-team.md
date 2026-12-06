# M40 N: final interreduction on the team (#1655)

**Status:** STATUS_LINE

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
on CPU 8 and eight on 8–15, 2026-12-06 UTC. 11 repetitions, arms rotated. SESSION_LINE

**Plan:** [`MILESTONE-SERIAL-STAGES.md`](../MILESTONE-SERIAL-STAGES.md) §3 (B4), §4 (package N),
§6 (N's go rule and adoption, the off-arm rule, the one-worker guard), §8.
**Data:** [`research/1655-m40-n/`](../../research/1655-m40-n/README.md); every figure of §3 is
in its generated [`tables.md`](../../research/1655-m40-n/tables.md).

## Outcome

OUTCOME_TABLE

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

GUARD_SECTION

## 4. Budget

BUDGET_SECTION

## Reproduce

`research/1655-m40-n/README.md`.
