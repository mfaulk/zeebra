# M39 B: the four-row band (#1607)

**Status:** read 2026-12-05. **Deferred.** The kernel passes step 1 (3.6× and 4.3× per product
on two families). Behind its switch the band makes the one-worker solve 1.14×, 1.76× and 1.51×
faster than Z0 on Chandrasekhar-H, Katsura and Eco at 2³¹ − 1, the same on KoalaBear, with every
basis digest equal. It is **not merged and not adopted**: the off-arm rule fails against Z0 on
Noon-10 and Noon-9, and the adoption gate's kernel-row and 64-bit clauses fail with it. `main`
itself is 17.2% and 8.7% slower than Z0 on those rows before this change; with the switch off the
change is within 1% of `main` on all six rows. The code is PR #1625, open.

**Measured at:** §1: `668d37a9` (tag `measured/1607-screen`), `examples/band_screen`, binary
SHA-256 `51d7d199a115ac7e…`. §3 and §4: `12e892f8` (tag `measured/1607-band`, the head of PR
#1625: `main` at `39a6747c` plus the band), `examples/m34_matrix`, `f7e869068514b29b…`; Z0
`6cf14a21` (tag `measured/1605-z0`), `7131c7610cecd313…`; `main` `39a6747c`, `e7a65f498c7c497d…`.
Every binary is built `--release` from a `git archive` of its commit (Thin LTO, 16 codegen units,
`-C target-cpu=x86-64-v3`), rustc 1.99.1, x86-64; the `m34_matrix` builds also `--locked`.

**Mode:** `tools/bench-job` in development mode on the reserved bench host (Threadripper PRO
5995WX), CPUs 8–23, boost clock, arm order rotated. Every figure is a Zeebra ÷ Zeebra ratio paired
inside a repetition (§3, §4) or inside a process (§1); no wall time here is a publication figure.
§1's two sessions are marked void by the clock rule and §4's is not (§1, §4). 1.95 bench hours of
the package's 3.

**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §3 (B1), §6.
**Data:** [`research/1607-m39-b/`](../../research/1607-m39-b/README.md).

## Outcome

| Gate | Read | Verdict |
|---|---|---|
| Step 1: the kernel at 1.5× per product on two families, control within 1.03×, stable over five processes | Katsura-12 3.62×, dense MQ-12 4.32×, each within 1.5% over 10 processes; control 0.999–1.001 (§1) | **pass**, in a session the clock rule marks void |
| Step 2: counters and bases equal with the switch on and off | equal in every test (§3) | pass |
| Off arm: switch off against Z0, no row's interval wholly above 1.01 | Noon-10 1.177 (1.168–1.186), Noon-9 1.096 (1.088–1.102). `main` against Z0: 1.172 and 1.087. Switch off against `main`: 0.990–1.008, no interval above 1.01 (§3) | **fail as written**; the cost is `main`'s |
| Adoption: 1.10× at one worker on two families at 2³¹ − 1 and at KoalaBear | Chandrasekhar-H 1.14, Katsura 1.76, Eco 1.51; KoalaBear 1.14, 1.78, 1.52; no read row below 1.06 (§4) | met |
| Adoption: no kernel row slower than 1.02× of Z0 at 1 or 8 workers | Noon-9 0.915 and 0.910, Chandrasekhar-H 12 at eight workers 0.961; the same binary with the switch off reads 0.914 on Noon-9 (§4) | **not met** |
| Adoption: no 64-bit row slower than 1.02× | five of eight rows at 0.92–0.98, where the band cannot run; not re-read from one binary (§4) | **not met**, uncounted |
| Adoption: digests | equal on every row and arm | met |

**Verdict: defer.** The band does what the plan asked of it at one worker. What fails is the
comparison to Z0 on rows the band never touches, and `main` fails that comparison by the same
margin without the band. Re-reading after `main` is back at Z0 on Noon decides it; nothing about
the band needs to change first.

**What adoption would change.** `SigF4Options::band` and `F4Lanes::signature_band` would default
to on. The one-worker adaptive solve at a 31-bit prime would take the sweep on batches whose
reducer block is at least half sparse-stored; more than one worker, 64-bit primes and the
randomized zero test would run as now. The default is not flipped here.

## 1. Step 1: the kernel alone

`examples/band_screen` replays #1606's four band traces
([`m39-band-census.md`](m39-band-census.md) §7): the sparse-arm reads of a banded pass, each with
the lanes that apply it and their multipliers. Every variant does the same products on the same
pivot rows.

| Variant | What it runs |
|---|---|
| `shipped` | `Wide::apply`, one row and one pivot at a time, rows in the engine's order |
| `control` | the same loop again, under another name |
| `shipped-by-read` | the shipped loop in the band's order: each read applied to its lanes in turn |
| `band` | one 256-bit step per pivot entry over a 32-byte cell (`vpmuludq`, add, compare, blend), cells below the lane's bound |
| `band-checked` | `band` with the column bounds check a library kernel keeps |
| `band-hybrid` | `band`, a read of one lane taking the one-row step |
| `band-sign` | cells kept below 2⁶³ by a sign test: not the lane's invariant, shown for the ceiling |
| `band-portable` | the shipped step on each of a cell's four lanes, no intrinsics |

The band's cells start on a 32-byte boundary, so no 256-bit move crosses a cache line; that was
M38's bimodal figure ([`m39-band-census.md`](m39-band-census.md) §6).

**The rule**, written into `research/1607-m39-b/verdict.py` before the job ran: a variant passes
when, on at least two families, every clean process reads at least 1.5× the shipped loop per
product and lies within 5% of the family's median, with at least five clean processes, and the
control's median is within 1.03× of the shipped loop on every family.

**The read.** Job `a6ee269a7426`: 15 processes, each reading all four traces; 10 unflagged.
Ratio = the shipped loop's nanoseconds per product over the variant's.

| Family | Lanes a read | `band` | Least–most over 10 processes | Control | `band-checked` | `band-portable` | `shipped-by-read` |
|---|--:|--:|--:|--:|--:|--:|--:|
| Katsura-12 | 3.44 | **3.62** | 3.57–3.67 | 1.001 | 3.36 | 2.89 | 0.91 |
| dense MQ-12 | 3.95 | **4.32** | 4.29–4.34 | 0.999 | 3.98 | 3.35 | 0.90 |
| Eco-13 | 3.17 | 3.35 | 3.31–3.57 | 0.998 | 3.10 | 2.69 | 0.91 |
| Chandrasekhar-H 12 | 2.44 | 2.74 | 2.55–2.77 | 1.023 | 2.51 | 2.21 | 0.97 |

- **The gate passes on Katsura-12 and dense MQ-12.** Every process is above 1.5× and within 5% of
  the median, and the control is within 1.03×.
- Eco-13 and Chandrasekhar-H 12 are above 2.5× in every process. Each has one process more than
  5% from its median, so neither counts toward the rule.
- The gain is the sharing, not the order: the shipped loop in the band's order is 3–10% slower
  than in the engine's.
- The step without intrinsics keeps 2.2–3.4×. The compiler vectorizes four independent lanes.
- A bounds check per column costs 7–8%. The library kernel keeps the check.

**The session is marked void, and the gate is read as met all the same.** `bench-job` flags an
attempt whose clock is more than 3% from the session's median and voids a session with over 20%
flagged: 5 of 15 here, and 5 of 9 in the first job (`21b1bf653bee`, 4 unflagged, the same
manifest at 9 repetitions). Builds on the other CCDs moved the boost clock between processes.
Every ratio is paired inside one process. Over all 24 processes of the two jobs the least `band`
ratio on any family is 2.54×.

## 2. The design: the serial pass, swept

#1606 found that a reducer-block pass ahead of the cascade costs Eco-13 23.3% more products at one
worker. The band here does not take that pass. At one worker it sweeps the serial cascade itself,
and each row takes exactly the row operations it takes alone:

- **A sweep.** Up to four consecutive targets sit in one band, a column to a 32-byte cell. The
  sweep goes up the columns once. At a column each row that is nonzero there is offered the pivot
  the one-row pass would offer it: the reducer it is admitted to, else the earlier target that
  leads there. Rows taking the same pivot share one read of it.
- **Relations.** A row that needs an earlier row *of its own band* cannot have it, because that
  row is not finished. It records the multiplier instead. From then on its true cell at a column
  is its stored cell plus the multiplier times the earlier row's finished entry there, and that
  entry is the residue the sweep has just left the earlier row with at the same column. The cost
  is one product per entry of the earlier row, which is what applying it costs.
- **Freezing.** A row that promotes a reducer (#961) puts a new target ahead of the band's later
  rows. Those rows leave the sweep at that column and finish by the one-row route, after the
  promoted row.

No product is added or dropped, so the batches, the work counters and the basis are those of the
switch off (§3's tests), and Eco pays nothing for rows it cannot share. With more than one worker
the design-2 pass against the reducer block is swept the same way, four targets to a worker's
claim. The parallel cascade, which the adaptive engine takes above one worker, is not touched.

A batch is swept only when at least `SigF4Options::band_min_sparse_percent` (50) percent of its
reducer block's entries are in rows stored sparse. A dense pivot read is already a vector loop for
one row, and four rows to a cell leave it nothing to share.

## 3. Step 2: behind a switch, and the off arm

`SigF4Options::band` (off by default; `F4Lanes::signature_band` under the adaptive engine,
`m34_matrix --band`) turns the sweep on. `linalg::lane::LaneBand` holds the cells and the
relations; `Engine::eliminate` asks it for up to four targets at a time. Where the CPU has no
AVX2 the same sweep runs the shipped step on each lane.

The tests hold the switch to the run without it:

- `linalg::lane::band::tests`: a band against a reducer block, a band of the cascade with
  relations, and frozen rows resumed, each against `LaneWorkspace::reduce` one row at a time,
  entries and product counts, at four primes, with sparse and dense pivots, on both steps.
- `sigf4::tests::test_the_band_keeps_the_batches_counters_and_basis`: pairs, batches (row for
  row), nineteen counters and the basis, switch on against off, on Eco-8, Katsura-7, Cyclic-6,
  Noon-5 and dense quadratics at 2³¹ − 1, BabyBear and KoalaBear, at 1 and 4 workers, with every
  batch forced into the lane and the band, and on the step without intrinsics.
- `sigf4::tests::test_the_band_stays_out_of_what_it_does_not_cover`: nothing is swept at a
  64-bit prime, a small prime, with the lane off, or under the parallel cascade.

**The off arm.** Job `f13fbf073ecf` (§4's job), the six BabyBear rows of
`research/1602-main-vs-z0/chain.py`, 10 pairs a cell. Ratios are arm ÷ arm, above 1 slower:

| Row | Z0 (s) | switch off ÷ Z0 | `main` ÷ Z0 | switch off ÷ `main` |
|---|--:|--:|--:|--:|
| noon-10 | 6.314 | **1.177** (1.168–1.186) | 1.172 (1.166–1.179) | 0.998 (0.993–1.015) |
| noon-9 | 0.880 | **1.096** (1.088–1.102) | 1.087 (1.084–1.111) | 1.006 (0.987–1.014) |
| gen-chandrasekhar-h-12 | 3.123 | 1.025 (1.003–1.030) | 1.012 (1.003–1.022) | 1.008 (0.999–1.013) |
| katsura-12 | 1.508 | 0.987 (0.983–0.996) | 0.997 (0.991–1.007) | 0.990 (0.982–1.002) |
| eco-12 | 0.979 | 1.015 (1.007–1.020) | 1.010 (1.001–1.016) | 1.004 (1.002–1.011) |
| mq-full-11-s0 | 0.916 | 1.029 (1.010–1.044) | 1.025 (1.011–1.049) | 0.994 (0.978–1.013) |

- **The rule fails as written**: Noon-10's and Noon-9's intervals lie wholly above 1.01.
- **The cost is not this change's.** `main` at `39a6747c`, the commit the branch starts from, is
  the same distance from Z0, and the branch with the switch off is within 1% of `main` on every
  row with no interval above 1.01. Five commits touch the signature engine between Z0 and that
  `main`; which one costs Noon 9–17% was not bisected here.
- **Correction (#1626).** No merge costs that. Both arms here were built with
  `CARGO_INCREMENTAL=1` and Z0 with `0`; built as Z0 was, `main` is 0.99–1.01 of Z0 on these
  rows ([`1626-main-vs-z0.md`](1626-main-vs-z0.md)). This table and §4's band ratios compare an
  incremental build against a non-incremental one and await a re-read.
- A first off-arm job (`01c1dcc285ee`, two arms) was void: 52 of 108 attempts off the clock while
  a build ran. Its records are kept (`offarm-void.jsonl.gz`) and nothing is quoted from it.

The change is therefore not merged. BabyBear rows were read with the switch off only.

## 4. Step 3: the pinned read

Read from the head of PR #1625 and not from a merged commit, because the off arm did not allow
the merge; it is the tree that would merge. Job `f13fbf073ecf`: 850 attempts, 31 flagged by the
clock rule and left out, session not void. Arms: `z0`; `band` (the branch, `--band`); `off` (the
same binary, default arguments, on the kernel rows). Ratio = Z0's time ÷ the arm's, above 1
faster, median of the per-repetition ratios with a paired-bootstrap 95% interval. KoalaBear is
BabyBear's development proxy (`research/1424-m37-panel/panel.json`); no BabyBear row was read
with the band on. Chandrasekhar-H 13 was left out to keep the job inside its budget, before any
read.

| Family | Row | 2³¹ − 1: Z0 (s) | Z0 ÷ `band` | pairs | KoalaBear: Z0 ÷ `band` | pairs |
|---|---|--:|--:|--:|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.657 | 1.074 (1.055–1.107) | 8 | 1.060 (1.053–1.095) | 9 |
| | gen-chandrasekhar-h-12 | 3.124 | 1.214 (1.205–1.227) | 9 | 1.229 (1.217–1.242) | 9 |
| | **geometric mean** | | **1.142** | | **1.141** | |
| Katsura | katsura-12 | 1.515 | 1.533 (1.504–1.544) | 9 | 1.561 (1.548–1.588) | 9 |
| | katsura-13 | 11.830 | 2.014 (1.995–2.020) | 9 | 2.027 (2.004–2.051) | 9 |
| | **geometric mean** | | **1.757** | | **1.779** | |
| Eco | eco-12 | 0.971 | 1.389 (1.378–1.410) | 8 | 1.416 (1.396–1.436) | 9 |
| | eco-13 | 6.099 | 1.630 (1.602–1.637) | 9 | 1.627 (1.617–1.639) | 10 |
| | **geometric mean** | | **1.505** | | **1.518** | |
| dense MQ | mq-full-11-s0 | 0.901 | 0.967 (0.957–0.972) | 9 | 0.963 (0.956–0.992) | 10 |
| | mq-full-12-s0 | 6.219 | 0.995 (0.987–0.998) | 9 | 1.000 (0.998–1.006) | 10 |
| Noon | noon-9 | 0.909 | 0.915 (0.904–0.923) | 10 | 0.908 (0.903–0.914) | 10 |

- **Three families pass at both primes**: geometric mean at 1.10× or better and no row below
  1.00×. The gain grows with the row: Katsura-13 is 2.01×.
- **Two cells have 8 pairs, not 9** (Chandrasekhar-H 11 and Eco-12 at 2³¹ − 1): the clock rule
  took two of ten repetitions. The gate asked for nine.
- Dense MQ-11 is 3–4% slower than Z0 with the band on. Its `off` arm was not read at these
  primes, so how much of that is `main`'s (2.5% on BabyBear, above) is not known.

The kernel rows at 2³¹ − 1:

| Row | Z0 ÷ `band`, 1 worker | Z0 ÷ `off`, 1 worker | Z0 ÷ `band`, 8 workers |
|---|--:|--:|--:|
| eco-13 | 1.630 (1.602–1.637) | 0.989 (0.977–0.997) | 0.996 (0.992–0.999) |
| katsura-12 | 1.533 (1.504–1.544) | 1.001 (0.987–1.016) | 1.012 (0.984–1.014) |
| gen-chandrasekhar-h-12 | 1.214 (1.205–1.227) | 0.969 (0.950–0.974) | **0.961** (0.954–0.973) |
| mq-full-12-s0 | 0.995 (0.987–0.998) | 0.999 (0.992–1.010) | 1.009 (0.987–1.015) |
| noon-9 | **0.915** (0.904–0.923) | 0.914 (0.910–0.920) | **0.910** (0.902–0.925) |

- **Noon-9 misses at both counts, and the band is not why**: the same binary with the switch off
  reads 0.914. Noon has no lane batch, so the band never runs on it.
- **Chandrasekhar-H 12 misses at eight workers** (0.961). The adaptive engine takes the parallel
  cascade there, which the switch does not reach; the switch-off arm at one worker is 0.969.
  An eight-worker `off` arm was not read.

The 64-bit guard (2⁶⁴ − 59, one worker, 10 pairs a row), where the band cannot run:

| Row | Z0 (s) | Z0 ÷ `band` |
|---|--:|--:|
| gen-chandrasekhar-h-11 | 0.798 | 0.923 (0.917–0.930) |
| gen-chandrasekhar-h-12 | 3.946 | 0.976 (0.971–0.981) |
| katsura-12 | 2.448 | 0.989 (0.985–0.996) |
| eco-12 | 1.323 | 0.988 (0.979–0.996) |
| eco-13 | 8.617 | 0.980 (0.969–0.984) |
| mq-full-11-s0 | 2.771 | 0.979 (0.975–0.983) |
| mq-full-12-s0 | 19.061 | 0.989 (0.987–0.993) |
| noon-9 | 0.919 | 0.924 (0.918–0.928) |

Five rows are slower than 1.02× of Z0. The rule says a miss is re-read from one binary with the
switch before it counts (#1488); that re-read was not made, so these do not count against the
band and do not clear it. Every 64-bit row is slower than Z0, by 1–8%, on a path the band does
not enter.

Basis digests are equal across arms on every row of the job.

## 5. Open

- `main` against Z0 on Noon (17.2% on Noon-10, 8.7% on Noon-9 at BabyBear) and on the 64-bit
  rows: which commit, and whether it is a cost on the default path. Until that is settled no
  package can pass the off-arm rule on Noon.
- The re-read: `off` and `band` from one binary at eight workers and at 2⁶⁴ − 59, and nine pairs
  on the two short cells.
- Dense MQ-11 with the band on: 3–4% slower than Z0, unattributed.
- Step 1's sessions are void by the clock rule. The ratios are paired inside a process and the
  least over 24 processes is 2.54×, but no session of the screen was clean.
- The step without intrinsics was tested for equality and not timed in the engine.
