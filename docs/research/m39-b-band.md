# M39 B: the four-row band (#1607)

**Verdict:** adopted. The clean build re-read passed the gate for the four-row band.

**Status:** re-read 2026-12-05 with every arm built without incremental compilation.
**Adopt**: the off-arm rule passes and every clause of the adoption gate is met (§5). The band is
merged behind `SigF4Options::band`, off by default (PR #1625, `284caa23`); the default is not
flipped here. An earlier read the same day deferred it on a comparison of an incremental build
against a non-incremental Z0; its tables are kept in §3 and §4, marked, and decide nothing.

**Measured at:** §5, the read that decides: `179e9996` (tag `measured/1607-band-clean`, the head
of PR #1625 as merged: `main` at `6fbafce9` plus the band), `examples/m34_matrix`, binary SHA-256
`258621b5dcafa820…`; Z0 `6cf14a21` (tag `measured/1605-z0`), `7131c7610cecd313…`. Both are built
`CARGO_INCREMENTAL=0 cargo build --release --locked` from a `git archive` of the commit in an
empty target directory (Thin LTO, 16 codegen units, `-C target-cpu=x86-64-v3`), rustc 1.99.1,
x86-64. `main` at `6fbafce9` built the same way is `637324c635312f84…`, the binary
[`1626-main-vs-z0.md`](1626-main-vs-z0.md) records for `39a6747c` and `7765e4ae`. §1:
`668d37a9` (tag `measured/1607-screen`), `examples/band_screen`, `51d7d199a115ac7e…`. §3's table
and §4, withdrawn: `12e892f8` (tag `measured/1607-band`), `f7e869068514b29b…`, and `main`
`39a6747c`, `e7a65f498c7c497d…`, both built with `CARGO_INCREMENTAL=1`.

**Mode:** `tools/bench-job` in development mode on the reserved bench host (Threadripper PRO
5995WX), CPUs 8–23, boost clock, arm order rotated. Every figure is a Zeebra ÷ Zeebra ratio paired
inside a repetition (§3–§5) or inside a process (§1); no wall time here is a publication figure.
§1's two sessions are marked void by the clock rule; §5's is not. 2.83 bench hours of the
package's 3.

**Plan:** [`MILESTONE-BAND-ELIMINATION.md`](../MILESTONE-BAND-ELIMINATION.md) §3 (B1), §6.
**Data:** [`research/1607-m39-b/`](../../research/1607-m39-b/README.md).

## Outcome

| Gate | Read | Verdict |
|---|---|---|
| Step 1: the kernel at 1.5× per product on two families, control within 1.03×, stable over five processes | Katsura-12 3.62×, dense MQ-12 4.32×, each within 1.5% over 10 processes; control 0.999–1.001 (§1) | **pass**, in a session the clock rule marks void |
| Step 2: counters and bases equal with the switch on and off | equal in every test (§3) | pass |
| Off arm: switch off against Z0, no row's interval wholly above 1.01 | six BabyBear rows at 0.997–1.008; the highest lower bound is 1.000 (§5) | **pass** |
| Adoption: 1.10× at one worker on two families at 2³¹ − 1 and at KoalaBear | Chandrasekhar-H 1.22, Eco 1.54, Katsura-12 1.53; KoalaBear 1.23, 1.54, 1.55; no read row below 1.17 (§5) | met |
| Adoption: no kernel row slower than 1.02× of Z0 at 1 or 8 workers | lowest is dense MQ-12, 0.987 at one worker and 0.992 at eight; Noon-9 0.996 and 1.010 (§5) | met |
| Adoption: no 64-bit row slower than 1.02× | four rows at 1.001–1.007, and 0.995–0.999 against the switch off in the one binary (§5) | met |
| Adoption: digests | equal on every row and arm | met |

**Verdict: adopt.** No clause fails. The clause that had decided the deferral, the comparison to
Z0 on rows the band never touches, was a build artifact: with both sides built alike, the switch
off is within 1% of Z0 on every row read.

What the verdict rests on, and what it does not:

- **Two families are read on two rows each** (Chandrasekhar-H, Eco) and pass on their own.
  Katsura is read on Katsura-12 only. Katsura-13, Chandrasekhar-H 13, dense MQ-11 and four of the
  eight 64-bit rows were left out before the job ran, to give every cell nine pairs inside the
  hour that was left.
- **KoalaBear stands for BabyBear.** It is the panel's development proxy
  (`research/1424-m37-panel/panel.json`); no BabyBear row was read with the band on.
- **Dense MQ-12 is 1.3% slower with the band on** at one worker, interval wholly below 1.00. The
  gate allows 2% on a kernel row and dense MQ is not one of the families claimed.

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

**The off arm, first read: withdrawn.** Both arms of this table other than Z0 were built with
`CARGO_INCREMENTAL=1`, which the workstation's shells export, and Z0 with `0`. An incremental
`--release` build is 5–18% slower on Noon and on 64-bit rows
([`1626-main-vs-z0.md`](1626-main-vs-z0.md)), so the table measures the build and not the change.
§5 has the off arm that counts. Job `f13fbf073ecf` (§4's job), the six BabyBear rows of
`research/1602-main-vs-z0/chain.py`, 10 pairs a cell. Ratios are arm ÷ arm, above 1 slower:

| Row | Z0 (s) | switch off ÷ Z0 | `main` ÷ Z0 | switch off ÷ `main` |
|---|--:|--:|--:|--:|
| noon-10 | 6.314 | **1.177** (1.168–1.186) | 1.172 (1.166–1.179) | 0.998 (0.993–1.015) |
| noon-9 | 0.880 | **1.096** (1.088–1.102) | 1.087 (1.084–1.111) | 1.006 (0.987–1.014) |
| gen-chandrasekhar-h-12 | 3.123 | 1.025 (1.003–1.030) | 1.012 (1.003–1.022) | 1.008 (0.999–1.013) |
| katsura-12 | 1.508 | 0.987 (0.983–0.996) | 0.997 (0.991–1.007) | 0.990 (0.982–1.002) |
| eco-12 | 0.979 | 1.015 (1.007–1.020) | 1.010 (1.001–1.016) | 1.004 (1.002–1.011) |
| mq-full-11-s0 | 0.916 | 1.029 (1.010–1.044) | 1.025 (1.011–1.049) | 0.994 (0.978–1.013) |

- Read as built, Noon-10's and Noon-9's intervals lie wholly above 1.01 and the change was held
  back. `main` at `39a6747c`, built the same incremental way, is the same distance from Z0, and
  the two incremental builds agree within 1% on every row.
- A first off-arm job (`01c1dcc285ee`, two arms) was void: 52 of 108 attempts off the clock while
  a build ran. Its records are kept (`offarm-void.jsonl.gz`) and nothing is quoted from it.

BabyBear rows were read with the switch off only.

## 4. Step 3, first read: withdrawn

**Every `band` and `off` figure in this section is from the incremental build** (`f7e869068514…`)
against a non-incremental Z0. The 64-bit and Noon misses below are that build's, and the gains
are understated by it. §5 replaces the section; it is kept as the record of what was read.

Read from the head of PR #1625 before it merged. Job `f13fbf073ecf`: 850 attempts, 31 flagged by the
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
  primes, so how much of that is the incremental build's (2.5% on BabyBear, above) is not known.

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

## 5. The re-read: both sides built alike

One job, `a8ff779ddc94`: 704 attempts, 2 flagged by the clock rule and left out, session not
void, 53 minutes, no compile on the host while it ran. Three arms at one worker and three at
eight: `z0`; `off`, the band's binary with default arguments; `band`, the same binary with
`--band`. Every cell has 10 or 11 pairs. A cell is median (95% paired-bootstrap interval), pairs.

**The off arm**, BabyBear, one worker, `off` ÷ `z0`, above 1 slower:

| Row | Z0 (s) | switch off ÷ Z0 |
|---|--:|--:|
| noon-10 | 6.292 | 1.006 (0.998–1.010), 11 |
| noon-9 | 0.877 | 0.998 (0.991–1.008), 11 |
| gen-chandrasekhar-h-12 | 3.107 | 1.003 (0.996–1.018), 11 |
| katsura-12 | 1.508 | 1.008 (0.994–1.013), 11 |
| eco-12 | 0.981 | 0.997 (0.982–1.002), 10 |
| mq-full-11-s0 | 0.917 | 1.003 (1.000–1.014), 10 |

No interval lies wholly above 1.01, so the rule passes and PR #1625 merged with the switch off.

**One worker**, `z0` ÷ `band`, above 1 faster:

| Family | Row | 2³¹ − 1: Z0 (s) | Z0 ÷ `band` | KoalaBear: Z0 ÷ `band` |
|---|---|--:|--:|--:|
| Chandrasekhar-H | gen-chandrasekhar-h-11 | 0.658 | 1.177 (1.162–1.181), 11 | 1.189 (1.171–1.194), 11 |
| | gen-chandrasekhar-h-12 | 3.141 | 1.264 (1.251–1.275), 11 | 1.275 (1.258–1.290), 11 |
| | **geometric mean** | | **1.220** | **1.231** |
| Katsura | katsura-12 | 1.515 | 1.527 (1.512–1.552), 11 | 1.550 (1.540–1.576), 11 |
| Eco | eco-12 | 0.970 | 1.433 (1.424–1.441), 11 | 1.433 (1.426–1.459), 11 |
| | eco-13 | 6.082 | 1.656 (1.648–1.665), 11 | 1.657 (1.648–1.662), 11 |
| | **geometric mean** | | **1.540** | **1.541** |
| dense MQ | mq-full-12-s0 | 6.210 | 0.987 (0.982–0.995), 11 | not read |
| Noon | noon-9 | 0.904 | 0.996 (0.994–1.003), 11 | not read |

- **Chandrasekhar-H and Eco pass at both primes on two rows each**: geometric mean at 1.10× or
  better, no row below 1.00×. Katsura-12 is 1.53× and 1.55×, one row.
- The gains are larger than §4 read (1.14 and 1.51 there), as an incremental build on one side
  would make them.

**The kernel rows** at 2³¹ − 1, above 1 faster:

| Row | Z0 ÷ `band`, 1 worker | Z0 ÷ `band`, 8 workers | Z0 ÷ `off`, 8 workers | `off` ÷ `band`, 8 workers |
|---|--:|--:|--:|--:|
| eco-13 | 1.656 (1.648–1.665) | 0.997 (0.988–1.001) | 0.998 (0.994–1.003) | 0.999 (0.993–1.005) |
| katsura-12 | 1.527 (1.512–1.552) | 1.003 (0.991–1.010) | 0.992 (0.979–1.008) | 1.005 (1.002–1.026) |
| gen-chandrasekhar-h-12 | 1.264 (1.251–1.275) | 1.011 (0.991–1.020) | 1.000 (0.994–1.014) | 1.005 (0.997–1.014) |
| mq-full-12-s0 | 0.987 (0.982–0.995) | 0.992 (0.982–0.997) | 0.999 (0.989–1.018) | 0.980 (0.978–1.004) |
| noon-9 | 0.996 (0.994–1.003) | 1.010 (0.994–1.013) | 1.005 (0.990–1.013) | 1.004 (0.998–1.012) |

- **No kernel row is slower than 1.02× of Z0** at either count. Noon-9 with the switch off at one
  worker is 1.001 (1.000–1.010).
- **Chandrasekhar-H 12 at eight workers is 1.011 against Z0 and 1.005 against the switch off.**
  §4's 0.961 was the incremental build. The adaptive engine takes the parallel cascade above one
  worker and the band does not reach it, so 1.00 is what the row should read.
- **Dense MQ-12 keeps a small loss with the band on**: 0.987 at one worker and 0.992 at eight
  against Z0, both intervals wholly below 1.00, and 0.980 against the switch off at eight with
  an interval that reaches 1.004. It is inside the 2% the gate allows. Its cause was not looked
  for; the `band_min_sparse_percent` guard is meant to keep dense batches out of the sweep.

**The 64-bit guard**, 2⁶⁴ − 59, one worker, above 1 faster. `off` and `band` are one binary,
which is the re-read #1488 asks for before a 64-bit miss counts:

| Row | Z0 (s) | Z0 ÷ `band` | Z0 ÷ `off` | `off` ÷ `band` |
|---|--:|--:|--:|--:|
| gen-chandrasekhar-h-11 | 0.795 | 1.003 (0.995–1.010) | 1.007 (0.998–1.010) | 0.997 (0.994–1.004) |
| katsura-12 | 2.463 | 1.006 (0.995–1.011) | 1.005 (0.998–1.011) | 0.997 (0.991–1.004) |
| eco-12 | 1.314 | 1.001 (0.998–1.008) | 1.001 (0.999–1.009) | 0.999 (0.990–1.004) |
| noon-9 | 0.919 | 1.007 (1.001–1.015) | 1.010 (1.005–1.014) | 0.995 (0.991–1.002) |

No row is slower than Z0. Basis digests are equal across the six arms on every row of the job.

## 6. Open

- **The default.** Adoption is this note's verdict and the flip is integration's (#1610), which
  confirms on the untouched BabyBear rows.
- **Rows the re-read left out**: Katsura-13 (2.01× in §4's withdrawn read), Chandrasekhar-H 13,
  dense MQ-11 (0.967 in §4, from the incremental build, so unknown) and the 64-bit rows
  Chandrasekhar-H 12, Eco-13 and dense MQ-11 and 12.
- **Dense MQ-12's 1.3%** with the band on, unattributed.
- **`m34_matrix --engine adaptive` does not report `band_rows`** (the `sig` arm does), so that
  the sweep ran in the `band` arm is read from the times and from the tests, not from the job.
- Step 1's sessions are void by the clock rule. The ratios are paired inside a process and the
  least over 24 processes is 2.54×, but no session of the screen was clean.
- The step without intrinsics was tested for equality and not timed in the engine.
- The tests were run at `12e892f8`, before the rebase over research-only commits; PR CI ran on
  the rebased head.
