# A size rule for the FGLM dependence team (#2374)

**Verdict:** pending: the rule is opt-in code, read in development mode only, and its pinned read is #2459. `DependenceTeam::Sized` gives the classical walk's dependence stage a team of up to sixteen where the quotient dimension is at least 1,024, or at least 2,048 over a prime field of 32 bits or fewer, and keeps a smaller walk on the calling thread. On development figures it leaves the two rows that blocked P5 alone, the KoalaBear Poseidon2 R_P = 2 point rows at D = 729: `rule ÷ off` is 0.996–1.001 at 8 and 32 workers on nine pairs, where the team of sixteen as a global default reads 1.069–1.089. A team of sixteen takes a forced walk's call to 0.73 at D = 1,024 and 0.37 at D = 2,048 over the 2^64 − 59 field, and to 0.90 at D = 2,048 and 0.72 at D = 4,096 over BabyBear; under 1,024 over the 31-bit fields it loses. **Not read here, owed to #2459 (§6):** the final rule's own arm on the forced walks, Katsura-13's forced walk (P5's claimed row), and the census on the rule's binary. From the routes `main` takes, the rule fires on no row of the 43 guard, panel and point rows that completes its conversion inside 150 s, and on the two Noon-9 guards under `--task lex`. No default changes here.
**Status:** M46 package R, development read, cut short by publication jobs on the bench host. No preset takes the rule; the flip is one line (§5) and waits for #2459.
**Measured at:** §2 and `tables.md` §3 at `11eecaf2` (binary `cand`, `m34_matrix` SHA-256 `e171b305baf33fdc…`), where the narrow dimension was 4,096; `tables.md` §2 at `cd17ee58` (SHA-256 `d0fd241ae9344b41…`), the final rule; both beside `c5687429` (`main`, binary `base`, SHA-256 `876e25a45978ec85…`), which also took §3's routes. Each is `cargo build --release --locked -j24 --example m34_matrix` with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` in one private target directory. The branch's later commits change an export and documents.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs, 502 GB), **development mode**: `taskset` on the first *w* of CPUs 8–39, no reservation, other sessions compiling on the box. Arms interleaved and rotated one place a repetition, ratios paired by repetition. These are not publication figures.
**Records:** [`research/2374-dependence-team-rule/`](../../research/2374-dependence-team-rule/README.md): `read.py`, `routes-main.tsv`, `ab-first.jsonl.gz`, `ab.jsonl.gz` and every table in [`tables.md`](../../research/2374-dependence-team-rule/tables.md).
**Issues:** #2374; the pinned read is #2459. Plan: [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md) §3 R and §4. What sent P5 back: [`m45-s-combined.md`](m45-s-combined.md) §2.3. P5's claim: [`m45-s-point.md`](m45-s-point.md) §5.

## 1. The rule

`FglmOptions::dependence_team` is `DependenceTeam::Fixed` in every preset: `dependence_workers` threads on every classical walk, which is one. `DependenceTeam::Sized { workers }`, set by `with_sized_dependence_team(16)`, decides by the input:

| Field | The team forms at |
|---|---|
| a prime field of more than 32 bits, or any field whose element takes eight bytes or more | D ≥ 1,024 (`DEPENDENCE_TEAM_DIMENSION`) |
| a prime field whose modulus fits 32 bits (BabyBear, KoalaBear, 2^31 − 1, GF(31)), however it is stored | D ≥ 2,048 (`DEPENDENCE_TEAM_NARROW_DIMENSION`) |

Below its dimension the walk is the serial walk. At or above it the team is the fixed team's: the same crew, the same 50,000-cells-a-member gate on each product, the same lex basis and counters (`test_the_size_rule_gives_a_team_only_to_a_walk_of_its_dimension`). The rule reads only the Wiedemann route's fallback and a forced walk: a conversion that Wiedemann completes never reaches the stage. An explicit `with_dependence_workers(n)` replaces the rule, and the `zeebra` adapter caps the rule's team at the worker budget as it caps a fixed one. `FglmOptions::dependence_workers_at::<F>(D)` is the decision as a function, and `m34_matrix --stages` reports it on the lex task as `fglm.dependence_team`.

The field is told apart by `FiniteField::word_representation`: `U32` is narrow. 2^31 − 1 is held in a `u64` here and is narrow all the same.

## 2. Why the field is in the rule

#2374 proposed gating on the walk's expected work. Dimension alone does not separate the rows: Katsura-10's forced walk over 2^64 − 353 (D = 512, a stage of 0.22 s) gains with a team and Eco-12's over BabyBear (D = 1,024, a stage of 0.27 s) loses. What differs is the cost of a cell. The serial stage at D = 1,024 takes 1.29 s over 2^64 − 59 and 0.27 s over BabyBear. The team form adds a forward substitution on the calling thread, a third of the serial work again, and a hand-off a job, and neither shrinks with the cell.

The read at `11eecaf2`, with the narrow dimension at 4,096 (`tables.md` §3), has the team of sixteen as a fixed count beside the rule. It ran with the box near idle. `team16 ÷ off`, the call, median [least, greatest] (pairs):

| Row | Field | D | Workers | `team16 ÷ off` |
|---|---|--:|--:|---|
| the two blocking rows, point task | KoalaBear | 729 | 8 | 1.069 [1.066, 1.078] (9), 1.069 [1.065, 1.076] (9) |
| | | | 32 | 1.089 [1.066, 1.116] (9), 1.084 [1.071, 1.160] (9) |
| `eco-12@babybear`, forced walk | BabyBear | 1,024 | 16 | 1.091 [1.042, 1.117] (5) |
| `bilinear-4x12-s1@babybear`, default route | BabyBear | 1,820 | 8 | 0.967 [0.940, 0.993] (3) |
| `katsura-12@babybear`, forced walk | BabyBear | 2,048 | 16 | 0.897 [0.858, 0.958] (5) |
| `katsura-13@babybear`, forced walk | BabyBear | 4,096 | 16 | 0.722 [0.699, 0.763] (3) |
| `eco-12@w59`, forced walk | 2^64 − 59 | 1,024 | 16 | 0.731 [0.695, 0.765] (5) |
| `katsura-12@w59`, forced walk | 2^64 − 59 | 2,048 | 16 | 0.366 [0.348, 0.381] (5) |

The blocking rows reproduce #2277's pinned 1.067–1.092. Over the narrow fields the team loses up to D = 1,024 and gains from 1,820, so the narrow dimension moved from 4,096 to 2,048, the lowest dimension with five pairs under 1. Over the wide field it gains at both dimensions read.

Two probes, not reads, on derived records: Eco-12 at 2^31 − 1, which this crate holds in a `u64`, has a serial stage of 0.40 s at D = 1,024 and 0.44–0.46 s with the team; at 32003, 0.28 and 0.39–0.43 s. So the modulus and not the element's size is what the rule reads. `dependence_stage_count --read` on Katsura-10 over 2^64 − 353 (D = 512) has the stage at 0.85 of the serial stage's with sixteen and with eight; the wide dimension is left at 1,024, where two fields were read, and 512 is a refinement #2459 can take.

## 3. Where the rule fires

The census on the rule's own binary at 1, 8 and 32 workers was not taken (§6). What exists is the route `main` takes: `m34_matrix --task lex --stages` on the `base` binary at 8 workers with a 150 s wall, untimed, on M40's 24 guards, M45's 12 panel rows and seven more from #2276's point read (`routes-main.tsv`, `tables.md` §1). The rule's decision is derived from the route, the dimension and the modulus; it is not the binary's reply. A guard's own task is `gb`, which runs no conversion, so the rule cannot fire on a guard as the guards are read.

| Outcome | Rows | Which |
|---|--:|---|
| Wiedemann completes; the stage never runs | 22 | the Eco, Katsura, Chandrasekhar 11–13 and dense MQ 11–13 rows, Poseidon2 R_P = 2 at Goldilocks, Katsura-13 at 2^64 − 353 |
| the walk at D = 1 | 9 | planted MQ and the AIR chain |
| the walk under the rule's dimension | 3 | the two blocking rows (D = 729, KoalaBear); `bilinear-4x12-s1@babybear` (D = 1,820) |
| refused at D = 59,029 | 2 | Noon-10 |
| **fires**: Wiedemann fails `NonCyclicProjection` and the walk starts at D = 19,665 | 2 | `noon-9@babybear`, `noon-9@w59`; neither finishes in 150 s |
| unknown: stopped before a route was known | 5 | Chandrasekhar-14, dense MQ-14, MinRank q = 8, the two Poseidon2 R_P = 3 rows |

## 4. The rule's arm

`rule ÷ off`, the call, at `11eecaf2` (`tables.md` §3): 0.998 and 1.000 at 8 workers and 1.001 and 0.996 at 32 on the blocking rows, nine pairs each, with `off ÷ base` at 0.998–1.009; 0.738 [0.678, 0.765] on `eco-12@w59` and 0.375 [0.350, 0.382] on `katsura-12@w59`, five pairs; 0.766 [0.742, 0.776] on `katsura-13@babybear`, three pairs. One answer a row on every arm.

At the final rule, `cd17ee58`, the read was stopped by a publication job after the blocking rows and part of the wide ones (`tables.md` §2), beside load averages near 30. On the blocking rows `rule ÷ off` is 0.980–1.009 with pairs from 0.917 to 1.083, and `team16 ÷ off` 1.067–1.139. Those rows decide the same way on both binaries (D = 729 is under both narrow dimensions), so the quiet read above is the better figure. `katsura-12@babybear` under the rule's own arm at 2,048 was not read: §2's `team16` column is the same code path with the same team.

## 5. The flip, and the arms for #2459

Making the rule the default is one line in `FglmOptions::recommended()` (`src/grobner/fglm/options.rs`):

```rust
dependence_team: DependenceTeam::Sized { workers: 16 },   // was DependenceTeam::Fixed
```

`test_no_preset_sizes_the_dependence_team_by_rule` and `the_conversion_defaults_are_on_and_each_has_an_escape` (`m34_matrix`) pin today's default and change with it. `--no-dependence-team` is already the escape.

For the combined read, on one binary:

| Arm | Flags |
|---|---|
| `off` | none (or `--no-dependence-team`) |
| `rule` | `--sized-dependence-team` |
| `team16`, the default #2376 took back | `--dependence-workers 16` |
| the forced walk, on either | `--conversion classical --border-ceiling 64G` with `--task lex` |

Rows: the two KoalaBear point controls at 8 and 32 workers (`--task point`, #2277's command line), where the rule must read as `off`; `conv-katsura-13@wide64` forced walk at 16 and 32, the claim; `katsura-12@babybear` forced walk, the narrow dimension's own row; and a Noon-9 guard under `--task lex` if a pair is affordable.

## 6. Not read, owed to #2459

Publication jobs held the bench host from 21:54Z on 2026-12-26, and the read was ended on the coordinator's decision. With `BASE` and `CAND` the two `m34_matrix` binaries (`CAND` at this PR's merge or later) and the box quiet:

```sh
R="python3 research/2374-dependence-team-rule/read.py"
$R ab wide    --base BASE --cand CAND   # eco-12@w59 (D = 1,024), katsura-12@w59 (2,048): forced walk, 16 workers, 5 pairs
$R ab narrow  --base BASE --cand CAND   # eco-12, katsura-12, katsura-13 at BabyBear (1,024, 2,048, 4,096): forced walk, 16 workers
$R ab held    --base BASE --cand CAND   # bilinear-4x12-s1@babybear (1,820), default route, 8 workers
$R ab k13     --base BASE --cand CAND   # conv-katsura-13@wide64, default route (Wiedemann), 16 workers
$R ab k13walk --base BASE --cand CAND   # the same row's forced walk at 16 and 32 workers: P5's claim
$R census --cand CAND > census.tsv      # the rule's reply at 1, 8 and 32 workers, 43 rows, about 40 minutes, untimed
```

Every attempt is `m34_matrix --catalog RECORD --id ROW --workers W --task lex --stages --engine adaptive --live-budget-mb 68720 --matrix-side 100000000 --conversion-mb 68720 --conversion-dimension 40000 --wall-s 1740` plus the arm's flags of §5 (`--task point` on the blocking rows). The script takes `taskset` CPUs itself and exits 75 beside a publication job; a pinned read would put the same arms in a `bench-job` manifest.

## 7. Limits

- **Development figures.** No reservation. The seconds are not to be quoted, and the final-rule rows are noisy.
- **Noon-9 was not read.** It is the one row here whose default conversion reaches the walk at a dimension the rule fires on, and one pair is likely over 20 minutes.
- **No default-route row fires and completes.** Every firing row read is a forced walk, as in M45. The rule's value on a default route is the fallback rows: a declined or failed Wiedemann attempt at D ≥ 1,024, or 2,048.
- **#2134 stands.** The team of sixteen is slower with 32 CPUs than with 16; the rule does not size the team by the CPU count.
- **Between the dimensions read.** Narrow fields were read at 729, 1,024, 1,820, 2,048 and 4,096; wide ones at 1,024 and 2,048, with a probe at 512. The wide dimension at 4,096 rests on M45's Katsura-13.
