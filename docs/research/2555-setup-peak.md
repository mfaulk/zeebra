# #2555: the team setup's peak on the AIR chain, and Katsura-12 at 8 workers

**Verdict:** adopted. The setup of a wide input on the caller's team (#2475) had each member allocate the copies it built, and glibc gives a thread its own arena: the caller could free those buffers later and never allocate from the space they left. With the caller allocating and the members filling, the AIR chain's basis at 8 workers peaks at 0.996–1.000 of Z0 at heights 1–4 (from 1.107–1.174) and runs at 0.434, 0.381, 0.393 and 0.364 of Z0, which is faster than the first final tree's 0.494, 0.439, 0.450 and 0.414, with the digests unchanged. `katsura-12@babybear` at 8 workers reads 0.999 [0.994, 1.004] on the new tree and 1.017 [1.012, 1.025] on the first final tree, 27 pairs each in one job: no engine change is the cause. The first final tree's last step, a change to the point probe that the row never runs, moved the row by 1.019, and this change, also off the row's route, moved it back.
**Measured at:** the new tree `b921a3f318a8a5b4b9fec226f36b9d8e1ad5a1b1` (tag `measured/2555-setup-peak`; `m34_matrix` SHA-256 `43428bd5782c4a7999f4ef628f164328fe681505669a8937fc6fec4810ae630e`), which is `main` at `0522c7320b73` with this change; beside Z0 `4d6333aef628e448ea94102e3d7349cbfdd85b01` (tag `v0.11.0`, `13aef68b…441b`) and M46's first final tree `7dcccdebefd01479da403b18bd819ea952634f3f` (`ea81fd79…59b7`). §2's other arms are the pinned binaries of `main` at `228a1463a001`, `0c7f205a158c`, `4110063b4b67` and `fe51d5a6e842`, #2518's branch at `17ea5556d969`, and the first final tree with #2523 picked onto it, `888cf436bd6a` (tag `measured/2555-final-nocensus`, `bf9e44c8…e19b`). Every binary is a `--release --locked` build from a `git archive` of its commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.
**Machine and mode:** the bench host (Threadripper PRO 5995WX, 64 cores in 8 CCDs), 2026-12-28, `tools/bench-job` publication mode, unattended under the drain, CCDs 1 and 2 reserved, 8 workers on CPUs 8–15, arms rotated one place a repetition, no retries. No attempt had a compiler on the machine, and none was flagged. §1's arena experiment is a development run of the pinned binaries, unpinned, and reads memory only.
**Records:** [`research/2555-setup-peak/`](../../research/2555-setup-peak/README.md); every figure of §2 and §3 is in its generated `tables.md`.
**Issue:** #2555, from M46's integration read (#2460; its note `m46-i-integration.md` is on that read's branch, draft #2579) against plan §4 of [`MILESTONE-WORKING-CORES.md`](../MILESTONE-WORKING-CORES.md).

## 1. What the team setup held

The first final tree's binary on the AIR chain's basis at height 1, 8 workers, peak resident size by `/usr/bin/time` (a development run; the figure is memory, not time):

| Binary | `MALLOC_ARENA_MAX` | Peak (MiB) |
|---|---|--:|
| Z0 | unset | 2,355 |
| Z0 | 1 | 2,356 |
| first final tree | unset | 2,624 |
| first final tree | 2 | 2,422 |
| first final tree | 1 | 2,349 |
| new tree | unset | 2,350 |

- **The memory was free and out of reach, not held.** With one arena the first final tree has Z0's peak. glibc's allocator gives each thread an arena, and a freed block returns to the arena it came from. #2475's team members allocated each generator's monic copy (a hash table) and each basis element's sorted terms. Once the team had been joined, the calling thread freed those buffers as the run replaced them, into arenas it does not allocate from; its own allocations then came from new pages. The serial setup had allocated the same buffers in the caller's arena, where the run reused them.
- **The change.** The calling thread allocates each table and each term vector at its final size, and the member that claims an element writes into it (`team::map_seeded`, `MultivariatePolynomial::with_room_for` and `copy_from`). What a member still allocates is the sort's scratch, under a tenth of an element at these widths, and it frees that itself before it exits.
- **Tested** by `tests/f4_team_setup_memory.rs`: on a 16 MiB input set up by four workers, the three spawned members requested 45.1 MB before the change, and now request under a quarter of the input's bytes. `ordered_insert`'s existing test holds the team's basis equal to the serial one.
- **Not changed:** the point probe's two passes (#2517) return their rows from team members in the same way. The AIR chain's point task read a peak ratio of 1.001 on the integration read, so they are left.

## 2. Katsura-12 at BabyBear, 8 workers: the bisect

The row runs the signature engine (`route: Signature`) on every arm. Nine pairs an arm in one job (`18f56b96bad2`), the engine's `call_ns`, each arm beside Z0 and beside the arm before it:

| Arm | What it adds to the arm before | ÷ Z0 [95%] | ÷ the arm before [95%] |
|---|---|--:|--:|
| `main` at `228a1463` | #2476, R's rules, off by default | 0.994 [0.979, 0.996] | |
| `main` at `0c7f205a` | #2466 (the cascade census and its marks), #2472, #2508 | 1.008 [1.002, 1.014] | 1.018 [1.012, 1.029] |
| #2518 at `17ea5556` | the second lane alone | 0.983 [0.973, 0.987] | 0.972 [0.961, 0.979] |
| `main` at `4110063b` | #2475, #2513, #2514, #2515 | 0.989 [0.982, 0.994] | 1.006 [1.002, 1.014] |
| `main` at `fe51d5a6` | #2525, R's rules become the defaults | 0.998 [0.987, 1.006] | 1.010 [1.002, 1.017] |
| first final tree `7dcccdeb` | #2517 (the point probe on the team) and #2539 (a comment) | 1.018 [1.006, 1.021] | 1.019 [0.997, 1.023] |
| first final tree less the census | #2523 picked onto it | 1.012 [0.999, 1.021] | 1.000 [0.990, 1.007] |

- **The largest step up is a change the row does not run.** #2517 edits the point probe (`solve_zero_dimensional.rs`, `first_point.rs`, `transform/propagation.rs`, `specialization.rs`) and makes one function of F4 visible to it; the basis task on the signature route calls none of it. The tree before it is inside the gate at 0.998.
- **The census marks are not the cause.** The step that brought them in reads 1.018, the second lane then took 0.972, and removing the instrument from the first final tree reads 1.000 [0.990, 1.007]. #2523 stays staged for its own reason (the instrument leaves with its study), not for this row.
- **R's defaults read 1.010 [1.002, 1.017]** on nine pairs, and W's last four builds 1.006. Neither is separated here from the 1.019 that an unrelated change produced, so neither is attributed.

## 3. The new tree

Nine pairs a row on the AIR chain (`7dabfe95c0c2`), 27 on Katsura-12 beside the first final tree (`a39b1637e63b`), three on M40's other 23 guard rows (`f5830d9887a3`), all at 8 workers:

| Row | Pairs | Z0 (s) | New (s) | New ÷ Z0 [95%] | Worst pair | Times faster | Peak, Z0 / new (GiB) | Peak ratio, median / worst |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `babybear/poseidon2-air-chain-1` | 9 | 0.602 | 0.260 | 0.434 [0.431, 0.436] | 0.437 | 2.30 | 2.31 / 2.30 | 0.999 / 1.000 |
| `babybear/poseidon2-air-chain-2` | 9 | 2.589 | 0.985 | 0.381 [0.377, 0.384] | 0.386 | 2.62 | 8.39 / 8.37 | 0.997 / 0.997 |
| `babybear/poseidon2-air-chain-3` | 9 | 5.181 | 2.037 | 0.393 [0.391, 0.396] | 0.398 | 2.54 | 14.68 / 14.68 | 1.000 / 1.000 |
| `babybear/poseidon2-air-chain-4` | 9 | 11.202 | 4.079 | 0.364 [0.361, 0.367] | 0.368 | 2.75 | 31.75 / 31.63 | 0.996 / 0.996 |

| Row | Arm | Pairs | Z0 (s) | Arm (s) | Arm ÷ Z0 [95%] | Worst pair |
|---|---|--:|--:|--:|--:|--:|
| `babybear/katsura-12` | first final tree | 27 | 0.360 | 0.365 | 1.017 [1.012, 1.025] | 1.040 |
| `babybear/katsura-12` | new tree | 27 | 0.360 | 0.359 | 0.999 [0.994, 1.004] | 1.027 |

The other 23 guard rows, new ÷ Z0: lowest 0.917 (`babybear/mq-full-12-s0`), median 0.996, highest 1.011 [1.001, 1.016] (`babybear/eco-13`); none is over 1.02. Their worst median peak ratio is 1.030 and their worst pair 1.047, and each has one basis digest.

- **The peak gate holds on all four AIR rows**, and the clock is better than the first final tree's on each: the run reuses the setup's buffers where it had been faulting in new pages. Heights 1 and 2 are 2.30 and 2.62 times faster than Z0, where *Successful* asks for 2; one basis digest a row.
- **Katsura-12 is inside the gate on the new tree with its whole interval**, and the first final tree's binary reads 1.017 beside it in the same job, as it read 1.021 and 1.018 in the two jobs before; new ÷ first final tree is 0.983 [0.979, 0.987]. The two differ on this row's route by nothing: this change is F4's setup of a wide input, and `main` between them is polynomial and transform work. The reading belongs to a build, not to a change, and a gate at 1.02 on a 0.36 s row is inside what a rebuild moves.

## 4. Hours

| Job | Id | Attempts | Child wall (s) | Hours |
|---|---|--:|--:|--:|
| `katsura-12-bisect` | `18f56b96bad2` | 72 | 46 | 0.01 |
| `air` | `7dabfe95c0c2` | 72 | 1,252 | 0.35 |
| `katsura-12` | `a39b1637e63b` | 81 | 52 | 0.01 |
| `guards` | `f5830d9887a3` | 138 | 538 | 0.15 |
| **All** | | 363 | **1,887** | **0.52** |

Two builds (the first final tree less the census, and the new tree) ran before their jobs with `bench-job quiet-needed` at 1 and are not child wall of a measurement. The bound was two hours.

## 5. Not read

- The cause inside the first final tree's binary (code placement is the likely one, not shown): a third build of the same commit would say whether the reading follows the commit or the build.
- Any worker count but 8, and the scored cells of C. The integration read retakes those on the tree it freezes.
- Whether R's defaults cost this row 1% (§2).
