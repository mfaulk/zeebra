# Build time: where a release build of the milestone harness goes (#1462)

**Verdict:** adopted. The milestone harness builds a narrower set of shapes.

**Measured at:** `0d33ead8` (the baseline) and `54885936` (tag `measured/1462-shapes`: the same tree
with the harness's shape list narrowed), 2026-12-03. Bench host: Threadripper PRO 5995WX, 64 cores,
128 threads, 502 GiB. rustc 1.99.1, mold 2.40.4, `cargo build -j24`, a private target directory on
`/buildcache`, no compiler wrapper. The machine was shared and nothing was pinned or reserved: other
sessions built throughout. Each build waited for a 1-minute load below 6 before it started, and
every row gives the load before and after it.
**Across profiles:** §1 sets `dev`, `ci-release` and `release` build times side by side; that
comparison is the subject. The runtime ratios of §4 are between two builds of one profile
(`profile=release; opt-level=3; lto=thin; codegen-units=16`).
**Scripts and records:** [`research/1462-build-time/`](../../research/1462-build-time/README.md).

## Summary

A cold `cargo build --release --example m34_matrix -j24`, the harness every milestone read is built
from:

| build | wall | CPU | the example's own unit | binary |
|---|---:|---:|---:|---:|
| before, `CARGO_INCREMENTAL=1` (what the workstation's shells export) | 595 s, 585 s | 67 CPU-min | 507 s, 500 s | 263 MB |
| before, `CARGO_INCREMENTAL=0` | 501 s, 519 s | 61 CPU-min | 419 s, 428 s | 258 MB |
| after, `CARGO_INCREMENTAL=0` | **387 s, 393 s** | 47 CPU-min | 308 s, 311 s | 189 MB |
| after, `CARGO_INCREMENTAL=1` | 445 s | 52 CPU-min | 361 s | not kept |

So 6.5 minutes where it was 8.5, and 7.4 minutes where a shell that exports `CARGO_INCREMENTAL=1`
got 9.8. One change does it: `m34_matrix` compiled every engine for 265 (field, variable count)
shapes and now compiles 201 (§3.1). No profile setting changed, so no figure taken under `release`
becomes incomparable, and the runtime of the shapes that remain did not move (§4).

**Where the time goes.** Not in the library (77 s) and not in the link (under 3 s). The example's
own unit is 419 s of the 501 s, and it is monomorphization: the harness dispatches over 12 fields
and 22 variable counts, the engines are generic over both, and generic code is compiled in the crate
that instantiates it. The binary holds 166,977 functions that are 722 distinct ones with the generic
arguments erased, an even 10–12 MB per variable count. More jobs do not help: 120 s of the unit is
on one thread, and the LLVM stages wait on a few very large codegen units (§2).

What each lever bought, on the cold harness build at `CARGO_INCREMENTAL=0`:

| lever | build time | runtime | verdict |
|---|---|---|---|
| Build 201 shapes, not 265 | 501, 519 s to 387, 393 s (−24%); CPU −22%; binary −27% | 1.000 to 1.010 on five rows over 18 to 33 paired rounds (§4) | **adopted** |
| `CARGO_INCREMENTAL=0` for a cold build | 595, 585 s to 501, 519 s (−14%) | none: already the rule for a measured binary | **documented**; no code |
| `CARGO_INCREMENTAL=1` for the edit loop | harness rebuild after a library edit 510 s to 220 s, and 383 s to 176 s after the change; `--lib` 76 s to 30 s | not for a measured binary | **documented**; no code |
| `codegen-units` 64 or 256 | 501 s to 482 s, 483 s (−4%) | not read: rejected on build time | rejected |
| `lto = false` (ThinLTO inside each crate only) | 501, 519 s to 536 s (slower) | not read: rejected on build time | rejected |
| `-j48`, alone and with 256 units | 501, 519 s to 498 s; narrowed tree 387, 393 s to 377 s (−3%) | none; 256 units not read | nothing to gain |
| Linker | already mold on the release path; the link is under 3 s | none | nothing to gain |
| Debug info | `release` carries none | none | nothing to gain |

What is left is the cost of one shape, about 1.5 s of wall and 12 CPU-seconds, times 201. Two
things would cut it and neither is cheap: the standard library's sort, instantiated 36 times per
shape, is 40% of the harness's machine code (§5.1), and a harness crate that owned the shapes would
let the examples share one copy (§5.2). Splitting the library into crates does not touch it (§5.2).

## 1. The matrix

Cold is a build into an empty target directory, so an example row includes the library. The edit is
one statement added to the body of the generic `f4_reported` (`src/grobner/f4/mod.rs`), then the
same command again. `incr` is `CARGO_INCREMENTAL`: each profile's own default (0 for `release` and
`ci-release`, 1 for `dev`), and 1 for `release` as well because the workstation's shells export it.
Peak RSS is the largest resident set of any one process, which is the `rustc` of the last unit.
`quickstart` is a 69-line example.

At `0d33ead8`:

| profile | incr | target | cold wall s | cold CPU s | library unit s (front end + codegen) | example unit s | peak RSS GiB | edit rebuild wall s | edit CPU s | load1 over the two builds |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| `release` | 0 | `--lib` | 80 | 418 | 77 (27 + 50) | — | 7.3 | 76 | 402 | 5.2–6.1 |
| `release` | 0 | `--example quickstart` | 84 | 505 | 76 (27 + 49) | 5 | 7.3 | 81 | 450 | 5.7–5.9 |
| `release` | 0 | `--features research-sigf4 --example sig_f4_study` | 207 | 1511 | 76 (27 + 49) | 127 | 9.9 | 205 | 1456 | 5.6–16.6 |
| `release` | 0 | `--example m34_matrix` | 519 | 3642 | 88 (36 + 52) | 428 | 21.8 | 510 | 3678 | 5.3–27.5 |
| `release` | 1 | `--lib` | 84 | 436 | 82 (34 + 47) | — | 7.8 | 30 | 30 | 3.5–6.0 |
| `release` | 1 | `--example quickstart` | 91 | 538 | 82 (34 + 47) | 6 | 7.7 | 34 | 62 | 3.5–5.8 |
| `release` | 1 | `--features research-sigf4 --example sig_f4_study` | 243 | 1719 | 82 (35 + 47) | 158 | 10.1 | 92 | 179 | 2.9–47.5 |
| `release` | 1 | `--example m34_matrix` | 585 | 4004 | 82 (34 + 47) | 500 | 22.2 | 220 | 349 | 1.6–4.0 |
| `ci-release` | 0 | `--lib` | 92 | 625 | 90 (27 + 63) | — | 7.3 | 90 | 612 | 1.6–7.3 |
| `ci-release` | 0 | `--example quickstart` | 96 | 692 | 90 (27 + 63) | 3 | 7.3 | 93 | 625 | 5.3–7.0 |
| `ci-release` | 0 | `--features research-sigf4 --example sig_f4_study` | 172 | 1292 | 90 (27 + 62) | 80 | 7.4 | 170 | 1228 | 5.6–8.9 |
| `ci-release` | 0 | `--example m34_matrix` | 394 | 2714 | 90 (27 + 63) | 302 | 20.4 | 392 | 2646 | 4.6–5.4 |
| `dev` | 1 | `--lib` | 70 | 148 | 67 (33 + 35) | — | 5.5 | 10 | 10 | 2.9–4.6 |
| `dev` | 1 | `--example quickstart` | 72 | 182 | 68 (33 + 35) | 1 | 5.5 | 10 | 11 | 2.6–2.9 |
| `dev` | 1 | `--features research-sigf4 --example sig_f4_study` | 118 | 285 | 68 (33 + 35) | 47 | 5.5 | 18 | 19 | 2.6–3.0 |
| `dev` | 1 | `--example m34_matrix` | 256 | 563 | 68 (33 + 35) | 185 | 12.8 | 34 | 35 | 2.3–3.0 |

The harness alone at `54885936`:

| profile | incr | target | cold wall s | cold CPU s | library unit s (front end + codegen) | example unit s | peak RSS GiB | edit rebuild wall s | edit CPU s | load1 over the two builds |
|---|---:|---|---:|---:|---:|---:|---:|---:|---:|---|
| `release` | 0 | `--example m34_matrix` | 393 | 2832 | 78 (28 + 51) | 311 | 17.8 | 383 | 2758 | 2.3–8.9 |
| `release` | 1 | `--example m34_matrix` | 445 | 3117 | 81 (34 + 47) | 361 | 18.7 | 176 | 304 | 1.8–5.4 |
| `ci-release` | 0 | `--example m34_matrix` | 324 | 2192 | 90 (27 + 63) | 230 | 16.2 | 320 | 2131 | 1.8–5.3 |
| `dev` | 1 | `--example m34_matrix` | 202 | 456 | 68 (33 + 35) | 131 | 9.8 | 28 | 29 | 2.3–5.3 |

What the matrix says:

- **Without incremental compilation an edit is a full rebuild.** The edit column equals the cold
  column in every `incr` 0 row. The dependencies are 3 s of a build.
- **With it, a library edit costs 30 s for `--lib` and a small example, 92 s for `sig_f4_study`, and
  220 s for the harness** before this change, 176 s after. The library's front end falls from 27 s
  to 8 s; what remains is re-instantiating whatever the edited function reaches.
- **Incremental compilation costs a cold release build 5–19%**: 84 s against 80 s for the library,
  585–595 s against 501–519 s for the harness. Use 0 for a build made once, such as a milestone
  harness, and 1 for a loop.
- **The library is 77 s under `release` whatever is built on it**: 27 s of front end on one thread,
  then 50 s of bitcode. Under `ci-release` it is 92 s, because without link-time optimization the
  library is compiled to machine code.
- **No profile makes the harness cheap.** `ci-release` has no link-time optimization and one
  optimization level less, and still takes 394 s cold (324 s after the change); `dev` takes 256 s
  (202 s). The cost is the number of copies, which every profile pays.
- **`sig_f4_study`'s own unit is 127 s against the harness's 419 s**, because it already lists the
  shapes it runs, each with the issue that needed it.

## 2. Where the harness's time goes

### 2.1 Which unit

From the `--timings` report of the cold `incr` 0 build at `0d33ead8` (501 s):

| unit | wall | of which |
|---|---:|---|
| dependencies and the build script | 3 s | |
| `zeebra` library | 79 s | 29 s front end, 49 s code generation (bitcode only under `lto = "thin"`) |
| `m34_matrix` | 419 s | below |

### 2.2 Inside the example unit

`-Z time-passes` on the example's `rustc`, reached on the stable toolchain with `RUSTC_BOOTSTRAP=1`
for this diagnostic only:

| stage | wall | busy threads |
|---|---:|---|
| monomorphization: collecting what to instantiate | 52 s | 1 |
| partitioning it into codegen units | 10 s | 1 |
| generating LLVM IR | 58 s | 1, with LLVM starting on each unit as it is finished |
| LLVM optimization of the 16 units, before LTO | 180 s, starting with the row above | rising to 15, then 13, 10, 8, 7, 4, 4, 3, 3, 1 |
| ThinLTO over those units | 169 s | 24, then 21, 17, 16, 16, 15, 14, 12, 10, 10, 9, 8, 7, 5, 3, 1 |
| link | under 1 s | |
| the unit | 417 s | 59 CPU-minutes with the library |

At `0d33ead8`, `CARGO_INCREMENTAL=0`, load 6 to 7. The thread column is a sample every 10 s of the
threads above half a CPU (`busy-threads-base-incr0.txt`).

Two things bound the wall, and neither is the number of jobs. The first 62 s are one thread, and
so is the IR generation that feeds the next stage. Then both LLVM stages start wide and spend most
of their time on a shrinking handful of threads: a few units are much larger than the rest, and the
stage ends when the largest does. rustc forms a codegen unit from the functions defined in one
source module, so all 265 copies of everything in, say, the sparse polynomial arithmetic land in
one unit, and asking for more units cannot split it. That reading of the partitioner was not
confirmed by listing unit sizes; it is what the tails and §3.3 and §3.6 are consistent with.

The link is mold and is not a cost.

### 2.3 Why: 265 copies of every engine

`m34_matrix` ends in a `match` on (characteristic, variable count) whose every arm calls
`run::<N, F>`. At `0d33ead8` that was 12 fields by 22 variable counts, and one more shape for dense
MQ over GF(31): 265 arms. `run` reaches F4, the signature engine, the Monte Carlo and handover
routes, FGLM and the point solver, all generic over `N` and `F`.

`nm -S` on the binary (the `incr` 1 build at `0d33ead8`, the `incr` 0 build at `54885936`), with
`research/1462-build-time/symbols.py`:

| | `0d33ead8` | `54885936` |
|---|---:|---:|
| functions in `.text` | 166,977 | 120,916 |
| distinct, generic arguments erased | 722 | 711 |
| `.text` | 180.9 MB | 128.0 MB |
| binary | 263 MB | 189 MB |

Machine code by variable count at `0d33ead8` is flat: 10.3 to 12.0 MB for each count from 6 to 34,
and 7.5 to 7.8 MB for each of 2 to 5. That is 0.9 MB per shape whatever the field, so the cost is
the number of shapes and nothing about any one of them.

By module of the function's path, the same binary: `poly::multivariate` 93 MB, `grobner::f4` 43 MB,
`grobner::sigf4` 37 MB, `grobner::fglm` 19 MB, the three field modules 18 MB, `linalg::lane` 6.5 MB.
(A standard-library function is counted under the module of its type arguments, which is how
`poly::multivariate` comes first: see §5.1.)

### 2.4 The issue's four candidates

| candidate | finding |
|---|---|
| Monomorphization over every field type | Yes, and over every variable count too: §2.3. This is the cost. |
| ThinLTO importing the library into the example | Not the mechanism. The generic engines are instantiated in the example's own codegen units, so there is little to import. The ThinLTO stage is the largest single stage (§2.2) because it re-optimizes those units, and its cost is again proportional to the shapes. |
| Research code in the default build | The signature engine is compiled without `research-sigf4`, because `GradedEngine::Adaptive` dispatches to it: 37 MB, 16% of the harness. That is the shipping route, not dead weight. `external-runners` is not generic and stays in the library's 77 s. |
| Debug info | None. `release` sets no `debug`, and the binary is `.text`, `.eh_frame` (8 MB) and `.gcc_except_table` (5 MB). |

## 3. The levers

### 3.1 Narrow what the harness instantiates (adopted)

Every record checked in under `research/` that states a characteristic and its variables was read
(`record_shapes.py`): 75 distinct shapes over six primes. The wide shapes, 18 variables and up,
occur at 2³¹ − 1 and 2⁶⁴ − 59 (the M34 public and structural corpora) and at GF(31) (dense planted
MQ, #1442). Row identifiers in the notes add Eco-18 at 2⁶⁴ − 2³² + 1 and 2⁶⁴ − 353. No record or
note has a wide shape at any other field. So:

| field | variables | shapes |
|---|---|---:|
| each of the twelve | 2 to 16 | 180 |
| 2³¹ − 1, 2⁶⁴ − 59 | also 18, 20, 21, 22, 24, 25, 34 | 14 |
| GF(31) | also 18, 20, 22, 24, 26 | 5 |
| 2⁶⁴ − 2³² + 1, 2⁶⁴ − 353 | also 18 | 2 |

201 shapes for 265. The 64 removed are all wide: seven counts at each of seven fields, three at
GF(31), six at each of the two 64-bit primes that keep 18.

The cost of being wrong is small and loud. A record of an unlisted shape is refused with `no
instantiation for p = … with n variables; add the shape to shapes! in examples/m34_matrix.rs`, as
it was before for a shape outside the 265, and adding one costs about two seconds of build. A test
in the example walks `research/` and fails if a committed record has a shape the list lacks.

Small shapes were left alone. Trimming 2 to 16 to the counts each field has rows for would remove
perhaps another 80 shapes, and would refuse the next Katsura or Eco rung someone tries at a new
field. That trade is not worth two minutes.

### 3.2 `CARGO_INCREMENTAL`

Measured in §1. For a cold build it is a cost, 14% on the harness. For the loop it is the largest
lever there is: 510 s to 220 s on the harness, 76 s to 30 s on the library. The guide already says
to build a measured binary with 0; it now also says what 1 buys and that a cold build should not
have it.

### 3.3 More codegen units (rejected)

| `codegen-units` | cold harness build | CPU | example unit | peak RSS |
|---:|---:|---:|---:|---:|
| 16 (`release`) | 501 s, 519 s | 3630 s | 419 s | 21.7 GiB |
| 64 | 482 s | 3567 s | 404 s | 17.8 GiB |
| 256 | 483 s | 3588 s | 405 s | 17.6 GiB |

Four percent. The unit count does not bound the build: 120 s of the example unit is on one thread,
and the LLVM stages wait on their largest units, which more units do not split (§2.2). A change to
`[profile.release]` restates six driver manifests and `tools/bench-job`'s publication rule, and
makes every `release` figure since M37 incomparable. It would need to buy far more than this.
Its runtime was not read, because it was rejected before that question arose. The narrowed tree at
64 units read 396 s against 387 s at 16, with a 6-job test build beside it: no gain there either.

### 3.4 LTO mode

| `lto` | cold harness build | CPU | library unit | example unit |
|---|---:|---:|---:|---:|
| `"thin"` (`release`) | 501 s, 519 s | 3630 s | 79 s | 419 s |
| `false` | 536 s | 3977 s | 122 s | 411 s |

`lto = false` is cargo's default: ThinLTO across the codegen units of each crate, and none across
crates. It makes this build slower. The example's unit is the same, since its code was all its own
already, and the library takes 43 s longer because it must now be compiled to machine code where
`"thin"` stops at bitcode. #1171 read the same direction for the library (122 s against 76 s) and
found a 37% runtime loss on one kernel. `lto = "off"` was not rebuilt: #1171 measured 22–33% lost
on every F4 class, which no build time buys back.

### 3.5 Linker, debug info, compiler cache

- **Linker.** The release path already links with mold: the binary's `.comment` section says
  `mold 2.40.4`, and `run_linker` is 3.0 s of the example unit.
- **Debug info.** §2.4: there is none to remove.
- **sccache.** Not re-measured. `docs/guide/development.md` (*No compiler cache*) has it at 0 of 27
  units hit across target directories, and nothing here changes why.

### 3.6 More jobs

| tree | `-j` | `codegen-units` | cold harness build | CPU |
|---|---:|---:|---:|---:|
| `0d33ead8` | 24 | 16 | 501 s, 519 s | 3630 s |
| `0d33ead8` | 48 | 16 | 498 s | 3631 s |
| `54885936` | 24 | 16 | 387 s, 393 s | 2818 s |
| `54885936` | 48 | 256 | 377 s | 2887 s |

The machine has 128 threads and the build cannot use them. Twice the jobs change nothing at 16
units, and twice the jobs with sixteen times the units buy 3%. The CPU time is the same in every
row, so the work is fixed, and the wall is bounded by the single-threaded front and by the largest
codegen units (§2.2). The `-j24` this repository asks of a shared machine costs this build nothing.

## 4. Runtime of the shapes that remain

The narrowed list changes no engine and no profile, but it changes how the example's functions fall
into codegen units, which is the kind of change that moved figures in #1171. So the two harness
binaries (`incr` 0, `release`) were run on five F4 rows: two over small primes (2³¹ − 1 and 32003),
two over a 64-bit prime, and one over BN254's scalar field, where the time is multi-limb field
arithmetic and which stands in for a field kernel since the harness has no kernel mode. One worker,
pinned to one CPU with `taskset`, the two binaries alternating with the order rotating by round,
process wall, the ratio taken inside each round, in three sessions. Both binaries return the same
`basis_sha256` on every row.

| row | base, median wall | session 1 | session 2 | session 3 | all rounds |
|---|---:|---|---|---|---:|
| `katsura-11@m31` | 7.35 s | 1.001 [0.950, 1.212] 9 | 1.022 [0.986, 1.165] 9 | 0.998 [0.948, 1.041] 15 | 1.001 (33) |
| `cyclic-7@gf32003` | 0.25 s | 0.997 [0.963, 1.034] 9 | 1.002 [0.992, 1.038] 9 | — | 1.000 (18) |
| `eco-11@wide64` | 1.65 s | 1.007 [0.950, 1.049] 9 | 1.011 [0.970, 1.028] 9 | — | 1.010 (18) |
| `katsura-10@wide64` | 1.12 s | 1.002 [0.981, 1.015] 9 | 1.003 [0.981, 1.024] 9 | — | 1.002 (18) |
| `katsura-9@bn254` | 1.73 s | 1.008 [0.953, 1.061] 9 | 1.006 [0.991, 1.013] 9 | — | 1.007 (18) |

Cells are the narrowed build over the baseline, `median [min, max] rounds`; above 1 is slower.
`wide64` is 2⁶⁴ − 353.

Over all rounds every row is within 1% of 1, and every session's interval spans 1. Two things to
read with care. `katsura-11@m31` read 1.022 in the second session; a third session of 15 rounds on
that row alone, on another CPU, read 0.998, so the 1.022 is taken as the session. And the two rows
over the wide fields, `eco-11@wide64` and `katsura-9@bn254`, read 0.6% to 1.1% slow in both of
their sessions, which is too consistent to call noise and too small to resolve here: a change in
how the example's functions fall into codegen units moves a figure by about that much (#1171 §3).
It is inside the 2% this change was held to. The spread inside a row, about ±5%, is the machine:
builds ran beside every session.

## 5. What is left

### 5.1 The standard library's sort is 40% of the harness

With generic arguments erased, the largest functions in the binary at `0d33ead8` are not the
engines:

| function | copies | machine code |
|---|---:|---:|
| `core::slice::sort::stable::quicksort::quicksort` | 5,955 | 20.6 MB |
| `core::slice::sort::shared::smallsort::small_sort_general_with_scratch` | 6,099 | 17.7 MB |
| `core::slice::sort::stable::drift::sort` | 5,955 | 14.7 MB |
| `Vec::from_iter` | 22,023 | 11.4 MB |
| `grobner::sigf4::engine::run_as` | 217 | 9.4 MB |
| every `core::slice::sort` function together | 62,118 | 91.8 MB of 229.6 MB |

That is about 22 stable and 14 unstable sorts per shape. Each `sort_by` in a function generic over
`N` and `F` gets its own copy of the sort for each shape, because the comparator is a closure whose
type carries both, even where the elements being sorted are indices or monomials and do not depend
on the field. There are about 140 sort call sites under `src/grobner` and `src/poly` outside the
test directories.

Sorting through a helper that takes the comparator as `&mut dyn FnMut` would leave one copy per
element type. It would also put an indirect call in the comparison of sorts that are hot in
symbolic preprocessing, so each site needs its own runtime read. This is the largest remaining
lever on the harness and it is not a cheap one. Not tried here.

### 5.2 What a workspace split would and would not buy

[`workspace-split.md`](workspace-split.md) (#1302) proposes taking the harness modules out of the
library first. These measurements bear on it in three ways.

- **A split of the library does not shorten the harness build.** The library is 77 s of 387 s. The
  rest is the engines instantiated in the example, and generic code is compiled where it is
  instantiated, whichever crate defines it.
- **It shortens the library part of an edit, which is already the small part.** With incremental
  compilation a library edit is 30 s. A split saves some of that for an edit above the cut.
- **The split that would help is one the design note does not list**: a crate that owns the shapes
  behind functions that are not generic, `fn run_shape(record, args)`, which `m34_matrix`,
  `sig_f4_study`, `lex_pipeline` and `feature_costs` call. Each of those examples has its own
  dispatch over fields and variable counts today and pays for its own copies. Such a crate would
  be built once per engine change and not at all for an edit to an example. An engine edit would
  still rebuild it in full.

### 5.3 A budget

The issue proposes a cold harness build of at most 5 minutes and a one-line edit rebuild of at most
60 s. The measured state after this change is 6.5 minutes and 176 s, so neither is met, and
§5.1 or §5.2 is what meeting them takes. The guide states the measured figures as the ceiling to
hold: 7 minutes cold at `-j24` with `CARGO_INCREMENTAL=0`. No nightly check enforces it, because
the nightly runs on hosted runners where this build's time means something else.

## 6. Not done, and uncertain

- **Every figure was taken on a shared machine.** Load at the start of a build was 1.4 to 6;
  several builds ended with it at 16 to 47 as another session's build started. The two baseline
  pairs differ by 2% and 4% (585 and 595 s; 501 and 519 s), which is the size of effect this note
  can resolve. The codegen-units result is inside that.
- **The stage table of §2.2 comes from one build**, and its account of why the LLVM stages do not
  spread is an inference from thread samples, not a measurement of unit sizes. If it is right,
  `-Z` partitioning options or a harness split by field into several crates would spread them.
- **`-Z time-passes` needs `RUSTC_BOOTSTRAP=1` on a stable toolchain.** It was used for the
  diagnostic and for nothing that is built or measured otherwise.
- **The shape list rests on what is checked in.** A row that was run from a catalog generated on
  the fly and never committed leaves no trace. The refusal says what to do.
- **Not tried:** the parallel front end (`-Z threads`, nightly only), a prebuilt harness shared by
  commit across sessions, `panic = "abort"`, and the two structural changes of §5.
- **`CARGO_INCREMENTAL=1` and runtime** is still unmeasured under `release`; #1350 owns it.
