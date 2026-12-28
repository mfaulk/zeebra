# Groebner.jl learn/apply against N cold solves on #1990's rows: the laptop stage (#2002)

**Verdict:** pending. On the laptop, one Groebner.jl trace replays every unseen same-support seed it was given, with no wrong answer. The gain holds only for a caller who accepts a probabilistic answer. Against Groebner.jl's own probabilistic cold route, KoalaBear R_P = 2 costs 0.42 of N randomized cold solves at N = 1,000 by single apply and 0.14 by batches of eight, and no guaranteed check of an apply is cheaper than a guaranteed cold solve. The P620 totals by N are the bench host's.

**Measured at:** `36794305` (driver, harness and every record in `research/2002-groebner-jl-apply/laptop/`), 2026-12-28. Apple M4 Pro (14 cores, 48 GB), macOS 15 arm64. Julia 1.11.7, Groebner.jl 0.10.11 and msolve 0.12.0 from the prefix (`tools/external/env.sh`). **Development figures, laptop, unpinned**: no benchmark lock, no clock control, and another agent was compiling at the same time.
[Records, driver and reproduction](../../research/2002-groebner-jl-apply/README.md) ·
[every table](../../research/2002-groebner-jl-apply/laptop/summary.md)

Part of #2000; the external, basis-only side of #1932. This stage builds the instrument and takes a
development read. Nothing in the crate changed.

## What the laptop says

- **Transfer is total on #1990's rows and the generic control.** 999 + 99 + 9 + 9 + 9 applies on
  Poseidon2 R_P = 2 and 3 and the random-coefficient control all succeeded, as did 2,997 on
  Feistel-MiMC r7 to r9. Every apply basis equals the destination's own cold deterministic basis.
  msolve agrees with Groebner.jl on all 16 bases it was given. Survival on unseen seeds was 100%.
- **The deliberate pivot cancellation is caught every time and costs nothing to catch.** All 99
  cancelling seeds of 999 failed, and only those. A failed apply takes 0.016 ms against 0.023 ms
  for a successful one. The trace survives: the next apply succeeds. A batch fails as a whole if
  one lane fails. At this 10% failure rate, 99 of 124 batches of eight failed, and all 31 batches
  of 32.
- **Learn costs one deterministic cold solve** (1.00x on every Poseidon2 row). The first solve in N
  is therefore no cheaper than the cold route's first solve, and against deterministic cold the
  crossover is N = 1 or 2.
- **Groebner.jl's own cold default is probabilistic and 5x cheaper than its deterministic route.**
  Against that like-for-like baseline, a single apply is 2.0x to 2.4x cheaper per instance. It
  crosses over at N = 9 or 10 on R_P = 2, and on R_P = 3 only after N = 10 (14 by extrapolation).
  Batches of eight are 7.6x cheaper per lane on KoalaBear R_P = 2 and 5.3x on R_P = 3.
- **No guaranteed reuse route beats a guaranteed cold solve.** The cheapest exact check of an apply
  that Groebner.jl offers is a deterministic `isgroebner` plus the inputs' normal forms. It costs
  1.36x a cold deterministic solve on KoalaBear R_P = 2, 1.10x on R_P = 3 and 1.06x on
  Goldilocks. Checking by a second solve costs the cold solve itself. The reuse gain exists only
  for a caller who accepts the apply's probabilistic `true`.
- **Batched apply is refused at both 64-bit primes** (Goldilocks and the Feistel prime 2^64 - 59):
  `MethodError: no method matching typemin(::Type{BigInt})`. It works at KoalaBear.

## 1. What ran

| | |
|---|---|
| Rows | `research/1442-campaign/catalog/` (the frozen records; the generators left in #2533): Poseidon2 R_F = 2, R_P = 2 at KoalaBear (20 variables) and Goldilocks (11), R_P = 3 at KoalaBear (21); Feistel-MiMC r7, r8, r9 at 2^64 - 59 |
| `target` | #1990's target variant: the last equation's constant minus the seed. The Poseidon2 rows have no constant there, so seed 0 has a smaller support than every other seed and the apply refuses it at its input check. Those fixtures learn on seed 1 and report seed 0 as skipped. |
| `generic` | the row's support with every coefficient uniform in 1..p-1, per seed: the same-support control |
| `cancel` | four variables: x1^2 + a x1x2 + x2 + 1, x1^2 + b x1x2 + x3 + c, x2^2 + x1x3 + d x4, x3^2 + x4^2 + e x1. Every tenth seed sets b = a, which cancels the x1x2 pivot of the first matrix without changing the support. |
| N | 1, 10, 100, 1,000 where affordable. Instance 1 is the learning source, and its cost is learn's. |
| Process | one persistent `julia -t1` process per fixture, one BLAS thread: **2 workers counted together**. Systems pass through the low-level interface (`PolyRing`, exponent vectors), so no AbstractAlgebra conversion is timed. |
| Not run | #1990's AIR chain, whose fixtures need a Plonky3 export. The `round` and `slice` variants, whose generators are no longer in the repository (#2533). The Zeebra arm (#1991 times Zeebra's own replay). |

Routes, with what each guarantees (Groebner.jl 0.10.11, `src/groebner/parameters.jl`,
`groebner.jl`, `interface.jl`):

| Route | Call | Guarantee |
|---|---|---|
| cold deterministic | `groebner(...; linalg=:deterministic)` | exact |
| cold certify | `groebner(...; certify=true)`: randomized F4, then a deterministic `isgroebner`, repeated until it passes | exact |
| cold randomized | `groebner(...)`, the default | probabilistic, no stated bound |
| learn | `groebner_learn`, deterministic linear algebra | exact |
| apply, batch-B | `groebner_apply!(trace, ...)`; "`success` may be a false positive" | probabilistic |
| checked | apply, then a cold deterministic solve of the same destination compared with it | exact |
| certified | apply, then `isgroebner(...; certify=true)` and every input's normal form is zero | exact |

Every apply and batch lane was compared with the cold deterministic basis of its destination: the
checked route, run on all instances. Certificates were timed on the first ten successful applies of
each fixture. msolve 0.12.0 solved the source and three destinations of every fixture with p < 2^31,
compared by `m33-basis-v1` digest.

## 2. Totals by N

Milliseconds of in-process wall, summed over the first N instances. A failed apply pays its cold
deterministic solve as the fallback. Batch columns charge each batch whole and send leftover lanes
through single apply. Process startup and JIT are a one-off, separate from every route (§3).

| Row | N | cold det. | cold rand. | apply | batch-8 | batch-32 | checked | apply ÷ rand. | batch-8 ÷ rand. |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2, target | 10 | 5,560 | 1,065 | 943 | 709 | 943 | 5,962 | 0.885 | 0.665 |
| | 100 | 55,908 | 10,689 | 4,868 | 2,032 | 2,590 | 60,354 | 0.455 | 0.190 |
| | 1,000 | 560,500 | 106,693 | 44,294 | 14,795 | 20,560 | 605,594 | **0.415** | **0.139** |
| KoalaBear R_P = 2, generic | 100 | 56,115 | 10,803 | 4,896 | 2,042 | 2,629 | 60,580 | 0.453 | 0.189 |
| Goldilocks R_P = 2, target | 10 | 54,126 | 10,780 | 10,296 | refused | refused | 59,078 | 0.955 | — |
| Goldilocks R_P = 2, generic | 10 | 54,139 | 10,887 | 10,435 | refused | refused | 59,163 | 0.959 | — |
| KoalaBear R_P = 3, target | 10 | 108,484 | 14,330 | 17,424 | 13,782 | — | 115,269 | 1.216 | 0.962 |
| Feistel-MiMC r7, target | 1,000 | 47.5 | 46.8 | 35.4 | refused | refused | 83.3 | 0.757 | — |
| Feistel-MiMC r9, target | 1,000 | 56.3 | 55.7 | 43.7 | refused | refused | 100.6 | 0.786 | — |
| cancel (10% cancelling) | 1,000 | 37.1 | 35.9 | 26.3 | 39.6 | 46.8 | 63.9 | 0.734 | 1.105 |

Per instance, as medians in ms:

| Row | cold det. | cold rand. | learn | apply | batch-8 lane | batch-32 lane | certificate | crossover vs rand. (apply, batch-8) |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2, target | 561 | 107 | 553 | 43.8 | 14.0 | 19.9 | 764 | 9, 9 |
| Goldilocks R_P = 2, target | 5,403 | 1,113 | 5,421 | 533 | refused | refused | 5,745 | 10, — |
| KoalaBear R_P = 3, target | 10,848 | 1,451 | 10,848 | 729 | 276 | — | 11,889 | past 10 (14 extrapolated), 10 |
| Feistel-MiMC r7, target | 0.046 | 0.045 | 0.086 | 0.034 | refused | refused | 0.112 | 22, — |

Feistel-MiMC r8 matches r7 and r9 (`summary.md`). Its bases have 7 to 9 elements and a solve takes
tens of microseconds, so call overhead is the whole cost and apply saves a quarter of it.

## 3. What a process costs, what the trace weighs

| | Feistel r7 | KoalaBear R_P = 2 | Goldilocks R_P = 2 | KoalaBear R_P = 3 |
|---|--:|--:|--:|--:|
| spawn to first statement | 0.08 s | 0.08 s | 0.09 s | 0.09 s |
| `import Groebner` | 0.93 s | 0.94 s | 0.97 s | 0.97 s |
| JIT on the proxy | 2.17 s | 4.57 s | 2.19 s | 2.92 s |
| trace after learn | 32 KiB | 22.5 MiB | 80.1 MiB | 175.4 MiB |
| trace at the end | 31 KiB | 68.6 MiB | 75.8 MiB | 242.5 MiB |
| peak RSS, whole process | 763 MiB | 2,016 MiB (N = 1,000) | 1,820 MiB | 2,382 MiB |

The one-off cost before the first timed call is 3 to 6 s, about 30 to 55 randomized cold solves of
KoalaBear R_P = 2, and it is the same for every route. The JIT row compiles every entry point on a
four-variable proxy in the fixture's ring, a failing apply included. Even so, the first calls on
the source compile again for the fixture's own monomial type. The driver makes those calls once,
untimed, before measuring (`first calls on the source` in `summary.md`). The KoalaBear trace triples
during its applies, which matches the caches `groebner_apply!` keeps from its first apply on
(column order, `groebner-jl-implementation.md` §4.2). Peak RSS is `Sys.maxrss()` in the process, the
whole Julia runtime included. The harness's `wait4` figure is beside it in each record.

## 4. Where the gain comes from, and how often it survives

Apply replays the recorded symbolic preprocessing: which rows, multiplied by which monomials. It
skips pair generation, the Gebauer–Möller criteria, the reducer search and every row that reduced
to zero (`groebner-jl-implementation.md` §4.2). It also replays the pivot order with deterministic
arithmetic on the useful rows only. Learn records all of this during one deterministic solve, which
is why it costs exactly that. Against the deterministic cold route, the replay removes 92% of a
KoalaBear R_P = 2 instance (43.8 of 561 ms). Against the randomized cold route it removes 59%
(43.8 of 107 ms), because randomized linear algebra had already removed most of the elimination.
The rest is arithmetic a trace cannot skip. A batch packs up to eight coefficient lanes into one
replay, which spends the symbolic work once. That gives another 3.1x per lane at eight lanes, but
only 2.2x at 32, where per-lane cost rises again.

Survival: every same-support destination with full support transferred (100% of the 1,125 Poseidon2
and 2,997 Feistel applies), and every deliberate cancellation was refused. Two ways a destination
fails to transfer:

1. **A changed support**, refused before any work: #1990's own seed 0 on the Poseidon2 rows (§1).
   Zeebra's replay accepts that change and Groebner.jl's input check does not. A caller must keep the
   learned support, an explicit zero coefficient included.
2. **A changed pivot**, caught by the per-iteration lead and signature checks in 0.016 ms, after
   which the trace is still usable. With batches, one failing lane fails all of them. Batches pay off
   only when the failure rate is well under one per batch: at 10%, batches of eight are already
   1.5x worse than single apply on the cancel fixture.

No apply returned `true` with a wrong basis, and the cold randomized route never disagreed with the
deterministic one (5,121 destinations and 27 source repeats). That bounds nothing, since
Groebner.jl states no failure probability for either. It does mean this read observed no case where
the probabilistic routes would have needed their fallback.

## 5. The bench-host read

`harness.py run --plan bench` reruns every fixture unchanged, at N = 1,000 except Goldilocks and
R_P = 3, which stop at 100. The command, with the reservation and the lock, is in the
[directory README](../../research/2002-groebner-jl-apply/README.md#bench-host-read-p620-not-yet-taken).
It answers what this note cannot:
P620 totals and amortized cost by N, crossover counts on a quiet pinned core, and failure rates on
unseen seeds at larger N. Expect about two hours at the laptop's per-instance rates, mostly
because every destination is also solved cold twice and checked. Still owed after that:

- the Zeebra arm, the same rows under `ReplayTrace` (#1190, #1991), so that the external baseline
  has a partner;
- more workers. Only one Julia thread and one BLAS thread were read, and `tasks` was left at its
  default;
- the AIR chain and the `round`/`slice` variants, if their generators or fixtures come back.
