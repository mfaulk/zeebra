# #2565: the classical gcd, xgcd and partial_bezout in reused buffers

**Verdict:** adopted. The classical routes now run through half-GCD's in-place base-case kernel.
At degrees 64 to 1024, classical `gcd` is 1.15–1.34× faster on KoalaBear and Goldilocks,
`partial_bezout` 1.25–1.66× and `xgcd` 1.33–1.73×. No swept degree from 32 to 2048 is slower
(the smallest gain is 1.11×), and every output is identical to the base's. `xgcd` also carries
the cofactor `u` through the sequence below a width-tiered degree rather than dividing it out at
the end. On aarch64 the `partial_bezout` crossover moves back up, from 64 / 64 / 192 to
384 / 512 / 192: classical now beats half-GCD by 6–17% below it on the narrow fields. The `gcd`
and `xgcd` crossovers stay where #2560 set them. x86-64 constants are unchanged. Development
figures.

**Measured at:** Zeebra `51b911bd` (gate, `bezout_crossover`) and `4dee216f` (`gcd_crossover`,
`bezout_crossover`), each against its base `f120a46d` (origin/main with #2560). Apple M4 Pro
(aarch64), 14 cores, macOS 15.7.3, rustc 1.95.0, `--release` with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` on every arm, one worker,
unpinned and unreserved, 2026-12-27. Other agents were compiling (load average 7–12), so these
are **development figures**. The tag `measured/2565-classical-euclid` keeps both commits
reachable. Records:
[`research/2565-classical-euclid/`](../../research/2565-classical-euclid/README.md).

**Issue:** #2565, from #2560 ([`2560-half-gcd-resweep.md`](2560-half-gcd-resweep.md)) §3.
**Before it:** [`2549-allocation-churn.md`](2549-allocation-churn.md) (the in-place base case).
**Follow-up:** #2566 (the bench host's x86-64 read now includes this change's crossover).

## 1. The change

#2549 rewrote half-GCD's base case, `classical_reduce`, to step in two reused buffers, with the
matrix updated in place. The classical routes kept `&f % &g` (or `div_with_remainder` and a
cofactor product), so each step allocated a quotient, a remainder and a cofactor. Below its base
case, half-GCD beat them by doing the same arithmetic without the allocations.

The loop of `classical_reduce` is now `euclid_in_place`. It takes the pair and any number of
matrix columns, each a `[cofactor in c, cofactor in d]` pair. Each route asks for what it needs:

| route | columns | before |
|---|---|---|
| `gcd_classical_unstable` | none | `&f % &g` per step |
| `partial_bezout_classical_unstable` | the cofactor of `b` | `div_with_remainder` and `q * cofactor` per step |
| `xgcd_classical_unstable` | both cofactors below 768 / 384 / 128 (by element width), else the cofactor of `b` and a final `(g - v*b) / a` | the cofactor of `b` and the final division |
| half-GCD's base case | both, as a transition matrix | unchanged |

There is still one kernel: the remainder step (`remainder_in_place`) and the cofactor update
(`subtract_product`) are #2549's. The resultant's Euclidean kernel (#2548) has no quotient or
cofactors, so it stays separate.

## 2. Before and after

`classical_ab` times the three classical routes directly. `n = deg a`, `deg b = n − 1` for `gcd`
and `xgcd`. `partial_bezout` runs on `(x^{2n}, S)` with `deg S = 2n − 1`, halted at `n`. Each cell
is the median over five rounds of base ÷ new time, arm order alternating. Each round's time is
the median of nine batches of at least 4 ms. Every output hash matches the base
(`records/summary-gate-51b911bd.md`).

| n | `gcd` KB | `gcd` GL | `partial_bezout` KB | `partial_bezout` GL | `xgcd` KB | `xgcd` GL |
|--:|--:|--:|--:|--:|--:|--:|
| 32 | 1.19 | 1.11 | 1.50 | 1.45 | 1.68 | 1.44 |
| 64 | 1.22 | 1.19 | 1.66 | 1.51 | 1.70 | 1.58 |
| 128 | 1.34 | 1.25 | 1.58 | 1.41 | 1.73 | 1.58 |
| 256 | 1.34 | 1.21 | 1.39 | 1.36 | 1.55 | 1.51 |
| 512 | 1.22 | 1.16 | 1.29 | 1.31 | 1.37 | 1.34 |
| 768 | 1.18 | 1.15 | 1.26 | 1.29 | 1.34 | 1.33 |
| 1 024 | 1.15 | 1.15 | 1.25 | 1.29 | 1.36 | 1.36 |
| 1 536 | 1.13 | 1.14 | 1.23 | 1.28 | 1.33 | 1.34 |
| 2 048 | 1.11 | 1.13 | 1.22 | 1.32 | 1.33 | 1.37 |

The gate asked for 1.15× at 64 to 1024 on both fields, outputs unchanged, and no degree slower
than 1.02×. It is met, narrowly for `gcd` at the top of the band: 1.15× at 1024 here, and 1.13×
on Goldilocks in the five-round run at `4dee216f`, whose `gcd` code is the same
(`records/summary-gate-4dee216f.md`). `gcd` gains least because it carries no cofactor. Its
step's arithmetic is a long division whose cost grows with the degree while the saved allocation
is a fixed cost per step. `partial_bezout` and `xgcd` also stop allocating a cofactor and a
product per step, so they gain more.

## 3. `xgcd`: carry `u`, or divide it out

The old classical `xgcd` carried only `v`, the cofactor of `b`, and recovered `u = (g − v·b) / a`
with one product and one exact division. With the cofactors updated in place, carrying `u` costs
one more in-place update per step. The sweep compared the two in the same build: dividing ÷
carrying, median of three rounds (`records/summary-carry-u*.md`).

| n | KoalaBear | Goldilocks | BN254 `Fr` |
|--:|--:|--:|--:|
| 64 | 1.20 | 1.13 | 1.11 |
| 96 | 1.20 | 1.09 | 1.06 |
| 128 | 1.17 | 1.12 | 1.01 |
| 192 | 1.15 | 1.10 | 0.97 |
| 256 | 1.08 | 1.13 | 0.94 |
| 384 | 1.06 | 1.15 | 0.96 |
| 512 | 1.04 | 0.98 | 0.85 |
| 768 | 1.06 | 0.95 | 0.81 |
| 1 024 | 0.80 | 0.87 | 0.76 |

Carrying wins at small degrees. The final product and division are subquadratic, so they win at
large ones. The crossing is where the transform product takes over: between 768 and 1024 on
KoalaBear, between 384 and 512 on Goldilocks, and between 96 and 192 on BN254 `Fr`, whose
products reach Karatsuba sooner. The threshold compares the smaller degree, which is `n − 1`
here, so `XGCD_CARRIES_U_BELOW = [768, 384, 128]`. It is not `cfg`-split. On x86-64 the dispatched
`xgcd` takes the classical route only below 384 / 256 / 192. That range carries `u` on the narrow
tiers on both targets, and is the range where carrying won by 6–20% here. Both choices return
the same `u`, because `u·a = g − v·b` fixes it.

## 4. The crossovers, re-read

#2560's `sweep.sh`, without the resultant, whose code did not change. Each cell is classical ÷
half-GCD (above 1, half-GCD wins), the median of three rounds at `4dee216f`
(`records/summary-sweep-4dee216f.md`). `partial_bezout` and `xgcd` are two more rounds at
`51b911bd` (`records/summary-sweep-51b911bd.md`). The two agree within 2% except where `51b911bd`
moved the `u` threshold (`xgcd` on KoalaBear at 1024 and on Goldilocks at 512).

**`partial_bezout`** (span = `n − 1`):

| n | KoalaBear | Goldilocks | BN254 `Fr` |
|--:|--:|--:|--:|
| 64 | 0.89 | 0.90 | 0.82 |
| 128 | 0.86 | 0.87 | 0.98 |
| 192 | 0.84 | 0.86 | 1.09 |
| 256 | 0.83 | 0.84 | 1.15 |
| 384 | 0.94 | 0.95 | 1.34 |
| 512 | 1.26 | 0.98 | 1.44 |
| 768 | 1.47 | 1.09 | 1.68 |

Under #2560, half-GCD won from 64 on the narrow fields (1.37–1.48×). The in-place base case
carried the whole matrix, while classical allocated a cofactor per step. Now classical carries
one column in the same kernel and wins by 6–17% up to span 383 on KoalaBear and 2–16% up to 511
on Goldilocks. The aarch64 table goes from 64 / 64 / 192 to **384 / 512 / 192**. In that band the
dispatched `partial_bezout` gets 1.02–1.20× faster. BN254 `Fr` keeps 192: classical wins below
it, by 1–2% at 128, and half-GCD wins from 192.

**`xgcd`**: on the narrow fields up to 256, classical and half-GCD tie, at 0.99–1.00. Half-GCD
below its 256 base case is that base case. Classical `xgcd` with `u` carried runs the same kernel
with the same two columns. No move clears 3%, so 64 stands. BN254 `Fr` (base case 64) still
favours half-GCD from 96.

**`gcd`**: up to 512 the two tie on the narrow fields, at 0.99–1.00, for the same reason. On
KoalaBear, classical now wins at 768 (0.86). Half-GCD wins by 2–4% at 1024 to 1536 and by 40% at
2048. On Goldilocks, classical wins from 768 to 1536 (0.88–0.95). Half-GCD wins by 5% at 2048 and 10–16%
from 2560. The dispatch already sends those rows where they win (`gcd` crossovers 1024 / 2048 /
1024). Moving KoalaBear's 1024 up would lose the 2–4%, so no constant moves.

## 5. What was tried and dropped

The common step has a linear quotient, so the remainder can be formed in one pass rather than
two. Two forms were tried against the two-pass loop (`records/summary-fused-*.md`).
`slot -= low·d[i] + high·d[i−1]` was up to 14% slower on KoalaBear and up to 27% slower on
Goldilocks, at every degree but the smallest. Two sub-assignments in one loop gained 0–6% on
Goldilocks. On KoalaBear it lost up to 4% on `gcd` and up to 14% on `partial_bezout`. Neither is a clear win, so the kernel stays as #2549 wrote it.

## 6. Not done here

- **x86-64.** Only the aarch64 `partial_bezout` crossover moved. #2566's bench-host read should
  include this change: on x86-64 the old crossovers were measured against the allocating
  classical routes, so they are probably too low there too.
- **The per-step inversion.** Every step inverts the divisor's leading coefficient. At degree 64 that is
  a visible share of the step. Removing it changes the remainders, though not the monic gcd, and
  was out of scope.
