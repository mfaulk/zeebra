# Packing only the residual columns over GF(2) (#1077)

**Verdict:** adopted with eager tails. Lazy tail construction was rejected.

**Measured at:** `7f223df4` (§5, the bench host: decision figures), `7ceea6fd` (§5.1, the bench
host: #1092's confirmation, tag `measured/1092-residual-sweep`) and `2ac6488f` (§3–§4, the
laptop). The kernel is unchanged between the two; `7f223df4` adds only the `AutoResidual` arm and
the fresh-process mode. **§5:** AMD Threadripper PRO 5995WX, Linux x86_64, rustc 1.99.1, every
process `taskset`-pinned under `tools/benchlock.sh 1077`, 1-minute load 0.8–1.1
(`research/gf2-residual/bench-host/`). **§3–§4:** the binary is
`examples/gf2_residual_replay.rs`, built `--release --features research-gf2-residual` with the
repository's `.cargo/config.toml` and `RUSTC_WRAPPER=""`. **Unpinned macOS laptop**
(Apple M4 Pro, 14 cores, Darwin arm64, rustc 1.95.0). One worker. No `taskset`, no
`tools/benchlock.sh`, no RSS readout. A second agent was building in a sibling worktree, so the
1-minute load was 3.7–4.1 at START and END of every run (`research/gf2-residual/provenance.txt`).
Each per-batch cell is the minimum over 7 repetitions in one process, arms interleaved with a
rotating order. Each solve cell is the minimum over 7 interleaved in-process solves. Read every
timing as a ratio between arms of the same run, not as an absolute.

Parent #1028. Related: #777 (packed dispatch), #794 (threshold), #816 (Faugère–Lachartre order).
Instrument, raw tables and scoring script: [`research/gf2-residual/`](../../research/gf2-residual/README.md).

## Decision

- **Adopt, with eager tails** (measured on the bench host, §5). Replace the full-width reducer
  sweep inside the packed route with the residual-width kernel, keeping `Auto`'s batch choice.
  This PR changes no default; the swap is #1092's follow-up, which made it the default: `Auto`
  and `Packed` run the residual sweep, and `FullWidth`/`AutoFullWidth` are the former kernel
  as a measurement arm (in `gf2_residual_replay one`, `packed` and `auto`). In fresh pinned processes at one
  worker, `Auto` with the residual kernel is **1.06x** faster in total on the held-out n = 15 set
  (1.01x–1.19x per instance) and **1.19x** on the second held-out set, n = 16 and n = 17 square MQ
  (1.04x–1.36x), with the elimination stage **1.37x** and **1.89x** faster. Peak RSS is
  0.89x–1.00x. Development is 1.03x in total. Its worst instance, 0.95x, is 0.1 ms of a 2.7 ms
  solve, inside the 10% spread of its own repetitions. At 16 workers the gains hold: 1.06x and
  1.18x.
- **Per batch** on the bench host it is **1.27x** (development) and **1.39x** (held out) faster
  than the shipped full-width packed kernel, and 1.34x and 1.42x on batches over 1 ms, each of
  which it wins by at least 16%. The laptop measured 1.35x and 1.46x (§3).
- **Reject lazy tail construction.** On every one of the 293 F4 batches replayed, a pair row reaches
  every reducer's tail, directly or through another tail: lazy built 43 143 of 43 143 tails
  (development) and 29 021 of 29 021 (held out). Symbolic preprocessing adds a reducer only because
  some row names its leading monomial, so the closure is the whole block by construction. Lazy is
  eager plus a closure pass, and is 1.2%–2.6% slower in total. The lazy/eager split only differs
  on the synthetic test batches.
- **Whole solves gain less than batches** (Amdahl): elimination is 17%–28% of a square MQ-15
  solve and about half of an n = 16 one, which is why the gain grows with n. The laptop's
  in-process solves (§4) agree: 1.05x and 1.09x in total.
- **No size floor.** Keeping small batches on the full-width sweep by an entry floor recovers at
  most 0.04% of replayed elimination time; no floor is 0.45% and 0.28% above the per-batch oracle
  of the two kernels (§5).
- **Residual width predicts where there is nothing to gain. Batch cost predicts the losses
  better.** Batches whose residual is at least 75% of their columns break even (1.00x–1.02x in
  total) and hold most of the losses. Batches whose residual is 25%–50% gain the most (1.47x,
  1.60x). Every loss is small at any residual fraction, and neither a width rule nor a size
  floor is worth adding.

## 1. The kernel

A structured batch is `[A B; C D]`. The reducer rows are `[A B]`, with `A` unit upper triangular
on the columns the reducers lead. The pair rows are `[C D]`. The shipped packed route
(`src/grobner/f4/packed.rs`) packs `[C D]` at the full width and sweeps it against the sparse
reducers, a group of 8 at a time (`linalg::gf2::reduce_against_pivots`). Every target row's word
scan therefore covers the known-pivot columns too.

Over `GF(2)` the swept pair block is exactly `D + C·A⁻¹B`, and it lives on the residual columns
alone. The prototype (`src/grobner/f4/packed_residual.rs`, `Gf2Elimination::Residual`):

1. **Maps** each column to the reducer it leads or to its residual index, and checks every
   coefficient is one (the shipped eligibility check, unchanged: a `GF(2^e)` batch with a
   non-binary coefficient declines to the generic route).
2. **Packs `D`** at the residual width. `C` is never packed. It stays in the sparse rows.
3. **Builds tails** back to front. A reducer's tail, its row of `A⁻¹B`, is its residual entries
   plus the tails of the reducers its row names. Every named reducer comes later, so its tail is
   already built. *Lazy* builds only the tails some pair row reaches. *Eager* builds all of them.
4. **Applies tails.** The referenced tails are taken in ascending groups of 8. Each pair row waits
   in the queue of the next group it names, with a cursor into its sparse `C` entries. A group
   uses a Gray-code table of its 2^k sums when that costs fewer `xor`s than adding tails one at a
   time, which is `reduce_against_pivots`' rule.
5. **Hands off** the result to the shipped Four Russians echelon with selective back substitution,
   on the residual columns. It then writes the rows back with their columns mapped home. The
   write-back and its budget checks are the packed route's.

The working set is charged to `max_live_bytes` beside the sparse matrix before anything is
allocated at width. It is the maps, the packed `D`, and the larger of the tails plus the queues
plus one table, or the echelon's workspace. A batch that does not fit declines to the generic
route, as the packed route's does.

At `e22ea7b6` the uses of `C` were a list of (row, group) pairs, 16 bytes per `C` entry. That was
3.2 MB of the largest batch's 4.7 MB working set, and 1.5x–3.9x the packed route's on every batch
over 1 ms. `2ac6488f` replaced the list with the per-row queues above. That change was made on
working-set grounds, after seeing both sets' figures at `e22ea7b6`. It tunes no parameter. The
packed-over-residual totals at `e22ea7b6` were 1.38x (development) and 1.51x (held out), within
4% of those below. Their raw tables were not kept.

## 2. Correctness

`grobner::f4::packed_residual::tests` and `linalg::gf2::tests`. The tests were written before the
kernel and seen failing against a stub.

- **Coefficient for coefficient against an independent sweep.** Synthetic batches have residual
  widths 0, 1, 63, 64, 65, 127, 128 and 129, with 0–130 reducers at three densities, and are rank
  deficient. Every pair row of `D + C·A⁻¹B` equals both the shipped full-width sweep's and a naive
  set-based sweep's, under both tail modes.
- **After the echelon**, the selected rows equal the full-width route's and the rank is the same,
  at residual widths 63–129 and 300, on rank-deficient batches.
- **Randomized.** 200 random shapes (0–200 reducers, 0–200 residual columns, 0–80 pair rows,
  random densities, half of them rank deficient). Lazy and eager agree. Eager builds every tail.
  Lazy builds at least the referenced ones.
- **Per batch against both other arms.** On a traced 10-variable MQ run, every batch's candidates
  equal the full-width packed route's and the Faugère–Lachartre route's, with rank, zero rows and
  back-substituted rows equal too. Rank-deficient and candidate-free batches are included.
- **Full reduced bases.** Under lex, grlex and grevlex, the route returns the generic basis on
  dense, overdetermined and sparse MQ, cyclic-6 and katsura-6 over `GF(2)`, and on cyclic-5 over
  `GF(2^8)` with binary coefficients.
- **Eligibility preserved.** Odd characteristic runs generic. A `GF(2^8)` system with coefficient
  2 declines exactly the batches the packed route declines and returns the generic basis. Echelon
  output never packs.
- **Budgets.** The working set is admitted at exactly the reported figure and declined one byte
  below. The route is admitted at the exact byte peak, and one byte under the admitted bound it
  declines or refuses with `TooManyLiveBytes`. The entry allowance binds at exactly the reported
  peak. A budget the generic route refuses stays refused.
- **Degenerate batches.** An empty batch passes unchanged, and so does a batch whose pair rows all
  reduce to known leads.
- **Default untouched.** `F4Options::default()` is `Auto`, and a default solve records no residual
  batch.
- **`AutoResidual`** packs exactly the batches `Auto` packs, every one of them on the residual
  route, and returns `Auto`'s basis, on systems where `Auto` leaves some batches generic.
- **In the replay itself.** Every arm's candidates equal the packed route's on every repetition of
  all 293 batches, and every solve's basis equals the packed arm's.

## 3. Per batch (laptop)

`gf2_residual_replay batches {dev,heldout} 7`. The arms are `packed` (shipped, full width), `fl`
(Faugère–Lachartre order, generic sparse kernel), and `lazy` and `eager` (residual width). Times
are F4's elimination stage, conversion and write-back included.

**Sets.** Development is #777's instances (seed 272) and #794's grid at n = 12, 13, 14 (seed
794). **Held out**, named before any measurement, is #794's grid at **n = 15 on a fresh seed,
1077**: square and overdetermined MQ at densities 0.05–0.3, 62 batches. Nothing in the kernel was
tuned on either set. The table width 8 is the forward sweep's.

| set | batches | packed ms | fl ms | lazy ms | eager ms | packed/lazy | packed/eager | xor words lazy/packed |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| development | 231 | 89.37 | 143.70 | 66.06 | 64.34 | 1.35x | 1.39x | 0.59x |
| held out | 62 | 138.88 | 165.68 | 95.33 | 94.18 | 1.46x | 1.47x | 0.60x |

Against the per-batch oracle of the two shipped kernels, packed or FL, whichever is faster per
batch, the residual arm alone is 24.4% (development) and 25.7% (held out) cheaper. FL is the
slowest arm in total. The residual arm beats it on 174 of 231 and 55 of 62 batches.

**By residual fraction** (residual columns / columns):

| set | residual fraction | batches | packed ms | lazy ms | packed/lazy | lazy wins ≥10% | lazy loses ≥10% |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| development | 0–0.25 | 12 | 0.29 | 0.32 | 0.90x | 1 | 7 |
| development | 0.25–0.5 | 57 | 43.26 | 29.36 | 1.47x | 40 | 6 |
| development | 0.5–0.75 | 74 | 42.97 | 33.51 | 1.28x | 45 | 7 |
| development | 0.75–1 | 88 | 2.86 | 2.86 | 1.00x | 2 | 52 |
| held out | 0–0.25 | 5 | 0.44 | 0.38 | 1.15x | 4 | 0 |
| held out | 0.25–0.5 | 11 | 68.21 | 42.72 | 1.60x | 9 | 1 |
| held out | 0.5–0.75 | 23 | 68.51 | 50.55 | 1.36x | 11 | 0 |
| held out | 0.75–1 | 23 | 1.72 | 1.68 | 1.02x | 1 | 11 |

**By batch cost** (the packed route's time):

| set | packed time | batches | packed ms | lazy ms | packed/lazy | lazy loses ≥10% |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| development | under 100 µs | 159 | 3.25 | 3.15 | 1.03x | 72 |
| development | 100 µs–1 ms | 54 | 15.86 | 13.38 | 1.19x | 0 |
| development | over 1 ms | 18 | 70.26 | 49.53 | 1.42x | 0 |
| held out | under 100 µs | 28 | 1.01 | 0.95 | 1.06x | 12 |
| held out | 100 µs–1 ms | 20 | 7.06 | 6.51 | 1.08x | 0 |
| held out | over 1 ms | 14 | 130.82 | 87.88 | 1.49x | 0 |

The largest batches of each set:

| instance | batch | pair rows | columns | residual | reducers | D ppm | swept ppm | tail fill | uses per tail | xor words lazy/packed | packed µs | fl µs | lazy µs | packed/lazy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| overdetermined-mq-16 | 2 | 4525 | 3146 | 1848 | 1298 | 10093 | 56805 | 2.6 | 167.7 | 0.80 | 15865.5 | 14113.8 | 11558.3 | 1.37x |
| mq-14-d0.15-s794 | 3 | 3563 | 2092 | 1303 | 789 | 11335 | 41457 | 2.2 | 145.3 | 1.00 | 8023.3 | 9122.8 | 6028.8 | 1.33x |
| mq-14-d0.15-s794 | 2 | 1089 | 2513 | 880 | 1633 | 32157 | 229883 | 2.3 | 50.0 | 0.38 | 4201.1 | 6569.5 | 2624.5 | 1.60x |
| mq-13 | 2 | 954 | 1906 | 676 | 1230 | 33051 | 209030 | 2.3 | 47.6 | 0.46 | 2648.3 | 3873.2 | 1791.1 | 1.48x |
| mq-15-d0.05-s1077 (held out) | 5 | 4645 | 2862 | 1794 | 1068 | 8310 | 34250 | 2.8 | 137.2 | 1.04 | 14478.4 | 12006.2 | 9986.4 | 1.45x |
| overdetermined-mq-15-d0.10-s1077 (held out) | 2 | 4045 | 3012 | 1627 | 1385 | 5845 | 32370 | 4.2 | 89.4 | 0.89 | 13276.3 | 10349.2 | 8680.6 | 1.53x |
| mq-15-d0.10-s1077 (held out) | 3 | 2190 | 3187 | 1086 | 2101 | 41008 | 161363 | 4.2 | 68.9 | 0.48 | 10276.1 | 9005.3 | 6125.8 | 1.68x |
| mq-15-d0.10-s1077 (held out) | 2 | 1116 | 3331 | 1080 | 2251 | 30038 | 257699 | 3.1 | 42.9 | 0.32 | 6161.8 | 10652.1 | 3218.9 | 1.91x |

"D ppm" is the pair rows' density on the residual columns before the sweep, and "swept ppm" is
`D + C·A⁻¹B`'s. "Tail fill" is set bits in the built tails over `B`'s nonzeros. "Uses per tail"
counts the tail references served (`C`'s entries plus references between tails) per built tail.

What the counters say:

- **Fill-in is moderate and the tails are heavily reused.** Over the batches above 1 ms the tails
  hold 1.4x–4.9x `B`'s entries (median 2.3x development, 2.5x held out). Each tail serves 15–192
  references (median 48 and 95). Precomputing the tails pays for itself many times over, which is
  why their build is 3% of the route's time.
- **`xor` words fall most where pair rows are few against many reducers.** Batches with 1–4
  reducers per pair row write 0.45x (development) and 0.39x (held out) the packed route's words,
  and run 1.44x and 1.64x faster. With fewer than a quarter of a reducer per pair row the words
  are about equal (0.97x, 1.02x), yet those batches still run 1.22x and 1.32x faster. The
  many-pair-row batches (3500–4650 pair rows against a sixth to a third as many reducers) write
  0.80x–1.04x the words and run 1.25x–1.53x faster. They apply their tails through 62–120 tables
  each, and overdetermined-mq-16's swept block is 29 words wide instead of 50. Word count is not
  the whole cost model.
- **Where the time goes** (lazy, all batches): echelon 58% (development) and 61% (held out). The
  multiply, including the `C` scan, is 21%. Packing `D` is 9%–11%, write-back 6%–7%, tails 3%.
  The echelon is the shipped kernel, so further gains need a faster echelon of the swept block,
  not a better sweep.
- **Bytes.** The largest tail store is 301 KB (development) and 306 KB (held out). The largest
  multiply table is 58 KiB, with 610 and 1099 tables built. On batches over 1 ms the charged
  working set is 0.86x–1.14x the packed route's (development) and 0.82x–1.15x (held out). On
  small batches it is up to 2.3x, because the per-column maps dominate there. The route's largest
  working set is 1.67 MB, and the packed route's largest is 1.96 MB. Simultaneous sparse and packed storage is charged
  as §1 describes. Peak RSS was not measured.

## 4. Whole solves (laptop)

`gf2_residual_replay solve {dev,heldout} 7`. All three arms are forced (`Packed`,
`Residual(Lazy)`, `Residual(Eager)`), so they are not compared against `Auto`.

| set | instances | packed ms (sum) | lazy ms (sum) | eager ms (sum) | packed/lazy | per instance | elimination stage per instance |
| --- | ---: | ---: | ---: | ---: | ---: | --- | --- |
| development | 38 | 439.57 | 419.22 | 416.96 | 1.05x | 0.98x–1.10x | 1.00x–1.53x |
| held out | 10 | 505.55 | 463.44 | 462.78 | 1.09x | 1.02x–1.22x | 1.15x–1.71x |

| held-out instance | basis | packed ms | packed elim ms | lazy ms | lazy elim ms | packed/lazy |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| mq-15-d0.05 | 15 | 69.92 | 19.74 | 63.04 | 12.96 | 1.11x |
| overdetermined-mq-15-d0.05 | 15 | 13.36 | 1.46 | 13.05 | 1.27 | 1.02x |
| mq-15-d0.10 | 16 | 85.46 | 16.69 | 78.36 | 9.74 | 1.09x |
| overdetermined-mq-15-d0.10 | 15 | 26.50 | 12.98 | 21.71 | 8.35 | 1.22x |
| mq-15-d0.15 | 15 | 79.74 | 14.86 | 73.57 | 9.61 | 1.08x |
| overdetermined-mq-15-d0.15 | 15 | 24.12 | 10.71 | 21.45 | 8.08 | 1.12x |
| mq-15-d0.20 | 15 | 79.19 | 15.02 | 74.34 | 9.72 | 1.07x |
| overdetermined-mq-15-d0.20 | 15 | 24.22 | 10.75 | 21.78 | 8.16 | 1.11x |
| mq-15-d0.30 | 15 | 79.11 | 13.93 | 74.49 | 9.54 | 1.06x |
| overdetermined-mq-15-d0.30 | 15 | 23.93 | 10.61 | 21.65 | 8.15 | 1.11x |

The development rows are in `research/gf2-residual/solve-dev.tsv`. The whole-solve gain is
bounded by the elimination share. On square MQ-15 that share is 17%–28% of the solve.

## 5. Bench host

`research/gf2-residual/bench-host/`, all at `7f223df4`: `run.sh` (in-process replay, 7
repetitions, pinned to one core) and `fresh.sh` (whole solves, one solve per fresh process, five
repetitions per arm with the arm order rotating, each process pinned). Fresh-process cells are
medians; a ratio pairs two arms per instance. Every process re-solves under `packed` after timing
and asserts the basis equal coefficient for coefficient. Peak RSS is the process's `VmHWM`, read
before that check.

The fresh arms are `packed` and `eager` (forced on every eligible batch, as §4) and `auto` (the
default dispatch) and `auto-eager` (`Gf2Elimination::AutoResidual`: `Auto`'s choice of batches,
each packed one on the residual route). `auto` against `auto-eager` is the A/B of the default
with and without the swap. Both come from one binary, so no code-layout difference separates
them; the branch adds no ungated code to the default path except the `xor_words` counter, which
both arms pay.

**Second held-out set** (`big`), named in the instrument before it was run: square MQ at n = 16
over #794's five densities and at n = 17 at densities 0.1 and 0.3, seed 1077.

**Per batch**, in-process replay:

| set | batches | packed ms | fl ms | lazy ms | eager ms | packed/eager | over 1 ms: packed/eager |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| development | 231 | 94.96 | 625.86 | 76.04 | 74.61 | 1.27x | 1.34x (min 1.16x, 18 batches) |
| held out | 62 | 132.81 | 992.89 | 96.94 | 95.88 | 1.39x | 1.42x (min 1.24x, 14 batches) |

The batches eager loses by 10% or more each cost the packed route under 285 µs, and the losses
total 133 µs (development) and 110 µs (held out). Lazy again builds every tail (43 143 of 43 143,
29 021 of 29 021) and is 1–2% slower than eager. The echelon is 46%–48% of the residual route's
time, the multiply 29%–31%.

The FL arm (generic sparse kernel, FL order) is 6.6x–7.5x the packed route here against 1.2x–1.6x
on the laptop. It is the slowest arm on both machines and no decision rests on it, so the gap is
recorded, not chased.

**Entry floor.** Batches under the floor keep the full-width sweep:

| set | floor 0 | 1 000 | 4 000 | 8 000 | 32 000 | oracle(packed, eager) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| development, ms | 74.61 | 74.57 | 74.91 | 75.29 | 77.20 | 74.27 |
| held out, ms | 95.88 | 95.88 | 95.90 | 96.00 | 96.11 | 95.62 |

**Whole solves, one worker, fresh processes:**

| set | instances | auto ms | auto-eager ms | auto/auto-eager | per instance | elimination | peak RSS auto-eager/auto | packed/eager |
| --- | ---: | ---: | ---: | ---: | --- | ---: | --- | ---: |
| development | 38 | 607.1 | 588.2 | 1.03x | 0.95x–1.08x | 1.25x | 0.95x–1.07x | 1.04x |
| held out (n = 15) | 10 | 728.3 | 685.8 | 1.06x | 1.01x–1.19x | 1.37x | 0.94x–1.00x | 1.06x |
| big (n = 16, 17) | 7 | 4319.6 | 3628.8 | 1.19x | 1.04x–1.36x | 1.89x | 0.89x–1.00x | 1.19x |

| big instance | auto ms | auto elim ms | auto RSS MiB | auto-eager ms | auto-eager elim ms | auto-eager RSS MiB | auto/auto-eager |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| mq-16-d0.05 | 230.53 | 19.88 | 32.1 | 221.88 | 12.42 | 32.1 | 1.04x |
| mq-16-d0.10 | 470.49 | 220.76 | 91.0 | 348.88 | 103.10 | 82.7 | 1.35x |
| mq-16-d0.15 | 483.43 | 231.03 | 93.2 | 356.02 | 105.77 | 83.2 | 1.36x |
| mq-16-d0.20 | 474.96 | 226.34 | 93.6 | 352.69 | 103.56 | 83.6 | 1.35x |
| mq-16-d0.30 | 381.65 | 141.30 | 83.8 | 340.42 | 97.42 | 79.8 | 1.12x |
| mq-17-d0.10 | 1148.14 | 311.76 | 137.6 | 1010.76 | 175.15 | 127.4 | 1.14x |
| mq-17-d0.30 | 1130.41 | 298.15 | 140.0 | 998.11 | 168.28 | 130.6 | 1.13x |

The forced arms agree with the default ones to within 1% in total, because `Auto` packs every
batch that matters on these families. Development's losing instances are its smallest:
mq-12-d0.05 (2.70 against 2.83 ms) and cyclic-8 (1.27 against 1.33 ms), each inside the 9%–10%
spread of its own repetitions. The residual route's smaller packed block (the residual width, not
the full width) is why peak RSS falls on n = 16 and 17.

**Sixteen workers** (`ParallelForward::Auto { max_workers: 16 }`, pinned to 16 physical cores),
`auto` against `auto-eager`: 1.03x (development), 1.06x (held out, 1.02x–1.19x) and **1.18x**
(big, 1.03x–1.34x), elimination 1.24x, 1.36x and 1.76x. The packed kernels are serial, so workers
reach only the batches `Auto` leaves generic, the same in both arms. Peak RSS is 0.88x–1.20x of
`auto`'s, the spread of parallel reservations that `ParallelForward` documents; on big it is
0.92x–1.08x.

**Not measured.** n ≥ 18, and families outside MQ, cyclic and katsura. Cyclic-8/9 and sparse
MQ-12 are in development and gain nothing or a little.

### 5.1 Confirmation after the swap (#1092)

At `7ceea6fd` (#1092's branch rebased onto `main` `48778879`; tag `measured/1092-residual-sweep`),
the same `fresh.sh` protocol on the same three sets, five repetitions per arm, `auto`
(`AutoFullWidth`, the former default) against `auto-eager` (the new default `Auto`) from one
binary. CCDs 1–2 were reserved with `tools/bench-reserve.sh` and every process ran under
`tools/bench-reserve.sh run 1092 8-23`: one worker on CPU 8, sixteen on CPUs 8–23. Other sessions
were building on the unreserved CCDs, so the 1-minute load was 5.9–16.6 (evidence and provenance:
`research/gf2-residual/bench-host-1092/`). Every process's basis equals the full-width arm's on all
55 instances at both worker counts.

| set | instances | 1 worker: auto/auto-eager | per instance | elimination | 16 workers: auto/auto-eager | per instance | elimination |
| --- | ---: | ---: | --- | ---: | ---: | --- | ---: |
| development | 38 | 1.04x | 0.96x–1.10x | 1.27x | 1.04x | 0.97x–1.07x | 1.26x |
| held out (n = 15) | 10 | 1.05x | 0.98x–1.18x | 1.38x | 1.07x | 1.03x–1.18x | 1.39x |
| big (n = 16, 17) | 7 | 1.17x | 1.01x–1.34x | 1.85x | 1.20x | 1.04x–1.40x | 1.85x |

#1092's acceptance asked for #1089's 1.03x / 1.06x / 1.19x (one worker) and 1.03x / 1.06x / 1.18x
(sixteen) within noise; these are 1.04x / 1.05x / 1.17x and 1.04x / 1.07x / 1.20x. Peak RSS of the
new default is 0.89x–1.00x of the full width's on big at one worker and 0.91x–1.08x at sixteen.

## 6. Not done

- The FL arm is the generic sparse kernel in FL order. A packed FL arm is what this prototype is.
- No `GF(2^e)` slicing. Binary-coefficient `GF(2^e)` batches pack as before, and the rest decline.
- No SIMD, cache blocking or threads in the new loops. The `xor`s are left to the autovectorizer,
  as in the shipped kernel.
