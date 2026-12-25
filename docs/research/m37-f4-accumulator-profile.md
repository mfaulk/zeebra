# Conventional F4's accumulator share, and the 64-bit lane (#1409)

**Verdict:** rejected as a default: the conventional engine's 64-bit lane stays opt-in after M45's pinned read ([`m45-s-conventional.md`](m45-s-conventional.md) §4; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: one attempt's peak at 1.817× its pair on Katsura-11 at one worker, over the 1.25 gate (#2326). When written: The conventional F4 64-bit lane is opt-in pending a pinned read and memory bound.

**Status:** the laptop stage. The profile decides the issue's gate, and the 64-bit lane is ported
as an opt-in option. The deciding read on the bench host, and any default change, remain.
**Measured at:** Zeebra `c2cb9c26` (profile) and `c69dfa1a` (lane A/B), built `--release
--features research-sigf4` with thin LTO and 16 codegen units. Apple M4 Pro laptop, one worker,
unpinned, 2026-12-01.
**Data:** [`research/1409-accumulator-profile/`](../../research/1409-accumulator-profile/README.md).

## 1. The question

`linalg::dense::DenseAccumulator::subtract_scaled` reduces every product modulo `p`. It also
updates the `nonzeros` count with two zero tests per entry. The signature engine gained a lot by
dropping both (`cpu-performance-review.md` §9.1–9.2). No panel row routes to conventional F4
under `adaptive`, so nobody had measured this path. The issue's gate is that if the accumulator is
under 40% of an F4 solve, the profile is the result and the work stops there.

## 2. The profile

These are stage clocks of conventional F4 at one worker, from `--stages`.

| Row | Solve | Elimination | Forward pass |
|---|---:|---:|---:|
| MQ10 at 2³¹ − 1 (`mq10_profile`) | 0.14 s | 51.8% | 44.8% |
| Katsura-11, Goldilocks | 5.71 s | 94.8% | 91.1% |
| Katsura-12, Goldilocks | 51.21 s | 97.3% | 93.8% |
| Eco-12, Goldilocks | 7.95 s | 89.0% | 83.9% |
| MQ-11, Goldilocks | 68.27 s | 97.5% | 93.0% |
| MQ-11, 2³¹ − 1 | 51.81 s | 96.7% | 92.3% |

macOS `sample` at 1 ms gives the share of samples whose top frame is in
`linalg::dense::accumulator`. At 2³¹ − 1, `subtract_scaled` is inlined into `eliminate_from`.

| Run | Samples | Accumulator |
|---|---:|---:|
| Katsura-11, Goldilocks, whole run | 4,809 | 91.0% |
| Eco-12, Goldilocks, whole run | 6,243 | 83.7% |
| Katsura-12, Goldilocks, 20 s | 15,257 | 92.7% |
| MQ-11, 2³¹ − 1, 30 s | 23,139 | 94.2% |

The accumulator is 84–94% of an F4 solve on every row larger than MQ10, far above the 40% gate.
On MQ10 itself the forward pass is 45% of a 0.14 s solve, and the symbolic stage and the rest are
a larger share. So the port is warranted.

## 3. The port: `F4Options::prime64_lane`

`linalg::lane` already has a 64-bit lane (#1408). It uses `u64` pivot values and `u128` cells, adds
raw products with no reduction, reduces once per column, and walks the columns in order. The
signature engine uses it, and conventional F4 already runs its serial structured forward pass
through the 31-bit lane under the opt-in `F4Options::prime31_lane`. The port adds
`F4Options::prime64_lane`, which is off at every preset. When the field offers the 64-bit lane (a
prime from 2³² up, such as Goldilocks or 2⁶⁴ − 59) and the backend is `Adaptive`, that pass takes
the lane. The structured pass also now asks the lane for its storage policy (`Lane::kernel`), so
64-bit pivots go dense only from half their span. The 31-bit lane's policy is unchanged.

The tests check that the lane leaves the adaptive backend's echelon and reduced rows, rank, zero
rows, row operations and pivot inversions on every batch of Katsura-6 (Goldilocks), Cyclic-5
(2⁶⁴ − 59) and Katsura-5 (2³² + 15), under both block plans. They also check that F4 returns the
same basis and batch counters with and without the lane, under every order.

## 4. Laptop A/B

The ratios below are lane ÷ base, from one binary, interleaved, as paired medians. Every pair has
the same digest and the same row operations.

| Row | Rounds | Base | Call ratio [range] | Forward pass |
|---|---:|---:|---:|---:|
| Katsura-10, Goldilocks | 3 | 0.66 s | 0.604 [0.595, 0.619] | 0.539 |
| Katsura-11, Goldilocks | 3 | 6.42 s | 0.548 [0.498, 0.650] | 0.506 |
| Eco-12, Goldilocks | 3 | 8.27 s | 0.632 [0.619, 0.640] | 0.560 |
| Katsura-11, 2⁶⁴ − 59 | 3 | 6.47 s | 0.538 [0.536, 0.554] | 0.496 |
| Katsura-12, Goldilocks | 1 | 54.91 s | 0.829 | 0.793 |
| MQ-11, Goldilocks | 1 | 93.57 s | 0.458 | 0.426 |

Peak RSS on Goldilocks Katsura-11 (`/usr/bin/time -l`) rose from 251 MB to 309 MB, or 23%. The
lane's dense pivots store a cell for each zero inside their span.

## 5. What is left

- The deciding read on the bench host: the same rows pinned on x86-64. Katsura-12's 0.83× is one
  round. Its smaller gain than Katsura-11's needs a second look, since its pivots may fall on the
  dense side of the 50% threshold more often.
- A default. The lane is opt-in, as `prime31_lane` is, until the bench-host read and a memory
  bound decide it. The worker passes (`ParallelForward::Auto`) do not take the lane.
- The 31-bit side: `prime31_lane` already exists and is off because it cost Noon 7–9%. #1308 owns
  its per-batch rule.
