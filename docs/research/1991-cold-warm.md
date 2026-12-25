# Cold against warm to a verified point: one learned trace and its applies over seeds of a Poseidon2 shape (#1991)

**Verdict:** pending. On the laptop the bar of 0.5 at 100 instances is met in one cell, KoalaBear R_P = 2 at one worker (0.430 of 100 conventional cold solves, 0.66 of 100 by the default engine), and missed at 8 workers on every shape, where a warm batch is slower than a cold one (1.17 and 1.26 at N = 100); the pinned table is the bench host's.

**Measured at:** Zeebra `635a409595bfd636fff833125d6caa1ed447753e` (tag
`measured/1991-cold-warm`; its `src/` is `main` `f2920cc9`'s), 2026-12-24. Apple M4 Pro (10
performance and 4 efficiency cores, 48 GB), macOS 15.7.3 arm64, rustc 1.95.0, `--release`,
default features. **Development figures, unpinned, laptop**: one child at a time beside other
sessions' work (one-minute load 2.5 to 9.1 at a child's start); 8 workers are 8 threads on 10
performance cores.
[Records, runner and reproduction](../../research/1991-cold-warm/README.md) ·
[every table](../../research/1991-cold-warm/tables.md)

This is the laptop stage of #1991: N up to 100 on the small shapes. It adds a driver
(`examples/cold_warm_batch`) and a runner; nothing in the library changed. Part of #1932.

## What was asked, and what the laptop says

#1932's bar: on one cryptographic family, the amortised time of a warm batch of 100 instances is
at most half of 100 cold solves, the learning run, the check on every instance and every
divergence charged. The task is #1995's: the first verified point, or the answer that there is
none.

- **One worker, the trace's own engine as the baseline: met on one shape, and on a second by
  extrapolation.** KoalaBear R_P = 2: warm(100) ÷ cold(100) = 0.430, measured three times.
  KoalaBear R_P = 3: 0.474 at N = 10 and 0.346 extrapolated to 100. Goldilocks R_P = 2: 0.715 at
  N = 10 and 0.646 extrapolated; it tends to 0.639 and cannot reach 0.5, because half of its cold
  solve is the conversion, which a trace does not touch.
- **One worker, the default engine as the baseline: missed.** At one worker
  `F4Options::recommended()` solves the two KoalaBear shapes in 0.65 and 0.78 of the time
  conventional F4 takes, and conventional F4 is the only engine a trace is learned from. Against
  that baseline KoalaBear R_P = 2 is 0.66 at N = 100 and R_P = 3 is 0.61 at N = 10.
- **Eight workers: a warm batch loses to a cold one on all three shapes**, 1.26 and 1.17 at
  N = 100 and 1.56 at N = 10, and no N breaks even. The replay and its check run on one thread;
  the cold basis runs on eight and is 4.7 to 6.0 times faster than at one.
- **No divergence.** 837 applies over 99 + 99 + 9 distinct seeds, none fell back, and every one
  of 2,982 instance answers equals its seed's cold answer.
- **A warm "none" is not a certified negative.** About four seeds in ten have no base-field
  point. Under the randomized check that answer holds up to the check's 2^-32 bound; under the
  exact certificate a warm batch of ten took 47 times as long at one worker (§6).

## 1. What ran

| | |
|---|---|
| Families | Poseidon2 CICO at R_F = 2: KoalaBear R_P = 2 (20 variables, D = 729), KoalaBear R_P = 3 (21 variables, D = 2,187), Goldilocks R_P = 2 (11 variables, D = 2,401). #1990 found these, and Goldilocks R_P = 3, at 18/18 exact transfers and under a third of the cold products. |
| Instances | Seeds 0 to N - 1 of one shape from `tools/permutation_corpus.py` (#1990's slice arm: the seed moves the fixed inputs). Seed 0 is the learning seed. No point is planted. |
| Task | Grevlex basis, FGLM to lex, search; the point is substituted into the original generators by the library and again by the driver, inside the clock. |
| `cold` | `solve_one_reported`, `GrevlexF4ThenFglm`, `F4Options::conventional()`, one process a seed |
| `cold-one` | the same N solves in one process |
| `warm` | `ReplayTrace::learn` on seed 0, then `apply` with `ReplayCheck::new(seed)` (32 bits) on the rest, each followed by the same conversion and search; one process |
| Workers | 1 and 8, on F4's forward and symbolic teams and on the conversion's three |
| Wall | spawn to reaped on the runner's clock; per-instance figures are in process |

- Not run: Goldilocks R_P = 3 (D = 16,807; its census needed 21 GiB), Feistel-MiMC (no
  elimination to replay) and the AIR chain (79% of cold products), all by #1990's verdict.
- **Reuse in the conversion: no arm.** #1992 closed rejected with no prototype: staircases and
  operator layouts repeat, and the priced saving is 3.5% and 7.7% against a 15% gate
  ([warm-conversion.md](warm-conversion.md)).
- Cut for time, the budget being two hours: N = 100 ran three times on KoalaBear R_P = 2, once on
  Goldilocks R_P = 2 at 8 workers, and not on Goldilocks at one worker (8 s an instance) or on
  KoalaBear R_P = 3 (22 s); KoalaBear R_P = 3 at one worker ran once. N = 1,000 was not run. The
  exact certificate ran on KoalaBear R_P = 2 alone.

## 2. The table

Seconds of wall, the median over repetitions; a ratio is the median of per-repetition ratios.
`tables.md` has the ranges. *Extrapolated* rows are L + 99 a over 100 c from the cell's own
learning process L, slope a and cold process c, and are not measurements.

| Shape | Workers | N | Reps | cold | cold, one process | warm | warm ÷ cold | Seeds with a point / without |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2 | 1 | 1 | 3 | 1.19 s | 1.19 s | 2.01 s | 1.688 | 0 / 1 |
| | 1 | 10 | 3 | 11.87 s | 11.87 s | 6.46 s | 0.544 | 4 / 6 |
| | 1 | 100 | 3 | 118.75 s | 118.65 s | 51.11 s | **0.430** | 61 / 39 |
| | 8 | 1 | 3 | 0.46 s | 0.46 s | 1.28 s | 2.783 | 0 / 1 |
| | 8 | 10 | 3 | 4.61 s | 4.62 s | 6.43 s | 1.394 | 4 / 6 |
| | 8 | 100 | 3 | 46.20 s | 46.62 s | 58.18 s | **1.259** | 61 / 39 |
| Goldilocks R_P = 2 | 1 | 1 | 3 | 8.15 s | 8.16 s | 11.62 s | 1.418 | 1 / 0 |
| | 1 | 10 | 3 | 81.60 s | 81.61 s | 58.51 s | 0.715 | 7 / 3 |
| | 1 | 100 | | | | | *0.646 extrapolated* | |
| | 8 | 1 | 3 | 1.81 s | 1.82 s | 5.25 s | 2.912 | 1 / 0 |
| | 8 | 10 | 3 | 18.20 s | 18.47 s | 24.06 s | 1.319 | 7 / 3 |
| | 8 | 100 | 1 | 181.89 s | 187.25 s | 213.33 s | **1.173** | 60 / 40 |
| KoalaBear R_P = 3 | 1 | 1 | 1 | 22.23 s | 22.18 s | 38.58 s | 1.736 | 1 / 0 |
| | 1 | 10 | 1 | 220.86 s | 220.67 s | 104.70 s | 0.474 | 7 / 3 |
| | 1 | 100 | | | | | *0.346 extrapolated* | |
| | 8 | 1 | 3 | 3.85 s | 3.95 s | 20.23 s | 5.251 | 1 / 0 |
| | 8 | 10 | 3 | 39.45 s | 39.76 s | 61.04 s | 1.559 | 7 / 3 |
| | 8 | 100 | | | | | *1.190 extrapolated* | |

Break-even, the smallest N at which a warm batch is ahead of N cold processes, and what each
further instance costs:

| Shape | Workers | Learning process | A further warm instance | A further cold instance | Break-even N | Ratio as N grows |
|---|--:|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2 | 1 | 2.005 s | 496 ms | 1,188 ms | 3 | 0.418 |
| | 8 | 1.284 s | 575 ms | 461 ms | never | 1.248 |
| Goldilocks R_P = 2 | 1 | 11.618 s | 5,210 ms | 8,158 ms | 3 | 0.639 |
| | 8 | 5.252 s | 2,102 ms | 1,819 ms | never | 1.156 |
| KoalaBear R_P = 3 | 1 | 38.585 s | 7,346 ms | 22,143 ms | 3 | 0.332 |
| | 8 | 20.229 s | 4,535 ms | 3,943 ms | never | 1.150 |

The amortised time an instance at N = 100 is the warm total over 100: 511 ms against 1,188 ms
cold on KoalaBear R_P = 2 at one worker, 582 ms against 462 ms at 8, and 2,133 ms against 1,819
ms on Goldilocks R_P = 2 at 8.

## 3. Where the warm run's time goes

Per instance, milliseconds in process (the median over seeds of the median over repetitions, at
the cell's largest N):

| Shape | Workers | Solve | Total | Basis | Conversion | Search |
|---|--:|---|--:|--:|--:|--:|
| KoalaBear R_P = 2 | 1 | cold | 1,184 ms | 1,007 ms | 167 ms | 8 ms |
| | | learning run | 2,001 ms | 1,825 ms | 167 ms | 8 ms |
| | | apply | 495 ms | 318 ms | 167 ms | 8 ms |
| | 8 | cold | 456 ms | 210 ms | 231 ms | 9 ms |
| | | learning run | 1,279 ms | 1,032 ms | 231 ms | 8 ms |
| | | apply | 573 ms | 323 ms | 235 ms | 9 ms |
| Goldilocks R_P = 2 | 1 | cold | 8,153 ms | 4,134 ms | 3,847 ms | 168 ms |
| | | learning run | 11,618 ms | 7,589 ms | 3,861 ms | 163 ms |
| | | apply | 5,194 ms | 1,152 ms | 3,860 ms | 174 ms |
| | 8 | cold | 1,812 ms | 882 ms | 761 ms | 161 ms |
| | | learning run | 5,266 ms | 4,353 ms | 756 ms | 166 ms |
| | | apply | 2,092 ms | 1,139 ms | 768 ms | 183 ms |
| KoalaBear R_P = 3 | 1 | cold | 22,136 ms | 18,480 ms | 3,614 ms | 20 ms |
| | | learning run | 38,433 ms | 34,782 ms | 3,620 ms | 21 ms |
| | | apply | 7,305 ms | 3,656 ms | 3,624 ms | 20 ms |
| | 8 | cold | 3,936 ms | 3,096 ms | 802 ms | 21 ms |
| | | learning run | 20,222 ms | 19,392 ms | 802 ms | 21 ms |
| | | apply | 4,489 ms | 3,657 ms | 799 ms | 21 ms |

Conversion is operators, sequence and dependence together; basis is full F4, the learning run or
the apply with its check.

1. **The apply's basis clock does not move with workers; the cold basis does.** An apply takes
   318 and 323 ms, 1,152 and 1,139 ms, 3,656 and 3,657 ms at one and 8 workers. The cold basis
   goes from 1,007 to 210 ms, 4,134 to 882 ms and 18,480 to 3,096 ms. The apply over the cold
   basis is 0.315, 0.279 and 0.197 at one worker and 1.54, 1.29 and 1.18 at 8. The replay loop
   (`f4/replay.rs`, `Round::replay`) and `randomized_output_check` are serial.
2. **The output check is a third to a half of the apply's basis clock.** Run again under its own
   clock on nine applies a cell: 167 ms of 318 (52%) on KoalaBear R_P = 2, 405 ms of 1,152 (35%)
   on Goldilocks R_P = 2, 1,735 ms of 3,657 (47%) on KoalaBear R_P = 3 at 8 workers. It is 15%,
   6% and 7% of the apply's coefficient products, so a product in the check costs several times
   one in the replay.
3. **Wall does not follow products.** #1990 counted an apply at 7.0%, 8.7% and 6.2% of the cold
   elimination's products, check included. On the wall the apply is 31.5%, 27.9% and 19.7% of the
   cold basis at one worker. The cold basis clock holds pair selection, symbolic preprocessing
   and interreduction beside elimination. One warm process sampled for 8 s over its applies
   (`sample`, KoalaBear R_P = 2, one worker, 6,183 samples; indicative, and not in the records)
   put 66% under `ReplayTrace::apply` and 34% under conversion and search; of the apply, 52% in
   the output check, 8% in the final interreduction, 4% in `MonicBasis::push`, and the rest in
   the replayed rounds, a third of that building reducer rows on first use through the round's
   monomial map.
4. **What a trace does not touch.** Conversion and search are 15% of a cold solve on KoalaBear
   R_P = 2, 16.5% on R_P = 3 and 49% on Goldilocks R_P = 2 at one worker. With the basis free, a
   warm instance could not go below 0.15, 0.165 and 0.49 of a cold one. The conversion's route
   moves with the workers on KoalaBear R_P = 2 (the Wiedemann sequence at one, the classical walk
   at 8), in both arms alike.
5. **The learning run.** It costs 1.69, 1.43 and 1.73 cold solves at one worker (its basis stage
   1.81 to 1.87 of a cold basis: the recorder's reference elimination beside the engine's), and
   2.8, 2.9 and 5.3 cold solves at 8 (4.9 to 6.4 of a cold basis), since the reference
   elimination is on one thread. At one worker that is paid back by the third instance.

## 4. The one-process control

N cold solves in one process take what N processes take: `cold-one` ÷ `cold` is 0.998 to 1.001
at one worker and 1.004 to 1.029 at 8, on every shape and N. Process start, input parsing and a
cold allocator are not a measurable part of a cold solve here, so none of the warm arm's
advantage at one worker is "one process". What one process does change is memory: it keeps what
the allocator does not return (§5).

## 5. Trace bytes and peak RSS

| Shape | Trace, heap bytes | Rounds (barren) | Rows (zero) | Peak RSS: cold, cold-one, warm (1 worker) | (8 workers) |
|---|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2 | 9,089,328 | 15 (1) | 25,844 (2,204) | 170 MiB, 726 MiB, 877 MiB | 343 MiB, 845 MiB, 837 MiB |
| Goldilocks R_P = 2 | 26,902,660 | 32 (6) | 108,722 (2,181) | 565 MiB, 1,307 MiB, 1,367 MiB | 591 MiB, 2,132 MiB, 1,592 MiB |
| KoalaBear R_P = 3 | 31,762,288 | 17 (1) | 85,065 (6,345) | 999 MiB, 1,790 MiB, 2,043 MiB | 1,064 MiB, 2,245 MiB, 1,993 MiB |

- The trace is what the heap keeps after `ReplayTrace::learn` returns and its basis is dropped,
  counted by the driver's allocator; a `clone` of it is 8% to 13% smaller.
- Peak RSS is `wait4`'s `ru_maxrss` of the largest process of the arm at the cell's largest N.
  A warm process peaks in its learning run. Its peak is 1.0 to 1.2 of `cold-one`'s at one worker
  and below it at 8, so the trace (9 to 32 MB) is not what sets it; a process that solves many
  instances holds 1.8 to 5.2 times one cold process whichever arm it runs.

## 6. Divergences, and the negative

- **Count: 0 of 837 applies** (648 on KoalaBear R_P = 2, 153 on Goldilocks R_P = 2, 36 on
  KoalaBear R_P = 3; the `warm` arm, repetitions included). With the attributed and exact
  controls it is 0 of 909.
- **Cost: not observed, so bounded.** A fallback pays the abandoned replay and then a full
  conventional run: at most one apply's basis clock on top of a cold solve, 1.14 to 1.27 cold
  solves at one worker. At a divergence rate d the asymptotic ratio rises from r to at most
  r + d: KoalaBear R_P = 2 at one worker stays under 0.5 up to d of about 8%.
- **The negative.** 39 of 100, 40 of 100 and 3 of 10 seeds have no base-field point, and the
  warm arm answers each as the cold arm does. A warm point is verified by substitution like a
  cold one. A warm "none" rests on the replayed basis, which `apply` returns after a randomized
  check with a 2^-32 bound (the driver fixes its seed; `ReplayCheck::from_entropy` exists); a cold "none" rests on an exact basis.
  `F4Verification::certify` makes the warm basis exact: ten instances then took 306.8 s against
  6.46 s at one worker (47 times) and 49.0 s against 6.43 s at 8 (7.6 times), which is 26 and 11
  times the cold batch.

## 7. The baseline's engine

`cold` uses conventional F4 because that is the engine a trace replays. The default,
`F4Options::recommended()`, in one process:

| Shape | Workers | N | Default engine | ÷ conventional, one process | warm ÷ default |
|---|--:|--:|--:|--:|--:|
| KoalaBear R_P = 2 | 1 | 10 | 7.69 s | 0.647 | 0.841 |
| | 1 | 100 | 77.16 s | 0.650 | **0.662** |
| | 8 | 100 | 46.63 s | 1.000 | 1.248 |
| Goldilocks R_P = 2 | 1 | 10 | 81.37 s | 0.997 | 0.719 |
| | 8 | 10 | 18.37 s | 0.995 | 1.309 |
| | 8 | 100 | 194.79 s | 1.040 | 1.095 |
| KoalaBear R_P = 3 | 1 | 10 | 172.67 s | 0.782 | 0.606 |
| | 8 | 10 | 40.11 s | 1.009 | 1.522 |

At 8 workers the default engine is within 4% of conventional F4 on these rows, as #1990 assumed. At one worker
it is faster on both KoalaBear shapes, and the cell that meets the bar against conventional F4
does not meet it against the default.

## 8. What is not concluded

- `main` moved during the run. #2334 turned `support_term_sort` and `bilinear_conventional` on
  by default in conventional F4 after the measured commit; neither arm was read with them, and
  the example's tests pass on the later tree.
- Nothing pinned. Every figure is a development read on a shared laptop; the spreads within a
  cell are under 1% and the load was not controlled.
- N = 100 on Goldilocks R_P = 2 at one worker and on KoalaBear R_P = 3 is an extrapolation.
  N = 1,000 was not run.
- Seeds vary the fixed inputs only. #1990 also varied the target and the round constants, with
  the same transfer; those were not timed here.
- One learning seed (0, whose fixed inputs are all zero). A trace learned on another seed was not
  compared.
- Worker counts other than 1 and 8, and the bench host's 16 and 32, where the cold basis should
  gain further and the apply not at all.
- Whether a parallel replay or a cheaper check would change the 8-worker result. Neither exists.
- #1981 item 4's batch entry point: the bar is met against one baseline at one worker on the
  laptop, which does not justify it. The decision waits for the pinned table.

## 9. What remains

The bench host's pinned table: `run.py`'s `bench` plan, which is the three shapes at 1, 8 and 32
workers, N = 1, 10 and 100 at five repetitions (three or one where an instance is long), N =
1,000 once on KoalaBear R_P = 2 at 8 and 32 workers, and the default-engine, check-share and
exact-certificate controls.

```sh
C=$(git rev-parse HEAD); B=/buildcache/cargo-target/zeebra-1991; P=research/1991-cold-warm
export RUSTC_WRAPPER="" CARGO_INCREMENTAL=0
mkdir -p $B/src $B/bin && git archive "$C" | tar -x -C $B/src
tools/bench-job quiet-needed                    # exit 1 = no job a build would hold
(cd $B/src && CARGO_TARGET_DIR=$B/z tools/bench-job build-lock -- \
    cargo build --release --locked --example cold_warm_batch)
cp $B/z/release/examples/cold_warm_batch $B/bin/
python3 $P/run.py inputs --out $B/inputs --count 1000
python3 $P/run.py plan --plan bench
tools/bench-reserve.sh reserve 1,2,3,4          # CCDs 1 to 4, CPUs 8-39: 32 workers on 32 cores
setsid nohup tools/bench-reserve.sh run "$(scripts/agent/zb-claim.sh id)" 8-39 \
    python3 $P/run.py run --bin $B/bin/cold_warm_batch --inputs $B/inputs \
    --journal $B/journal.jsonl --plan bench > $B/run.log 2>&1 < /dev/null &
tools/bench-reserve.sh release                  # when the journal is complete
python3 $P/tables.py pack $B/journal.jsonl --out $P/records-bench.jsonl.gz --commit "$C" \
    --binary-sha256 "$(sha256sum $B/bin/cold_warm_batch | cut -d' ' -f1)" --machine "..."
python3 $P/tables.py tables $P/records-bench.jsonl.gz > $P/tables-bench.md
```

Those commands were not run. Gaps to close first:

1. **The runner pins nothing itself.** Every child inherits the reservation's mask, so a
   one-worker child may move among 32 CPUs. A pinned one-worker read needs a mask a worker count
   (`taskset` in `run.py`'s `command`), which macOS could not test.
2. **No `bench-job` manifest.** `bench-job` starts one child an attempt; this runner starts
   hundreds and keeps its own journal. Either the runner goes under `bench-reserve.sh run` as
   above, outside the queue, or each cell becomes an attempt.
3. **Peak RSS is `ru_maxrss`**, which Linux reports in KiB and the runner scales; no
   `rss-guard.sh` ceiling is set. The largest process here was 2.2 GiB.
4. **The `rustc` wait** is the laptop's contamination rule. Under a reservation it should be
   off, and the reservation's own audit recorded.

**Hours estimate: about 23 hours of reserved time for the whole plan** (11.4 hours of child
wall at the laptop's rates, doubled), of which the three one-worker cells are 10.

| Cell | laptop seconds | × 2, hours |
|---|--:|--:|
| kb-rp2, 1 worker | 2,004 | 1.1 |
| kb-rp2, 8 workers | 2,445 | 1.4 |
| kb-rp2, 32 workers | 2,445 | 1.4 |
| gl-rp2, 1 worker | 8,825 | 4.9 |
| gl-rp2, 8 workers | 3,607 | 2.0 |
| gl-rp2, 32 workers | 3,607 | 2.0 |
| kb-rp3, 1 worker | 7,119 | 4.0 |
| kb-rp3, 8 workers | 5,527 | 3.1 |
| kb-rp3, 32 workers | 5,527 | 3.1 |
| all | 41,108 | 22.8 |

The basis: `tables.py estimate records.jsonl.gz --plan bench --factor 2` prices every child of
the plan at this laptop's measured rates (a cold process, a warm batch as L + (N - 1) a, each
control at its own rate), a 32-worker cell at the 8-worker rate, and doubles it for a Zen 3 core
against an M4's. The factor of 2 is an assumption, not a measurement; the first cell run on the
host (KoalaBear R_P = 2 at one worker, under an hour) replaces it. The exact-certificate control
is priced on KoalaBear R_P = 2 only, where it was measured.
