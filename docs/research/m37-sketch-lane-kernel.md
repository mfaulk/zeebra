# A lane-form sketch, a gate Eco passes, and the windowed test (#1496, laptop stage)

**Verdict:** superseded by [the one-worker sketch port](m38-sketch-one-worker.md), which records the revised scope and gate.

**Status:** M37 package E, the laptop stage of #1496, 2026-12-02. **Items 1 and 2 are built, and
their counts and digests check. The timing gate is open: it needs the bench host (§7).** Item 3 is
counted: a windowed test under the claim schedule has margin at 16 workers on dense MQ and Katsura
and almost none on Eco and Chandrasekhar-H (§5).
**The code is not on `main`.** The mode lands only if the pinned gate passes (#1496, *Accept*).
Names below such as `SketchZeros::sample` exist only at the tag in the next line.
**Since:** the owner made the mode one worker only (2026-12-02), and the code was ported onto
`main` without the windowed test: [`m38-sketch-one-worker.md`](m38-sketch-one-worker.md).

**Measured at:** `f4945b99` (tag `measured/1496-lane-sketch`): the prototype's branch (`c34d11b2`)
merged with `main` at `5f4a6201` (`972233c3`), plus this change. The prototype arm is `972233c3`.
`examples/m34_matrix.rs` built with `--release --features research-sigf4` (Thin LTO, 16 codegen
units), rustc 1.95.0, aarch64-apple-darwin.

**Mode:** deterministic counts, one worker, fresh process an attempt. The clocks are medians of
three attempts on an Apple M4 Pro laptop, unpinned and unreserved. **They are a prior only**: the
31-bit miss was a cost per product in the lane, which is specific to x86. No process peak was read.

**Records:** [`research/1496-lane-sketch/`](../../research/1496-lane-sketch/README.md).
**Follows:** [`m37-row-zero-test-count.md`](m37-row-zero-test-count.md) (the count) and the
prototype's read, `docs/research/m37-row-zero-test.md` (PR #1497).

## 1. Findings

1. **Digests.** All 238 runs (seven rows, two primes; the default gate and the prototype at three
   seeds, eight window lengths at one) return the exact engine's digest, batch count and zero-row
   count.
2. **Ungated, the kernel spends the count's products.** It rules every zero row on all 14 rows. On
   the six rows outside Noon the sketch costs 1.9–4.3% of the elimination products a vector, the
   count's own figures.
3. **The gate no longer shuts Eco out.** Eco-13 rules 1,924 (m31) and 1,966 (w59) of 2,036 zero
   rows where the prototype ruled 286, and saves 49.9% and 51.9% of the products where the count's
   ungated net was 52.1% and 54.0%. The lane takes the exact arm's 17 batches. The prototype, by
   its own note, took 10.
4. **The new gate gives up 2–6 points elsewhere.** It sketches fewer batches than the prototype's on
   Katsura, Chandrasekhar-H and dense MQ: 67.6% saved against 73.8% on Chandrasekhar-H at w59.
   Noon-9 is never sketched.
5. **On the laptop, two families pass 1.20x at each prime**: Eco-13 (1.32x) and Chandrasekhar-H
   (1.27x) at m31, and Eco-13, Katsura, Chandrasekhar-H and dense MQ (1.30–1.49x) at w59. Dense MQ
   at m31 is 1.08x and Katsura 1.16x.
6. **A stale sketch misses most zero rows on the chained families.** At a window of 16 rows, the
   least that keeps 16 workers busy, it rules 21% of Eco-13's zero rows, 22% of Chandrasekhar-H's,
   67% of Katsura's and 93% of dense MQ 12's.

## 2. The kernel (item 1)

`src/linalg/lane/annihilator.rs` at the tag. The test and its soundness are the count's §2; the
pivot set and `w` are unchanged. What differs from the prototype:

| | Prototype | Here |
|---|---|---|
| Values | field elements, reduced at each product | `w` canonical, rows raw, sums deferred in the lane's cells (64-bit at a 31-bit prime) |
| Vectors | a loop over `s` | interleaved, `s` fixed at compile time (1, 2, 4 or 8; a larger `s` is refused) |
| Pivots read | field copies beside the lane rows | the batch's own lane rows, or its field rows when it has no lane |
| Column index | one growing vector a column, every admitted pivot | one compact array for the reducers, in admission order, built when a change first has an admitted reducer to reach; elements apart |
| Work list | a binary heap | a bitmap swept from the right |
| Elements | a copy each | read from the cascade's own rows |

The batch's reducers are stored by column in the order they will be admitted, so the admitted ones
are a prefix and a push never visits the rest. A field without a lane runs exactly. The prototype
sketched such fields, and that support is gone.

The kernel's test checks the vectors after every admission and replacement in all three lanes, with
reducers as field rows, sparse lane rows and dense lane rows.

**Tried and dropped.** When an element enters, any free column of its row can be the one that moves.
The map is still a linear projection onto the smaller annihilator, so `w` stays uniform. Moving the
column that the fewest pivots read was expected to shorten pushes. Ungated it changed the sketch's
share from 3.9% to 5.3% on Eco-13 and from 6.3% to 9.5% on Katsura-12 at m31, and by at most 0.1
points on dense MQ and Chandrasekhar-H. These figures came from a working build before the tag and
are not in the records.

## 3. The gate (item 2)

Two faults were in the prototype's gate. It compared a sketch's cost with the cost of the rows that
were *not* zero, which on Eco are the cheap ones. And it judged each batch by the one before, while
Eco alternates large batches with ones of a few rows.

- **Price.** Every 32nd ruled row is reduced anyway. Its products price the ruled rows that were
  not, and that estimate is also what the lane and scan rules now read.
- **Prediction.** Four running sums (zero-row worth, sketch cost, targets, entries), halved at each
  batch, give a worth a target and a cost an entry. A batch is sketched if its own targets and
  entries predict a worth of at least `min_reuse` (2) times the cost.

Counts at the default gate. "Saved" is the share of the exact arm's products not spent, the
sketch's own and the sampled rows charged. Seeds 1, 2 and 3 rule the same number of rows everywhere.

| Row | Zero rows | Ruled: prototype → here | Saved: prototype → here | Sketch cost | Sketch MiB |
|---|---:|---:|---:|---:|---:|
| eco-12@m31 | 1013 | 178 → 904 | 0.6% → 47.6% | 4.4% | 16 |
| eco-13@m31 | 2036 | 286 → 1924 | 1.0% → 49.9% | 3.2% | 73 |
| katsura-12@m31 | 273 | 243 → 228 | 32.5% → 29.7% | 4.5% | 42 |
| gen-chandrasekhar-h-12@m31 | 4017 | 3796 → 3289 | 71.1% → 66.7% | 4.5% | 53 |
| mq-full-11-s0@m31 | 540 | 484 → 475 | 42.2% → 39.8% | 8.0% | 21 |
| mq-full-12-s0@m31 | 1029 | 950 → 940 | 42.1% → 40.0% | 7.3% | 74 |
| noon-9@m31 | 683 | 0 → 0 | 0.0% → 0.0% | 0.0% | 0 |
| eco-12@w59 | 1013 | 178 → 955 | 1.5% → 50.3% | 2.6% | 24 |
| eco-13@w59 | 2036 | 286 → 1966 | 1.4% → 51.9% | 1.7% | 111 |
| katsura-12@w59 | 273 | 265 → 241 | 36.1% → 33.9% | 2.5% | 62 |
| gen-chandrasekhar-h-12@w59 | 4017 | 3796 → 2992 | 73.8% → 67.6% | 2.2% | 81 |
| mq-full-11-s0@w59 | 540 | 484 → 475 | 46.4% → 43.8% | 4.0% | 32 |
| mq-full-12-s0@w59 | 1029 | 950 → 940 | 45.8% → 43.6% | 3.6% | 119 |
| noon-9@w59 | 683 | 0 → 0 | 0.0% → 0.0% | 0.0% | 0 |

"Sketch MiB" is the most one batch's vectors, work list and column index held, by their own
accounting. The gate's shape was chosen on these same rows, so they do not test it out of sample.

## 4. The laptop clock

Exact over arm, medians of three `call_ns`.

| Row | Prototype, m31 | Here, m31 | Prototype, w59 | Here, w59 |
|---|---:|---:|---:|---:|
| eco-12 | 0.52 | 1.23 | 0.70 | 1.37 |
| eco-13 | 0.46 | 1.32 | 0.69 | 1.47 |
| katsura-12 | 1.06 | 1.16 | 1.27 | 1.30 |
| gen-chandrasekhar-h-12 | 1.22 | 1.27 | 1.53 | 1.49 |
| mq-full-11-s0 | 0.96 | 1.06 | 1.49 | 1.47 |
| mq-full-12-s0 | 1.03 | 1.08 | 1.52 | 1.48 |
| noon-9 | 1.06 | 1.01 | 1.05 | 1.01 |

Noon-9 runs no sketch in either arm, so the 1.05 and 1.06 there show the spread of these figures.
On the bench host the prototype read 0.62, 0.99, 1.18, 0.97 and 0.99 at m31, on Eco-13, Katsura-12,
Chandrasekhar-H 12, dense MQ 12 and Noon-9 (PR #1497). The laptop puts the prototype in about the
same order and up to 0.16 off.

At w59 the kernel is no faster than the prototype's where both sketch. The gain there is Eco, from
the gate. At m31 the kernel's share and the gate's were not separated.

## 5. The parallel schedule (item 3)

**Why the mode loses at 16 workers.** The claim schedule first reduces every target against the
reducers in parallel, and that is most of a zero row's work. A test that saves anything has to run
before it. But a row is usually zero only with the help of elements earlier in its batch (the
count's finding 6), and those are not known until their own rows are reduced.

**The design counted.** Cut a batch's targets into windows in signature order. At a window's start
bring the vectors up to date with everything before it. Test the window's rows against those vectors
in parallel, then run the claim schedule on the rows that fail.

- **Soundness.** Inside a window the vectors annihilate the pivots of its first row, a subset of
  each later row's as long as no element loses its column to a reducer. So a pass still means a zero
  row, with the same `1/p` a vector. A window is cut short before a row whose reducers would take an
  element's column. That rule depends on signatures only, so it is deterministic.
- **What is lost** is each row that is zero only through an element of its own window.

`SketchZeros::window` runs exactly this test in the serial cascade, so each entry below is a real
run with an equal digest. Share of the zero rows ruled, ungated, w59:

| Row | 1 | 2 | 4 | 8 | 16 | 32 | 64 | 128 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 100% | 82% | 58% | 36% | 22% | 11% | 6% | 4% |
| eco-13 | 100% | 82% | 57% | 37% | 21% | 11% | 6% | 3% |
| katsura-12 | 100% | 95% | 87% | 79% | 67% | 45% | 11% | 8% |
| gen-chandrasekhar-h-12 | 100% | 86% | 65% | 40% | 22% | 12% | 5% | 3% |
| mq-full-11-s0 | 100% | 100% | 98% | 94% | 88% | 70% | 50% | 17% |
| mq-full-12-s0 | 100% | 100% | 99% | 97% | 93% | 88% | 77% | 40% |

**A product bound at 16 workers**, ideal exact over ideal windowed. The exact arm is its products
over 16. The windowed arm is the larger of its remaining reductions over the `16 − s` workers left
and one vector's products on one worker. It charges no waiting at all, so it is an upper bound.

| Row at a window of 16 | m31, s = 2 | w59, s = 1 |
|---|---:|---:|
| eco-13 | 1.01 | 1.09 |
| katsura-12 | 1.19 | 1.28 |
| gen-chandrasekhar-h-12 | 1.09 | 1.17 |
| mq-full-12-s0 | 1.63 | 1.75 |

A window shorter than the team leaves workers idle, and updating the vectors while a window is
reduced makes them one window staler. So 16 is the least window worth reading at 16 workers, and the
pipelined form reads closer to the 32 column.

**Recommendation.** Do not build the windowed claim schedule for the families read here: its bound
before any waiting is 1.01–1.17x on Eco-13 and Chandrasekhar-H. Dense MQ alone would justify it. A
gate that refuses the mode above one worker, leaving the claim schedule as it is, meets "no loss at
16 workers" at no cost. That changes what the mode offers, so it is the owner's call.

**A side result for one worker.** A short window merges pushes. On dense MQ 12 at m31 a window of 4
rules 99% of the zero rows and cuts the sketch's share from 7.5% to 2.7%. On Eco-13 the same window
rules 57%. A window chosen by the batch, from how often a stale test fails, would take both. It is
not built.

## 6. Not proven

- **Any timing on x86.** The gate's m31 half rests on lane products of about 0.5 ns on the bench
  host. A pass on the laptop does not imply one there.
- **The 16-worker read of the mode as it is.** It still refuses `parallel_cascade`, and the
  prototype's losses there stand until read again.
- **Process memory.** The table's MiB are the sketch's own structures, not a process peak.
- **The windowed mode under real claims.** Only its rulings and products are counted.
- **Other rows and sizes**, and the gate away from the rows it was shaped on.
- **Build time.** On the laptop `m34_matrix` took 11 minutes to build once and 9 another time, against
  9 for the prototype; the machine's load differed between them.

## 7. The bench-host stage

From the tag, one worker, `--release --features research-sigf4`, both arms in one binary, the five
rows of the prototype's read at m31 and w59:

```
m34_matrix --catalog <record.json> --id <row>@<field> --workers 1 --wall-s 3600 --stages --engine sig
m34_matrix --catalog <record.json> --id <row>@<field> --workers 1 --wall-s 3600 --stages --engine sig-mc --seed 1
```

Then the same at 16 workers. The gate is #1496's: 1.20x on two families at each prime, Noon-9 no
slower than 1.02x, no loss at 16 workers, every digest equal.
