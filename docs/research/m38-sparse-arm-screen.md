# M38 S, step 1: a standalone screen of the 31-bit sparse arm's step (#1572)

**Verdict:** rejected. No sparse-arm variant earned an engine build on the bench-host screen.

**Status:** read on the bench host, 2026-12-04 (§7). **The go rule fails: no variant earns an
engine build.** The control reads within 1.02× of the shipped loop on both families, and the best
screened variant, `grobx`, reads 1.15–1.16× against a rule of 1.25×. Steps 2 and 3 of package S
are not entered on this result. §6 is the laptop's direction, kept as taken.

**Measured at:** `e1afad9d` (§7, the bench host): `examples/sparse_arm_screen` built with
`--release --features research-lane-census` (Thin LTO, 16 codegen units, `-C target-cpu=x86-64-v3`
from `.cargo/config.toml`), rustc 1.99.1, x86-64; binary SHA-256 `362edc0257c28a40…`. The harness
is the laptop stage's, unchanged. `ee4d5b7e` (§6 only, the laptop): `main` at `a70aa22a` plus the
harness, the same profile, rustc 1.95.0, aarch64.

**Mode:** §7 is a dev-mode read: Threadripper PRO 5995WX (Zen 3, AVX2, no AVX-512), CCDs 1–2
reserved (`tools/bench-reserve.sh`), one worker pinned inside CPUs 8–23 by `tools/bench-job`,
boost clock, builds and other agents' jobs running on the other CCDs. The ratios are paired inside
one process; the nanoseconds are taken beside builds and are not publication figures. §6 is a
direction: Apple M4 Pro laptop, unpinned, no reservation, three other agents building (load
average 29 falling to 21 during the read), one attempt.

**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §3 (B0, B1), §6 ("S's step 1").
**Data:** [`research/1572-sparse-arm-screen/`](../../research/1572-sparse-arm-screen/README.md).

## 1. What it is

`examples/sparse_arm_screen` replays the sparse arm's pivot applications, sampled from real
serial signature runs at 2³¹ − 1, through the shipped loop and each variant, and prints
nanoseconds per product and two ratios: the shipped loop's time over the variant's, and the
control's over the variant's. Each is the median over rounds of the ratio within a round. A round
times every variant once, in an order rotated one place a round, each over whole replays of the
sample lasting at least `--sample-ms`, on a cell row restored before it. The last stdout line is
one JSON object (`sparse-arm-screen-v1`); the table goes to stderr, and so does the go rule:

> A variant earns an engine build at **1.25× or more per product against the shipped loop** on
> every family read, two at least, with **the control within 1.03× of the shipped loop** on each.

**Samples.** `--families eco-13,katsura-12` runs each system (`benchmark_systems::{eco,
katsura}`, the corpus's names: Eco and Katsura in 13 and 12 variables) through
`sig_f4_reported` with the shipping options at one worker, under the lane census
(`research-lane-census`). A first run counts the sparse arm's products (4,043,525,367 on Eco-13
and 886,567,409 on Katsura-12, exactly #1438's §6.1 counts). A second keeps the first `--window`
(64) of every *k* sparse-arm applications, *k* set so about `--products` (4,000,000) products are
kept. Applications are thus kept in proportion to where the run makes them, in runs that keep
their order. A pivot applied twice in one batch is stored once, so the replay reuses pivots as the
engine does. Each application keeps its **ordinal**, the row's applications before it on every
arm, which the uncorrected window reads. The multipliers are drawn uniformly from `[1, p − 1]`
with a fixed seed: the step's cost does not depend on them.

The sampler is `lane_census::sample` and `finish_sampled` (`SparseSample`, `Sampling`), reading
`LaneRow::census_sparse_values_31`. Both are compiled only under `research-lane-census`.
`--dump DIR` writes the samples (format in `sample.rs`), and `--samples` reads them back.
Smaller samples are committed (`eco-13.sample`, `katsura-12.sample`, about 90,000 products each,
windows of 4), so the tests and a run without the feature use real pivots. `--synthetic`
generates one.

**The shipped loop** is the engine's own `apply::<Wide, true>` on a `Pivot::Sparse`, reached
through `#[doc(hidden)] pub struct SparsePivot31` in `src/linalg/lane.rs`. `Lane::cell_bound`,
also doc-hidden, gives its bound. No engine path changes: the wrapper calls `apply` and stores
`Pivot` as the engine does.

## 2. The variants

| # | Name | Step | Cell holds | Against the shipped loop |
|---|---|---|---|---|
| – | `shipped` | `sum = cell + v·n`, `cell = min(sum, sum − bound)`, bounds check per entry | below `bound` | is it |
| 0 | `control` | the same source, rebuilt in the harness's template | below `bound` | bit for bit |
| 1 | `tight` | the same arithmetic; `bound` and `n` in registers; the column bound proven once a pivot (columns ascend, so the last is the largest); unrolled by four | below `bound` | bit for bit |
| 2 | `uncorrected` | `cell += v·n` with no correction for a row's first `K` applications (§3.1), `tight` after | below `bound` | bit for bit |
| 3 | `fold` | `cell += (t & (2³¹ − 1)) + (t >> 31)`, `t = v·n`, never corrected. 2³¹ − 1 only | below 2⁶⁴ | residue for residue |
| 4 | `gather` | `vpgatherdq` four cells; `vpmuludq`, `vpaddq`, `vpsubq`, an unsigned compare by sign flip and `vpblendvb` on all four; four scalar stores. x86-64 with AVX2 only | below `bound` | bit for bit |
| 5 | `grobx` | grobx 0.202.1's one-row step (#1567, `m38-31bit-counts.md` §8.2, §8.6): `i64` cell, `e = cell − c·v` with `c = p − n`, then `e + (p² & (e >> 63))`; unrolled by four, no bounds check | `[0, p²)` | residue for residue |
| – | `grobx-band` | grobx's band step (§8.5 of the same note): four target rows per pivot read, cells `[i64; 4]` per column, the `grobx` step on each lane | `[0, p²)` per lane | residue for residue, lane by lane |

`v` is a pivot's raw value, below `p`; `n` is the negated multiplier, in `[1, p − 1]`.

**grobx-band is a different traversal order**, not a step `apply` could take: Zeebra reduces its
targets one at a time in signature order, and a band needs four rows that share a pivot and
grobx's relations among them. The harness prices it per product and keeps it **outside the go
rule**. A standalone read cannot say how many of Zeebra's applications would find four rows to
share. Its multipliers are four independent draws.

grobx is GPL. Variants 5 and the band are reimplemented from #1567's description and from
reading the source's arithmetic; no code is copied.

**Tests** (`cargo test --example sparse_arm_screen`; `--features research-lane-census` adds a
capture test), at 2, 3, 46,337, 65,537, the first prime above 2³⁰, BabyBear, KoalaBear and
2³¹ − 1:

- every bound of §3 at every prime, and the window's exactness: one more uncorrected product could
  reach `bound`;
- edge cells (0, 1, `p − 1`, `p`, `(p − 1)²`, `bound/2`, `bound − p`, `bound − 1`) against edge
  values (0, 1, `p/2`, `p − 1`) and multipliers (1, `p/2`, `p − 1`), every variant;
- a row loaded at `p − 1` taking `K` maximal products through the window, bit for bit;
- one cell taking 10,000 maximal products from `bound − 1` (and `p² − 1` for grobx), and the fold
  taking 1,000,000 against a `u128` reference;
- replays of a synthetic sample at BabyBear and 2³¹ − 1 and of both committed samples, each target
  row loaded with fresh residues: every variant checked against the shipped loop after every
  application, the gather step included where AVX2 runs;
- the sample format's round trip and its refusals.

`lane_census::tests::test_sample_holds_the_sparse_arms_applications` checks that sampling changes
no census count and, at a window of one in one, holds every sparse-arm application.

## 3. The overflow proofs

The shipped invariant (`lane.rs`, `docs/research/31-bit-lane.md`): `bound` is the largest
multiple of `p` at most `2⁶⁴ − 1 − (p − 1)²`, so `bound + (p − 1)²` fits a `u64` and
`bound ≥ (p − 1)²`. A cell below `bound` plus one product stays in the word, and
`min(sum, sum − bound)` brings it below `bound` again. `Field31::new` asserts this.

| | 2³¹ − 1 | BabyBear | KoalaBear |
|---|--:|--:|--:|
| `(p − 1)²` | 4,611,686,009,837,453,316 | 4,053,239,664,633,446,400 | 4,539,909,899,366,170,624 |
| `bound` | 13,835,058,063,872,098,297 | 14,393,504,407,903,937,054 | 13,906,834,173,941,256,221 |
| `bound / 2⁶⁴` | 0.750 | 0.780 | 0.754 |
| `K` | 3 | 3 | 3 |
| `(p − 1) + K (p − 1)²` | 13,835,058,031,659,843,594 | 12,159,718,995,913,605,120 | 13,619,729,700,229,218,304 |

### 3.1 The uncorrected window

`K` is the largest integer with `(p − 1) + K (p − 1)² < bound` (`Field31::window`).

1. A target row's cells start at a raw residue, below `p`, or at zero: `reduce_rows` and
   `reduce_in` load the row into cells cleared by the previous row's scan.
2. One pivot application adds at most one product to a cell, `v·n ≤ (p − 1)²`. The ordinal of an
   application counts every arm's applications before it in the row, so before an application of
   ordinal `j` no cell has taken more than `j` products.
3. So the sum an application of ordinal `j < K` forms is at most `(p − 1) + (j + 1)(p − 1)² ≤
   (p − 1) + K (p − 1)² < bound`. It does not overflow, and since it is below `bound`,
   `sum − bound` wraps above `sum` and the shipped `min` returns `sum`: **the uncorrected step is
   the shipped step, bit for bit**, and the invariant `cell < bound` holds for the corrected steps
   after.

`K = 3` at all three fields. It is 3 from about `2³² / √5` up, 14 at the first prime above 2³⁰,
and larger below. `test_bounds_hold_at_every_prime` checks that `K + 1` would not do. The window
therefore covers a row's first three applications. **In the samples that is 0.6% of Eco-13's
sparse products and 0.2% of Katsura-12's**: the variant is, in effect, `tight`.

### 3.2 The Mersenne fold

For `t = v·n ≤ (p − 1)² = 2⁶² − 2³³ + 4` at `p = 2³¹ − 1`, the low half `t & (2³¹ − 1)` is at most
`2³¹ − 1` and the high half `t >> 31` at most `2³¹ − 4`. So the fold is at most
**`FOLD_MAX = 2³² − 5`**, and it is congruent to `t` because `2³¹ ≡ 1`.

A cell starts below `p` and takes at most one folded product an application. A row makes fewer
applications than it has columns, and columns are below 2³² (`reduce_rows` asserts a `u32` column
index), so a cell takes at most `2³² − 2` products. Then it is at most
`(2³¹ − 2) + (2³² − 2)(2³² − 5) = 18,446,744,045,792,264,199`, which is 27,917,287,416 below
`2⁶⁴ − 1`. No correction is ever needed; the largest count that fits is 4,294,967,300. A read
reduces any `u64` (`reduce_wide`, Barrett). The harness checks this at compile time
(`const _: () = assert!(fold_cannot_overflow((1 << 32) − 2))`).

**For an engine build**, the dense arm writes the same cells, so it would have to fold too: a
folded cell can exceed `bound`, and the shipped dense step needs `cell < bound` (its slack above
`bound` is under `p`). The fold applies to 2³¹ − 1 only; BabyBear and KoalaBear would keep the
shipped step.

### 3.3 grobx's signed step

`p² < 2⁶²`. A cell in `[0, p²)` less a product at most `(p − 1)²` lies in `(−p², p²)`, exact in an
`i64`, and adding `p²` when negative restores `[0, p²)`. `p²` is a multiple of `p`, so residues
are unchanged. As with the fold, the dense arm would have to keep the same `[0, p²)` signed cells;
that is the signed correction of `cpu-performance-review.md` §5.1, whose dense-arm form was read at
about 2% (§9.3).

### 3.4 Tight and gather

The arithmetic is the shipped arithmetic, so the shipped proof covers it. Memory safety: a
`SparsePivot31` asserts strictly ascending columns when it is built, so one comparison of the last
column against the row's length bounds every entry. The gather also needs every column below
2³¹ (`vpgatherdq` takes signed 32-bit indices), asserted the same way. A pivot's columns are
distinct, so the four scalar stores never collide.

## 4. What the replay is not

- **Dense-arm applications are not replayed.** They interleave with the sparse ones in the engine
  and touch the same cells, so the replay's caches are warmer.
- **Cells are not cleared between rows** in the timed replay, as clearing would add a cost to
  every variant. Corrected variants stay in their invariants. `uncorrected` and `fold` can wrap
  there, which changes no instruction and no time; their bit-identity is tested on the engine's
  regime (§2, *Tests*).
- **The per-application overhead is the harness's**: a pivot lookup and a multiplier load, the
  same for every variant. The control is there to show the template adds nothing: it must read
  within 1.03× of the shipped loop.
- **A standalone kernel is a screen.** S's adoption is a pinned read of the whole call (§6 of the
  plan), because one loop read 0.93–1.33 of the call across four forms of its source (#1415).

## 5. Running the screen on the bench host

One instance runs both families in one process, so each attempt carries a whole go-rule reading.
An attempt takes 66 s on the bench host: two captures a family (Eco-13 13 s, Katsura-12 3 s) and
8 variants × 31 rounds × 100 ms × 2 families. Nine repetitions take 10 minutes.

```sh
C=<the commit to read, the PR head>
W=/buildcache/cargo-target/zeebra-1572; S=$W/src-${C:0:8}; mkdir -p "$S"
git archive -o "$S.tar" "$C"; tar -xf "$S.tar" -C "$S"
(cd "$S" && CARGO_TARGET_DIR=$W/target RUSTC_WRAPPER="" \
  cargo build --release --features research-lane-census --example sparse_arm_screen -j24)
B=$W/target/release/examples/sparse_arm_screen
research/1572-sparse-arm-screen/manifest.py --binary "$B" --commit "$C" \
  --agent "$(scripts/agent/zb-claim.sh id)" > $W/screen.json
tools/bench-job submit $W/screen.json            # prints <job-id>
tools/bench-reserve.sh reserve
setsid nohup tools/bench-job run <job-id> > /buildcache/bench-jobs/<job-id>.log 2>&1 < /dev/null &
research/1572-sparse-arm-screen/verdict.py /buildcache/bench-jobs/<job-id>
tools/bench-reserve.sh release
```

Each attempt runs `sparse_arm_screen --families eco-13,katsura-12 --products 4000000 --window 64
--rounds 31 --sample-ms 100` at one worker on `8-23`. `verdict.py` takes, per family and variant,
the median over the uncontaminated attempts of each attempt's ratio, and applies the rule. A
quick check without the job: the same binary with those arguments, under `tools/bench-reserve.sh
run`.

**x86 status on the laptop.** `gather` compiles and passes clippy for `x86_64-apple-darwin`.
The debug x86 test binary ran under Rosetta 2, which executes AVX2, and every test passed, the
gather's bit-identity included. That is a correctness check, not a timing. The release x86 binary
aborts at start under Rosetta (SIGABRT before `main`; not investigated). The bench host builds
natively, where this does not apply.

## 6. Mac direction (not a result)

One attempt, the §5 arguments, at `ee4d5b7e`, on a loaded laptop (header). The raw line is
[`mac-direction.json`](../../research/1572-sparse-arm-screen/mac-direction.json). ns per product,
then the shipped loop's time over the variant's:

| Variant | Eco-13 ns | Eco-13 ratio | Katsura-12 ns | Katsura-12 ratio |
|---|--:|--:|--:|--:|
| shipped | 0.717 | 1.000 | 0.542 | 1.000 |
| control | 0.685 | 1.027 | 0.526 | 1.021 |
| tight | 0.459 | 1.435 | 0.366 | 1.488 |
| uncorrected | 0.439 | 1.462 | 0.361 | 1.496 |
| fold | 0.415 | 1.639 | 0.333 | 1.609 |
| grobx | 0.426 | 1.583 | 0.341 | 1.578 |
| grobx-band (outside the rule) | 0.304 | 2.212 | 0.242 | 2.243 |

The sample: Eco-13, 3,921,006 products in 13,760 applications over 20,755 cells (285 products an
application); Katsura-12, 4,000,189 in 4,778 over 10,779 (837 an application). No `gather` row:
AArch64 has no AVX2.

**Direction:** on this core every scalar variant reads 1.4–1.6× against the shipped loop, the
control within 1.03×, and the band about 2.2× a product. `uncorrected` is `tight` within noise,
as §3.1 predicts. Whether any of it survives on the bench host's Zen 3 is the screen's question:
its 12-instruction loop, its gathers and its store ports are not these.

## 7. The screen on the bench host

Taken 2026-12-04 at `e1afad9d` with §5's command (header: build, placement, mode). Two
`bench-job` sessions of the same binary, both dev mode on CPUs 8–23 of a CCD 1–2 reservation, one
worker, each attempt a fresh process that captures both samples and reads both families:

| Job | Attempts | Clean | Session | Median clock |
|---|--:|--:|---|--:|
| `c08b2010ef63` | 9 | 5 | **void**: four attempts' clocks 3.3–4.8% off the session median, over the 20% rule | 4.18 GHz |
| `a24e1bca2fe7` | 11 | 10 | valid: one attempt's clock 3.4% off | 4.39 GHz |

The first session's attempts were interleaved under the lock with a publication job's (#1568),
and the boost clock moved from attempt to attempt. Every flag in either session is
the clock rule; no attempt had foreign time on a bench CPU or a busy sibling. **The table is the
second session's ten clean attempts.** Each cell's ratio is the median over attempts of the
attempt's own figure, which is the median over 31 rounds of the ratio inside a round, the order
rotated one place a round; `[min, max]` is over the ten attempts. *vs control* is the control's
time over the variant's.

| Variant | Eco-13 ns | vs shipped | [min, max] | vs control | Katsura-12 ns | vs shipped | [min, max] | vs control |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| shipped | 0.774 | 1.000 | – | 0.991 | 0.711 | 1.000 | – | 0.999 |
| control | 0.768 | 1.009 | [1.004, 1.014] | 1.000 | 0.715 | 1.001 | [0.995, 1.002] | 1.000 |
| tight | 0.702 | 1.105 | [1.098, 1.119] | 1.094 | 0.644 | 1.104 | [1.099, 1.115] | 1.107 |
| uncorrected | 0.700 | 1.106 | [1.101, 1.137] | 1.097 | 0.645 | 1.105 | [1.097, 1.113] | 1.103 |
| fold | 0.726 | 1.066 | [1.058, 1.093] | 1.057 | 0.674 | 1.056 | [1.041, 1.063] | 1.057 |
| gather | 0.744 | 1.042 | [1.037, 1.066] | 1.032 | 0.699 | 1.021 | [1.016, 1.023] | 1.019 |
| grobx | 0.675 | 1.146 | [1.137, 1.167] | 1.136 | 0.617 | 1.155 | [1.147, 1.161] | 1.154 |
| grobx-band (outside the rule) | 0.242 | 3.233 | [3.163, 3.842] | 3.196 | 0.229 | 3.098 | [3.070, 3.740] | 3.118 |

The samples are the laptop's, since the capture is deterministic: Eco-13, 3,921,006 products in
13,760 applications over 20,755 cells; Katsura-12, 4,000,189 in 4,778 over 10,779.

**The control holds.** Its time is within 1.02× of the shipped loop's in every one of the twenty
attempts on both families, so the template adds nothing and the variant ratios stand as read. No
corrective iteration was needed or taken.

**The go rule fails.** No screened variant reaches 1.25× on either family. The best single
attempt of any of them, in either session, is `grobx` at 1.171 on Katsura-12:

| Variant | Eco-13 | Katsura-12 | Short of 1.25× by |
|---|--:|--:|--:|
| grobx | 1.146 | 1.155 | 0.10 |
| uncorrected | 1.106 | 1.105 | 0.14–0.15 |
| tight | 1.105 | 1.104 | 0.15 |
| fold | 1.066 | 1.056 | 0.18–0.19 |
| gather | 1.042 | 1.021 | 0.21–0.23 |

The void session agrees to the second decimal: its five clean attempts read control 1.011 and
1.001, tight 1.104 and 1.107, uncorrected 1.107 and 1.104, fold 1.067 and 1.061, gather 1.043 and
1.021, grobx 1.149 and 1.158; so do all twenty attempts pooled, flagged ones included
(`verdict.py --lines bench-host-*.jsonl`). The clock moved the nanoseconds between attempts and
not the ratios, which are paired inside a process.

What the read says about §3's bets in the plan:

- **B0 is worth 1.10× in time.** Hoisting `bound`, proving the column bound once a pivot
  and unrolling by four take 10% off the step on Zen 3, against 1.43–1.49× on the laptop's core
  (§6). The uncorrected window adds nothing to it, as §3.1 predicted from the 0.2–0.6% of products
  it covers.
- **B1 loses to B0.** The gather with scalar stores reads 1.02–1.04×, behind the tightened scalar
  loop on both families. It is rejected at step 1, as §10 of the plan allowed for.
- **The Mersenne fold is slower than the corrected step it replaces**: 1.06–1.07× against
  `tight`'s 1.10×, where the laptop had it ahead.
- **grobx's one-row step is the best single-row form, at 1.15×.** It reads about 4% ahead of
  `tight`, and it would change the cell's representation on both arms (§3.3).
- **grobx's band is a different order of magnitude, and outside the rule.** Four rows a pivot
  read cost 0.21–0.24 ns a product, 3.1–3.8× the shipped loop's. It read 2.2× on the laptop. The
  figure is bimodal across attempts (about 3.2 in some processes, 3.8 in others, on both families
  together), which this read did not chase. It prices a traversal Zeebra does not make: §2 says
  what a standalone read cannot tell about it.

**Not screened.** Chandrasekhar-H 12 and dense MQ-12, the other kernel rows of the plan's §5: the
harness captures Eco and Katsura only, and a third family cannot turn a rule that already fails on
two. BabyBear and KoalaBear: the rule is read at 2³¹ − 1.

**Limits.** §4's stand: a standalone replay with warm cells and no dense-arm applications between
the sparse ones. Dev mode beside builds: the shipped loop's nanoseconds moved 4% (Eco-13) and 11% (Katsura-12)
between the two sessions, and only the ratios are to be quoted.

## Instrument retired

The research features this note names (`research-lane-census`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
