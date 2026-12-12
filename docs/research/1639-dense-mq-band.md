# The band on dense MQ: what it sweeps (#1639)

**Verdict:** reference. The measured dense MQ rows spend negligible work in the band.

**Status:** counted 2026-12-05. The band is not where dense MQ's 1–2% goes. It sweeps 88 of
dense MQ-12's 2,492 targets, in two early batches that hold 0.048% of the call's products, and
above one worker it sweeps nothing. No change to the band or its entry rule is proposed.

**Measured at:** `3903fc20` (tag `measured/1639-band-on-dense-mq`: `main` at `4851f729` plus the
per-batch counts and `band_rows` on the adaptive arm). `examples/m34_matrix` built
`--release --locked` (Thin LTO, 16 codegen units), rustc 1.95.0, aarch64-apple-darwin,
`CARGO_INCREMENTAL=0`: binary SHA-256 `f17a57c2a812168f…`; with
`--features research-sigf4-split`, `894d528c63b48adb…`. The counts of §1 and §2 are
deterministic.

**Mode:** every clock is a development read on an Apple M4 Pro laptop, unpinned and not idle
(load average 7 to 9 over the run). The band's step here is NEON, not the bench host's AVX2, so
the counts transfer and the clocks do not. §3's ratios are paired inside a repetition, the order
alternating. No instruction or cycle count was taken.

**Origin:** M39 package B read dense MQ-12 at 2³¹ − 1 at 0.987 of Z0 with the band on
([`m39-b-band.md`](m39-b-band.md) §5), and M39's integration read put 0.8% of that on the switch
(#1643). Neither looked for the cause.
**Data:** [`research/1639-dense-mq-band/`](../../research/1639-dense-mq-band/README.md); every
figure is in its generated [`tables.md`](../../research/1639-dense-mq-band/tables.md).

## 1. What the band sweeps

A batch is swept when at least half of its reducer block's lane nonzeros are in rows stored
sparse (`SigF4Options::band_min_sparse_percent`, 50). One worker, the band on:

| Row | Batches | Swept | Targets | `band_rows` | Products in swept batches |
|---|--:|--:|--:|--:|--:|
| dense MQ-11 | 11 | 1 | 1,307 | 50 | 0.158% |
| dense MQ-12 | 12 | 2 | 2,492 | 88 | 0.048% |
| Katsura-12, for scale | 12 | 7 | 1,351 | 1,064 | 90.2% |

- The counts are the same at 2³¹ − 1 and at BabyBear.
- The swept batches are the early ones: degree 4 on dense MQ-11, degrees 3 and 4 on dense MQ-12,
  where the block is 54–62% sparse-stored. From degree 5 the block is 35% sparse-stored or less
  and from degree 9 it is 0%, so the rule keeps every large batch out, as it was meant to.
- Products, batches and the basis are those of the switch off, in every record.

## 2. What the switch can cost

With the band on, a dense MQ call differs from the same call with it off in two ways.

**The swept batches.** Their whole serial pass is 2.3 ms of a 4.5 s call on dense MQ-12 here
(0.05%), and 1.9 ms of 0.8 s on dense MQ-11 (0.23%). The sweep is not slower on them: degree 4
of dense MQ-12 reads 2.1 ms on against 2.6 ms off.

**The entry test.** One pass over the reducer block's rows a batch, reading a stored count and
the storage kind of each: 22,672 rows over dense MQ-12's twelve batches, in a call of 12.3
billion products.

The loss #1643 puts on the switch is 0.8% of the call. Neither of these can hold it: the swept
batches are a sixteenth of that if they took no time at all with the band off.

**Above one worker the switch does nothing.** The adaptive route sets the parallel cascade above
one worker, and `Engine::bands` is false under it: `band_rows` is 0 at eight workers on every
row. `test_adaptive_solve_reports_the_rows_its_band_swept` holds that. So package B's
eight-worker read of the switch on against off, 0.980 (0.978–1.004), compared two identical
executions. It is the session's spread on this row, and the one-worker reads (0.992 with an
interval to 1.000 in #1643, 0.987 against Z0 in B) lie inside it.

## 3. On against off here

`m34_matrix --engine adaptive`, one binary, 12 pairs a cell. Off ÷ on: below 1 the band on is
slower.

| Row | Workers | `band_rows` | off ÷ on, median | Least–most |
|---|--:|--:|--:|--:|
| dense MQ-11 | 1 | 50 | 1.003 | 0.985–1.012 |
| dense MQ-11 | 8 | 0 | 0.996 | 0.969–1.004 |
| dense MQ-12 | 1 | 88 | 1.002 | 0.992–1.007 |
| dense MQ-12 | 8 | 0 | 1.000 | 0.992–1.015 |

The eight-worker cells are the null: the switch changes nothing there, and they spread as wide
as the one-worker cells. No cell shows the band slower.

## 4. What to do

- **Nothing in the band.** A tighter entry rule can take at most 0.05% of dense MQ-12's products
  out of the sweep, and the sweep is not slower on them.
- **The bench host's next read of this row** should carry the eight-worker on-against-off cell as
  its null and judge the one-worker interval against it.
- **What is left of #1643** is its second item: the switch off against Z0 (0.4% on dense MQ-12,
  2.2% on dense MQ-11 at 2³¹ − 1). That is a difference between two binaries on rows the band
  barely touches, and it is the bench host's to read.

## 5. Limits

- A laptop. The clocks of §2 are single reads and §3 is 12 pairs on a machine that was not idle.
  The argument rests on the counts.
- The AVX2 step was not run. If it were several times slower per product than the one-row loop
  on these batches, dense MQ-12's swept batches would still be under 0.3% of the call.
- Products by the sparse and dense arm were not recounted: the lane census turns the band off
  when it is built in. [`m39-band-census.md`](m39-band-census.md) §8 has dense MQ-12 at 97.8%
  dense-arm; the per-batch sparse-stored share here is the entry rule's own input.

## Instrument retired

The research features this note names (`research-sigf4-split`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
