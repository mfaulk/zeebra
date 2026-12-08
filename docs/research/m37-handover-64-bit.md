# The handover on dense MQ at 64-bit primes: the count earns a pinned read, and the read rejects it (#1417)

**Verdict:** rejected. The pinned read favors exact signature F4 over every tested handover at 64 bits.

**Status:** M37 package E. Every boundary passes E's count rule (§1–§3). The pinned read (§5)
**rejects the handover**: every Monte Carlo and handover arm is 1.21–1.53× slower than the exact
signature engine, where the bar was 1.10× faster. #1419–#1423 stay outside the milestone.
**Measured at:** `208c2c01`, `cargo build --release --features research-sigf4,external-runners
--example m34_matrix` (thin LTO), rustc 1.99.1, Threadripper PRO 5995WX, one worker per attempt.
Product counts and digests are deterministic. Every wall is an **unpinned, staged development
figure**: 12 `--stages` attempts side by side, beside other sessions' builds, outside a
reservation. Walls are shown to say what the pinned read has to overturn and decide nothing.
**Data:** [`research/1417-m37-handover-64-bit/`](../../research/1417-m37-handover-64-bit/README.md).
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §3 (B4), §6.
**Extends:** [`m36-handover.md`](m36-handover.md) (#1324), whose rows were at 2³¹ − 1.

## 1. Result

E's rule: a boundary within 1.05× of the exact signature engine on coefficient products earns a
pinned read. **All eight boundaries pass on all five rows**; each spends fewer products than the
exact engine.

Products in millions. The handover's sum is the signature prefix, the conventional leg's
screening and its backward substitution. Ratios are sum ÷ exact.

| Row | Signature, exact | Monte Carlo F4 | Handover, least (boundary) | Handover, most (boundary) |
|---|---:|---:|---:|---:|
| MQ-11, 2⁶⁴ − 59 | 1,744.9 | 1,577.2 (0.904) | 0.904 (2) | 0.968 (7) |
| MQ-11, 2⁶⁴ − 353 | 1,744.9 | 1,577.2 (0.904) | 0.904 (2) | 0.968 (7) |
| MQ-12, 2⁶⁴ − 59 | 12,269.9 | 11,073.3 (0.902) | 0.903 (2) | 0.985 (6) |
| MQ-12, 2⁶⁴ − 353 | 12,269.9 | 11,073.3 (0.902) | 0.903 (2) | 0.985 (6) |
| Eco-13, 2⁶⁴ − 59 (control) | 4,320.1 | 3,669.9 (0.849) | 0.673 (7, 8) | 0.862 (3) |

- **Digests.** All 140 attempts complete, and every Monte Carlo and handover digest equals the
  exact engine's on its row, at seeds 1, 2 and 3.
- **Seeds and primes.** No count depends on the seed, and the two primes give identical counts on
  each MQ row. So the 2⁶⁴ − 353 rows add no information on products; they are M36's untouched
  support, read here because #1417 names the prime, and nothing was chosen from them.

## 2. The prefix buys nothing on dense MQ

MQ-12 at 2⁶⁴ − 59 (2⁶⁴ − 353 is identical):

| Boundary | Seed size | Signature prefix | Screening | Backward | Sum | ÷ exact | Wall ÷ exact, 3 seeds |
|---|---:|---:|---:|---:|---:|---:|---:|
| Monte Carlo F4 | — | 0 | 10,516.8 | 556.5 | 11,073.3 | 0.902 | 1.09–1.11 |
| 2 | 24 | 0.0 | 10,517.9 | 556.5 | 11,074.4 | 0.903 | 1.08–1.15 |
| 3 | 52 | 0.4 | 10,534.7 | 556.4 | 11,091.5 | 0.904 | 1.12–1.14 |
| 4 | 112 | 5.9 | 10,667.9 | 554.9 | 11,228.7 | 0.915 | 1.10–1.13 |
| 5 | 232 | 105.0 | 10,967.5 | 543.3 | 11,615.8 | 0.947 | 1.13–1.19 |
| 6 | 419 | 587.9 | 10,998.5 | 498.6 | 12,085.0 | 0.985 | 1.18–1.19 |
| 7 | 683 | 2,128.9 | 9,500.2 | 380.9 | 12,010.0 | 0.979 | 1.22–1.26 |
| 8 | 980 | 4,834.4 | 6,446.2 | 209.6 | 11,490.2 | 0.936 | 1.26–1.37 |
| 9 | 1,255 | 8,012.3 | 3,466.0 | 54.8 | 11,533.1 | 0.940 | 1.31–1.33 |
| whole run (signature, exact) | — | 12,269.9 | — | — | 12,269.9 | 1.000 | 1.00 (30.5 s) |

The least-product boundary is 2, where the prefix is empty and the handover *is* Monte Carlo F4
(1.1 M products apart). Every later boundary adds products. MQ-11 has the same shape: 0.904 at
boundary 2, rising to 0.968 at 7. On dense MQ the handover passes the rule only because Monte
Carlo F4 already does, by 10%; no prefix improves on it.

Eco-13 is different, as in #1324: boundaries 7 and 8 spend 0.673 of the exact products against
Monte Carlo F4's 0.849, and boundary 7 is the one arm whose development wall reaches the exact
engine's (0.96–1.01 over three seeds; the 2³¹ − 1 read had 1.20).

## 3. What the walls say, and why they do not decide

On these development walls no MQ arm is faster than the exact engine: Monte Carlo F4 is at
1.30–1.40 on MQ-11 and 1.05–1.19 on MQ-12, and the handover is never below it by more than the
spread between seeds. That is #1324 §3's finding again: fewer products, more time, because the
conventional leg pays symbolic preprocessing of the full pair set.

They are staged (`--stages` costs the conventional leg 4–12%), unpinned and loaded, so they are
not the read E's rule asks for. The rule is on products and it is met.

## 4. What the pinned read should be

Written before the read in §5. Through `tools/bench-job`, one worker, grobx default beside:

- **Rows:** MQ-11 and MQ-12 at 2⁶⁴ − 59 and 2⁶⁴ − 353; Eco-13 at 2⁶⁴ − 59 as the control.
- **Arms:** `sig` (exact), `mc`, and `handover` at `continue@8` on MQ (the least-product boundary
  with a real prefix: 0.945 on MQ-11, 0.936 on MQ-12) and at `continue@7` and `continue@8` on
  Eco-13. Boundary 2 need not be timed: it is the `mc` arm.
- **Bar:** at least 1.10× faster than the exact engine reopens the handover (plan §6).
- **Order:** after #1407 and #1408, which speed the exact arm's reducer at 64-bit primes and so
  move the comparand; the product ratios above do not change with them unless they change what
  the engine reduces.

The expectation from §3 is a reject on dense MQ, with Eco-13 at boundary 7 the only arm near the
exact engine. A pinned `mc` on MQ-12 within noise of `sig` would agree with M36's tie there
(26.23 s each) and still be short of 1.10×.

## 5. The pinned read

**Measured at:** Zeebra `3778ffd4` (tag `measured/1424-z0`, package A's Z0 binary, which has #1407
and #1408) and grobx `8005a2a1`, both `--release`. `tools/bench-job` job `8d7bfa9be058` in
**publication mode** on CPUs 8–23 under the exclusive reservation, 2026-12-02; one worker, 9
repetitions, arms rotated. 3 of 135 attempts were flagged contaminated and are excluded. Walls are
process walls. 0.76 bench hours of package E's 3.

Rows are the development rows at 2⁶⁴ − 59 only. §4 also named 2⁶⁴ − 353, but those are untouched
rows of the M37 panel and stay unread until package I; §1 shows the two primes give identical
counts. Both boundaries were run on every row.

Median wall in seconds, and the ratio to `sig` paired per repetition with its 95% bootstrap
interval. Under 1.00 is faster than the exact engine; the bar is 0.909 or less.

| Row | `sig` (s) | `mc` | `handover` at 7 | `handover` at 8 | grobx default |
|---|--:|--:|--:|--:|--:|
| MQ-11 | 3.690 | 1.365 [1.360, 1.370] | 1.492 [1.484, 1.494] | 1.525 [1.523, 1.536] | 0.783 [0.781, 0.789] |
| MQ-12 | 23.558 | 1.276 [1.270, 1.278] | 1.385 [1.381, 1.387] | 1.388 [1.381, 1.391] | 0.845 [0.843, 0.847] |
| Eco-13 (control) | 10.340 | 1.456 [1.440, 1.468] | 1.213 [1.210, 1.221] | 1.216 [1.211, 1.223] | 0.821 [0.815, 0.823] |

- **Reject.** No arm is faster than the exact engine on any row; the nearest is the handover on
  Eco-13 at 1.21. On dense MQ a signature prefix makes Monte Carlo F4 slower, as §2's products
  said it would.
- **The development walls of §3 flattered Eco-13.** Boundary 7 read 0.96–1.01 there and is 1.213
  pinned. The exact arm gained from #1407 and #1408 in between, as §4 warned.
- **Memory.** The conventional leg's process peak is 1.5–2.3× the exact engine's (MQ-12: 718 MiB
  for `sig`, 1,313 for `mc`, 1,571 for the handover at 8).
- **Digests.** Every arm returns the same basis on each row.
- **grobx default is 15–22% faster than `sig` here.** `sig` is `--engine sig`, not the dispatcher
  the scoreboard reads, so these are not D64 figures.

The full report is [`pinned/report.md`](../../research/1417-m37-handover-64-bit/pinned/report.md).

## 6. Not done

- The untouched 2⁶⁴ − 353 rows were not timed.
- Goldilocks, and MQ-13 and above.
- `Boundary::LeadFall` was not run; #1324 found it rarely fires before the signature run ends.
- Neither count includes the final interreduction of either engine.
