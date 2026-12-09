# Cheaper Monte Carlo screening: census, promotion and block policy (#1322)

**Verdict:** adopted. Leading-row promotion and the blocking policy landed. The M36 baseline separately closes the work package's timing gate.

**Status:** M36 package B, laptop stage complete. One change adopted (promotion), one policy
changed (blocks), one of the issue's items rejected on counts (pre-reduced rows), one deferred (the
31-bit lane). The deciding read against grobx plain-only (plan §6, B's go rule) is the bench
host's and waits for package A.
**Measured at:** `dd0ea376` (tag `measured/1322-screening`), `cargo build --release --features
external-runners --example monte_carlo_zeros` (thin LTO), rustc 1.99.1, Threadripper PRO 5995WX,
one worker. Counts are deterministic and do not depend on the machine. Every wall is an
**unpinned development figure** taken beside other sessions' builds and outside a CPU reservation
another session held; none satisfies the deciding-measurement protocol.
**Inputs:** [`monte-carlo-zero-skipping.md`](monte-carlo-zero-skipping.md) (#1184) for the
mechanism and the bound; [`grobx-randomization.md`](grobx-randomization.md) (#714) for grobx's
product counts.

## 1. Result

| Target | Exact wall | Monte Carlo wall (3 seeds) | Ratio | Before (#1184 §6) |
|---|---:|---:|---:|---:|
| MQ11 / Goldilocks | 43.4 s | 4.83 / 4.79 / 4.81 s | 0.111 | 0.48 |
| Katsura-11 / 2^31 − 1 | 7.62 s | 1.14 / 1.25 / 1.15 s | 0.152 | 0.69 |
| MQ10 / 32003 | 1.11 s | 0.206 / 0.206 / 0.211 s | 0.185 | 0.98 |
| MQ10 / 2^31 − 1 | 1.02 s | 0.209 / 0.210 / 0.205 s | 0.206 | 0.97 |
| Eco-12 / 2^64 − 353 | 14.1 s | 3.12 / 3.15 / 3.08 s | 0.221 | 0.81 |
| Cyclic-7 / 2^31 − 1 | 0.216 s | 0.133 / 0.128 / 0.124 s | 0.593 | 1.0 |

Both columns are conventional F4, one worker, default options, and the ratio is the median seed
over the exact run. Every basis equals the exact one by digest at seeds 1, 2 and 3. The *Before*
column is the same ratio from #1184's laptop table, a different machine, so read it as the size of
the change and not as a paired comparison.

The exact conventional route is not Zeebra's best route on these rows; the signature route is.
This table says the screened conventional route is no longer the exact one's equal. Whether it
meets grobx's plain-only route, and where it stands against the signature route, is the bench
host's reading.

## 2. Where the products went

`--census` runs the exact route once, takes each batch matrix from the observer hook before
elimination, and replays it under every variant with a dense-row reference reduction. A product is
one coefficient multiplication. On MQ10 at 2^31 − 1 the exact reference spends 455.2 M products:
381.1 M reducing pair rows against the reducer block and 74.1 M against pivots made on the way.

Three facts explain why #1184's screen was flat on that row:

1. **The reducer block is the cost.** A batch has 49,225 reducer rows over the run against 3,215
   pair rows. Reducing one pair row against them costs 118 k products.
2. **A combination costs about two rows.** Its support is the union of its block's, so its
   reduction costs 226 k products.
3. **Most of the rank needs no reduction.** Of 1,687 pivots, 1,437 are the first row at a pair
   lcm that no reducer leads at. Such a row is monic with a lead of its own: a pivot as it
   stands. The screen found each of them by a combination, at 226 k products apiece.

So the screen reduced 1,818 combinations where the exact route reduced 3,215 rows at half the
price each.

## 3. Variants counted

Products as a fraction of the exact reference, one seed. *Raw* combines unreduced rows, as #1184
does. *Reduced* first reduces every row against the reducer block and combines the results (the
issue's item 1, msolve's `-l 44` shape). *Promoted* takes the first monic pair row at each
uncovered lead as a pivot, unreduced, and screens the rest. `t` is the zero residuals that close a
block.

| Variant | MQ10 m31 | MQ10 32003 | Cyclic-7 | Katsura-11 | Eco-12 | MQ11 |
|---|---:|---:|---:|---:|---:|---:|
| exact, promoted | 0.654 | 0.654 | 0.690 | 0.787 | 0.703 | 0.874 |
| raw, √N, t = 1 | 0.927 | 0.927 | 1.111 | 0.882 | 1.149 | 0.596 |
| raw, √N, t = 2 (#1184) | 0.999 | 0.999 | 1.200 | 0.942 | 1.210 | 0.636 |
| reduced + promoted, √N, t = 2 | 0.643 | 0.643 | 0.599 | 0.751 | 0.684 | 0.814 |
| raw + promoted, √N, t = 1 | 0.104 | 0.104 | 0.327 | 0.108 | 0.109 | 0.101 |
| raw + promoted, √N, t = 2 | 0.152 | 0.152 | 0.409 | 0.153 | 0.151 | 0.132 |
| raw + promoted, √(3N), t = 1 | 0.089 | 0.089 | 0.339 | 0.101 | 0.098 | 0.092 |
| raw + promoted, √(3N), t = 2 | 0.119 | 0.119 | 0.394 | 0.130 | 0.126 | 0.111 |
| raw + promoted, 64 doubling, t = 1 | 0.079 | 0.079 | 0.379 | 0.089 | 0.084 | 0.080 |
| **raw + promoted, 64 doubling, t = 2** | 0.092 | 0.092 | 0.408 | 0.103 | 0.096 | 0.086 |
| raw + promoted, one block, t = 2 | 0.112 | 0.112 | 0.585 | 0.182 | 0.168 | 0.150 |

| Target | Exact products | Pair rows | Pivots | Rows after promotion | Pivots after promotion |
|---|---:|---:|---:|---:|---:|
| MQ10 | 455.2 M | 3,215 | 1,687 | 1,778 | 250 |
| Cyclic-7 | 95.8 M | 4,511 | 2,405 | 2,691 | 585 |
| Katsura-11 | 3,772 M | 7,438 | 3,502 | 4,464 | 528 |
| Eco-12 | 6,313 M | 12,990 | 6,659 | 7,207 | 876 |
| MQ11 | 18,758 M | 10,365 | 4,072 | 7,059 | 766 |

The two MQ10 columns agree because the census fixes `t` and the matrices have the same shape at
both primes.

## 4. Dispositions

- **Promotion: adopted.** At √N and `t = 2` it removes 79–88% of the screen's products on five
  columns and 66% on Cyclic-7. It is sound without argument: a promoted row is an original row of the matrix, left
  in place, so the row space is untouched, and the bound's events are unchanged in kind and fewer
  in number.
- **Combinations from pre-reduced rows (item 1): rejected.** Reducing every row against the
  reducer block is the cost the mode exists to avoid. With promotion it is 0.60–0.81 of exact
  against 0.09–0.41 for raw rows.
- **Block policy (item 2): 64 rows doubling, adopted as the default.** It is the cheapest at
  `t = 2` on five targets and ties √N on Cyclic-7 (0.408 against 0.409). √(3N) is between the two.
  One block per batch is worse everywhere: its combinations are too wide. `BlockPolicy::Sqrt` and
  `Fixed` stay selectable. Ordering the rows by lead so that a block's rows are alike was also
  counted and made no difference (0.084–0.147 against 0.079–0.152 on MQ10), so it is not kept.
- **Stop rule (item 3): no separate setting.** #1326's failure-indexed strength already gives one
  zero at a 64-bit prime and two at a 31-bit prime under one stated bound. The census prices the
  second zero at 20–32% of the screen's products under √N and 7–14% under doubling.
- **The 31-bit lane under the mode (item 4): deferred.** The screen's arithmetic is generic field
  arithmetic. After promotion the screen is a minority of the wall on four of five rows (§5), the
  lane's default adoption is open in PR #1320, and whether the 31-bit field is scored is an open
  owner question (plan §11).

**grobx.** On MQ10 at 2^31 − 1 the shipped screen now spends 42.0 M products. grobx's plain-only
route spends 41.5 M matrix products for the whole run, and 278.9 M with its combinations off
(`grobx-randomization.md`, *Work*); the exact-promoted reference here is 297.8 M. The counters
are not the same counter, so this is a consistency check and not a ratio. It does say the two
routes are now doing the same kind of work.

## 5. Stage attribution

One run each, seed 1, `--stages`. Seconds.

| Target | Route | Wall | Symbolic | Elimination | Interreduction |
|---|---|---:|---:|---:|---:|
| MQ10 m31 | exact | 1.060 | 0.088 | 0.912 | 0.014 |
| | Monte Carlo | 0.193 | 0.074 | 0.073 | 0.012 |
| Cyclic-7 | exact | 0.211 | 0.033 | 0.126 | 0.006 |
| | Monte Carlo | 0.126 | 0.032 | 0.048 | 0.006 |
| Katsura-11 | exact | 7.559 | 0.426 | 6.840 | 0.098 |
| | Monte Carlo | 1.178 | 0.397 | 0.518 | 0.090 |
| Eco-12 | exact | 14.242 | 1.386 | 11.924 | 0.551 |
| | Monte Carlo | 3.186 | 1.235 | 1.046 | 0.566 |
| MQ11 | exact | 43.391 | 1.242 | 41.146 | 0.346 |
| | Monte Carlo | 4.810 | 1.149 | 2.817 | 0.329 |

Elimination, which includes the screen, falls by 11–15× on four rows and 2.6× on Cyclic-7. What is
left is no longer mostly linear algebra: symbolic preprocessing is 34–39% of the Monte Carlo wall
on MQ10, Katsura-11 and Eco-12, and interreduction is 18% on Eco-12. Those stages are the same
code on both routes.

## 6. Left open

- **B's go rule** (plan §6): conventional + Monte Carlo within 1.25× of grobx plain-only on two
  regimes, read on the bench host after package A freezes Z0.
- **Symbolic preprocessing under the mode.** It is now the largest stage on three rows. The
  parallel-symbolic work (#861, #888) was sized against an elimination-dominated profile.
- **Promotion in the exact route** (#1423): the shipped forward pass already promotes a row that
  arrives first at its lead, but only 896 of MQ10's 1,437 do. Taking them first is 0.61x the
  exact route's products on MQ10; see [`exact-pass-promotion.md`](exact-pass-promotion.md).
- **Cyclic-7.** 585 of 2,691 screened rows are pivots, more than twice the share elsewhere, so the
  screen saves less. Nothing here addresses that.
- **Zero combinations.** They are 5–17% of combinations under doubling in the shipped screen, and
  24% on MQ10 at 32003, where a block takes three zeros. A block that the previous
  batch's pattern predicts to be dependent could be tested wider still.
- **The 31-bit lane in the screen's reduction loop**, if the 31-bit field is scored.

## 7. Reproduce

```sh
cargo build --release --features external-runners --example monte_carlo_zeros
B=target/release/examples/monte_carlo_zeros
$B --target mq10-m31 --census                 # §3, one JSON line per variant
$B --target mq10-m31 --seeds 1,2,3            # §1
$B --target mq10-m31 --seeds 1 --stages       # §5
$B --target mq10-m31 --seeds 1 --block sqrt   # the √N control
```

Targets: `mq10-m31`, `mq10-32003`, `cyclic7-m31`, `katsura11-m31`, `eco12-wide64`,
`mq11-goldilocks`.
