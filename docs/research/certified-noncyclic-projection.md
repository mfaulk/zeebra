# Certifying a derogatory last operator after one Wiedemann projection (#1264)

**Verdict:** adopted. A certified noncyclic projection can stop Wiedemann retries. The [early recurrence stop](wiedemann-early-stop.md) followed separately.

**Status:** Implemented (step 2 of #1264). The early Berlekamp–Massey stop (step 3) followed in
#1274: [`wiedemann-early-stop.md`](wiedemann-early-stop.md).
**Measured at:** `53897406` (this change) against `740097a1` (`main` before it), with
`examples/lex_pipeline.rs`, arms `adaptive` and `wiedemann`, `--budget lifted`.
**Machine:** M4 Pro laptop (macOS, arm64), unpinned (no `taskset`), no RSS, one worker, n = 5 per
build and arm, the two builds alternating within each repetition. Both builds used release with
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`.
**Records:** `research/1264-certified-noncyclic/` (`ab.jsonl.gz`, the driver `ab.py`, and
`summarize.py`, which prints the table below).

## The certificate

Scalar Wiedemann on the last operator `T` reads `s_k = u·T^k·1` for `k < 2D` and takes its minimal
recurrence `p_u`. `p_u` divides the minimal polynomial of `1` under `T`. If `deg p_u = m < D` and
`p_u(T)·1 = 0`, then `dim K[T]·1 = m < D`. Then `x_{N-1}` does not generate the quotient algebra,
and no projection can give the full-degree recurrence the shape route needs. Before this change,
`try_conversion` spent two more projections, each `2D − 1` products and a Berlekamp–Massey run,
before falling back.

`reconstruct` now evaluates `p_u(T)·1` by Horner's rule in `m` forward products, polling
`FglmControl` every `SAFE_POINT_STRIDE` products. A closed recurrence ends the attempts at once. A
short recurrence that does not close came from an unlucky projection, and the next projection is
tried as before. The fallback reason is still `WiedemannFallback::NonCyclicProjection`, so
`wiedemann_attempts == 1` with that reason is the certified case. The certificate is exact and
deterministic: it adds no new way to reject a basis, and it changes no returned basis.

The new `FglmStatistics::wiedemann_products` counts the products the attempts applied. Before this
change each attempt applied exactly `2D − 1`, so the table's baseline counts are
`attempts × (2D − 1)`.

## Before and after

Conversion medians are in ms. Products are machine independent; times are this laptop's.

| row | arm | D | attempts base → new | products base → new | ratio | conversion ms base | new | median ratio | digests equal |
|---|---|---:|---|---:|---:|---:|---:|---:|---|
| `cyclic-6` | adaptive | 156 | 3 → 1 | 933 → 359 | 0.38 | 1.9 | 1.5 | 0.77 | yes |
| `cyclic-6` | wiedemann | 156 | 3 → 1 | 933 → 359 | 0.38 | 2.0 | 1.4 | 0.71 | yes |
| `cyclic-7` | adaptive | 924 | 3 → 1 | 5,541 → 2,050 | 0.37 | 173.5 | 90.0 | 0.52 | yes |
| `cyclic-7` | wiedemann | 924 | 3 → 1 | 5,541 → 2,050 | 0.37 | 175.0 | 90.6 | 0.52 | yes |
| `wdns-4-6` | adaptive | 2,592 | 3 → 1 | 15,549 → 6,479 | 0.42 | 523.0 | 486.0 | 0.93 | yes |
| `wdns-4-6` | wiedemann | 2,592 | 3 → 1 | 15,549 → 6,479 | 0.42 | 526.0 | 490.0 | 0.93 | yes |
| `wdnr-4-6` | adaptive | 2,592 | 3 → 1 | 15,549 → 6,479 | 0.42 | 518.3 | 483.2 | 0.93 | yes |
| `wdnr-4-6` | wiedemann | 2,592 | 3 → 1 | 15,549 → 6,479 | 0.42 | 522.8 | 487.0 | 0.93 | yes |
| `wd-4-6` | adaptive | 1,296 | 1 → 1 | 2,591 → 2,591 | 1.00 | 14.1 | 13.9 | 0.99 | yes |
| `wd-4-6` | wiedemann | 1,296 | 1 → 1 | 2,591 → 2,591 | 1.00 | 14.0 | 13.9 | 0.99 | yes |
| `wd-4-8` | adaptive | 4,096 | 1 → 1 | 8,191 → 8,191 | 1.00 | 70.4 | 71.6 | 1.02 | yes |
| `wd-4-8` | wiedemann | 4,096 | 1 → 1 | 8,191 → 8,191 | 1.00 | 71.0 | 70.4 | 0.99 | yes |
| `wdsq-4-6` | adaptive | 2,592 | 1 → 1 | 5,183 → 5,183 | 1.00 | 48.6 | 48.5 | 1.00 | yes |
| `wdsq-4-6` | wiedemann | 2,592 | 1 → 1 | 5,183 → 5,183 | 1.00 | 48.3 | 48.3 | 1.00 | yes |
| `wdcu-3-8` | adaptive | 1,536 | 1 → 1 | 3,071 → 3,071 | 1.00 | 18.3 | 18.3 | 1.00 | yes |
| `wdcu-3-8` | wiedemann | 1,536 | 1 → 1 | 3,071 → 3,071 | 1.00 | 18.4 | 18.4 | 1.00 | yes |
| `katsura-9` | adaptive | 256 | 0 → 0 | 0 → 0 | — | 19.2 | 19.2 | 1.00 | yes |
| `katsura-9` | wiedemann | 256 | 1 → 1 | 511 → 511 | 1.00 | 20.2 | 20.7 | 1.02 | yes |
| `katsura-10` | adaptive | 512 | 0 → 0 | 0 → 0 | — | 120.6 | 117.3 | 0.97 | yes |
| `katsura-10` | wiedemann | 512 | 1 → 1 | 1,023 → 1,023 | 1.00 | 145.2 | 142.8 | 0.98 | yes |

- **Derogatory rows.** Each makes one attempt. Products fall to 0.37–0.42 of the baseline, as
  #1264 predicted from the #1017 counts. The closure costs `m` = 48, 203 and 1,296 products. On
  `cyclic-7` the conversion takes 0.52 of its baseline time, because the discarded projections
  were 69% of it (#1017 §5.3). On `wdns`/`wdnr-4-6` the classical walk after the fallback
  dominates, so the time ratio is 0.93.
- **Controls.** The shape rows succeed on their first projection, which has full degree, so the
  closure test never runs. Their products are identical and their times are within noise. Adaptive
  declines `katsura-9/10` (`DenseOperator`) before any attempt.
- **Digests.** Every row's `m33-basis-v1` digest is the same in both builds and every repetition.

## Not done

- **The early Berlekamp–Massey stop (#1264 step 3).** Done in #1274
  ([`wiedemann-early-stop.md`](wiedemann-early-stop.md)): `cyclic-7` reaches 0.13 of the baseline
  products under a budget that keeps the shape rows within 2%. As first scoped here, it would stop the sequence once the linear
  complexity has been stable for a window, and test closure there. From the counts, it would take
  `cyclic-7` to about 0.12 of its baseline products. Stopping early needs an incremental recurrence
  or repeated batch runs, which would cost the shape rows (the common case) extra work in exchange
  for savings on a fallback. That trade needs its own measurement, in #1274.
- **Bench-host times.** The figures above are laptop development figures. Product counts transfer
  between machines; the time ratios against grobx's lex route belong to the bench host (#1039).
