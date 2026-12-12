# Id-backed signature-basis terms: the default decision (#1240)

**Verdict:** adopted. Id-backed terms are on by default.

**Status:** M37 package D. **Adopted: `SigF4Options::id_terms` is on by default.** The gate is met
on every count.
**Measured at:** `561fc39b` (tag `measured/1240-id-terms-default`): `origin/main` at `811e4d67`
plus the dispatcher switch, with the default still off. `examples/m34_matrix.rs` built with
`--release` (thin LTO, 16 codegen units), plain (sha256 `03636d2e4373cc91…`) for every timed
attempt and with `--features research-sigf4` (`fbcf98cccce287b4…`) for the work counters. Every
arm names its flags, so no attempt depends on the default.
**Mode.** Development, bench host, 2026-12-02, no reservation held, other agents free to build
beside it. One worker: `taskset` to CPU 40 (2³¹ − 1) and CPU 56 (2⁶⁴ − 59), the two fields in
parallel on separate CCDs, 5 rounds. Sixteen workers: `taskset -c 32-47`, alone, 3 rounds. The
arm order rotates by round and is reversed on odd rounds. Time is `call_ns`, memory is
`call_peak_rss_bytes`, both medians; ratios are paired by round.
**Rows.** Ten development rows of [`m37-z0-scores.md`](m37-z0-scores.md) at 2³¹ − 1 (`m31`) and
2⁶⁴ − 59 (`w59`), `--engine adaptive`. Every attempt is routed to the signature engine.
**Evidence:** [`research/1240-id-terms-default/`](../../research/1240-id-terms-default/README.md).
**Earlier stages:** [`sigf4-id-terms.md`](sigf4-id-terms.md) (laptop),
[`m37-output-type.md`](m37-output-type.md) (#1342).

## 1. The gate, written before the read

Committed in the evidence directory's README at `561fc39b`, before any attempt ran. Id-backed
terms become the default if all three hold:

1. **Time.** No row's median paired ratio, on ÷ off, is above 1.02 at 1 worker or at 16, through
   the polynomial entry point and through `--column-basis`.
2. **Same work.** Every `reduced-basis-v1` digest and every work counter is unchanged.
3. **Memory.** With `--column-basis` on both arms, the library's peak falls by at least 20% on
   two of the three memory rows: Eco-13, Chandrasekhar-H 13, Katsura-12.

A pair above 1.02 was to be re-read once before counting as a miss. None was, so nothing was
re-read and no corrective change was made.

## 2. Result

| Clause | Read | Verdict |
|---|---|---|
| Time, 1 worker | 40 pairs, on ÷ off 0.904–1.002 | met |
| Time, 16 workers | 16 pairs, on ÷ off 0.921–0.977 | met |
| Digests | 496 attempts, one digest per row | met |
| Work counters | 17 counters on 20 rows, none differs | met |
| Memory | 3 of 3 rows at both fields, 38–50% | met |

- **Id-backed terms are faster, not only smaller.** 55 of 56 pairs are under 1.00. The largest
  ratio is 1.002, Katsura-13 at 2³¹ − 1.
- **Memory through the polynomial entry point** falls by 39–45% on Eco, 10–18% on Katsura,
  Chandrasekhar-H and Noon, and by nothing on dense MQ. The returned hash maps hold the peak there, as #1342
  found.
- **With the column basis** the cut is 38–52% on all twenty rows.

## 3. One worker

Five rounds. *Off* is `--no-id-terms`, *on* is `--id-terms`, *columns* adds `--column-basis` to
both.

| Row | Off (s) | On ÷ off | Off, columns (s) | On ÷ off, columns | Peak off | Peak on | Peak off, columns | Peak on, columns | Cut, columns |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-12@m31` | 1.05 s | 0.956 | 1.04 s | 0.948 | 98 MiB | 60 MiB | 98 MiB | 56 MiB | 43.0% |
| `eco-13@m31` | 6.57 s | 0.973 | 6.58 s | 0.967 | 394 MiB | 218 MiB | 394 MiB | 216 MiB | 45.2% |
| `katsura-12@m31` | 1.60 s | 0.961 | 1.53 s | 0.956 | 181 MiB | 159 MiB | 181 MiB | 111 MiB | 38.4% |
| `katsura-13@m31` | 13.28 s | 1.002 | 12.66 s | 0.977 | 752 MiB | 665 MiB | 751 MiB | 430 MiB | 42.7% |
| `gen-chandrasekhar-h-12@m31` | 3.38 s | 0.961 | 3.44 s | 0.944 | 337 MiB | 304 MiB | 336 MiB | 187 MiB | 44.3% |
| `gen-chandrasekhar-h-13@m31` | 17.17 s | 0.957 | 17.99 s | 0.962 | 1264 MiB | 1139 MiB | 1264 MiB | 630 MiB | 50.2% |
| `mq-full-11-s0@m31` | 1.08 s | 0.975 | 1.00 s | 0.945 | 146 MiB | 145 MiB | 126 MiB | 65 MiB | 48.3% |
| `mq-full-12-s0@m31` | 7.02 s | 0.995 | 6.64 s | 0.979 | 491 MiB | 490 MiB | 452 MiB | 217 MiB | 52.0% |
| `noon-9@m31` | 1.07 s | 0.923 | 0.99 s | 0.939 | 249 MiB | 219 MiB | 249 MiB | 130 MiB | 47.6% |
| `noon-10@m31` | 8.31 s | 0.938 | 7.94 s | 0.923 | 1445 MiB | 1188 MiB | 1445 MiB | 710 MiB | 50.8% |
| `eco-12@w59` | 1.43 s | 0.964 | 1.51 s | 0.959 | 104 MiB | 61 MiB | 103 MiB | 61 MiB | 40.9% |
| `eco-13@w59` | 9.73 s | 0.980 | 9.57 s | 0.964 | 415 MiB | 228 MiB | 415 MiB | 228 MiB | 45.1% |
| `katsura-12@w59` | 2.77 s | 0.974 | 2.59 s | 0.973 | 185 MiB | 155 MiB | 185 MiB | 113 MiB | 38.8% |
| `katsura-13@w59` | 20.30 s | 0.977 | 19.71 s | 0.984 | 763 MiB | 655 MiB | 763 MiB | 433 MiB | 43.3% |
| `gen-chandrasekhar-h-12@w59` | 4.11 s | 0.981 | 4.06 s | 0.959 | 355 MiB | 300 MiB | 355 MiB | 200 MiB | 43.8% |
| `gen-chandrasekhar-h-13@w59` | 21.24 s | 0.984 | 20.97 s | 0.970 | 1300 MiB | 1130 MiB | 1300 MiB | 674 MiB | 48.1% |
| `mq-full-11-s0@w59` | 3.08 s | 0.998 | 3.06 s | 0.991 | 145 MiB | 144 MiB | 127 MiB | 71 MiB | 44.1% |
| `mq-full-12-s0@w59` | 19.77 s | 0.993 | 19.66 s | 0.985 | 491 MiB | 491 MiB | 457 MiB | 222 MiB | 51.3% |
| `noon-9@w59` | 1.09 s | 0.947 | 1.03 s | 0.904 | 249 MiB | 219 MiB | 249 MiB | 130 MiB | 47.6% |
| `noon-10@w59` | 8.20 s | 0.968 | 7.82 s | 0.934 | 1446 MiB | 1189 MiB | 1445 MiB | 710 MiB | 50.9% |

- **Dense MQ** is the one family where the column basis alone already lowers the peak (491 to
  452–457 MiB): its output is large beside its signature phase. Ids then halve what is left.
- **Noon-10** falls from 1,445 to 710 MiB. It was not a memory row in the plan.

## 4. Sixteen workers

Three rounds on CPUs 32–47.

| Row | Off (s) | On ÷ off | Off, columns (s) | On ÷ off, columns | Peak off | Peak on | Peak off, columns | Peak on, columns | Cut, columns |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@m31` | 5.10 s | 0.961 | 5.04 s | 0.966 | 432 MiB | 259 MiB | 431 MiB | 250 MiB | 42.1% |
| `katsura-12@m31` | 0.81 s | 0.942 | 0.76 s | 0.935 | 195 MiB | 171 MiB | 189 MiB | 117 MiB | 38.0% |
| `mq-full-12-s0@m31` | 3.04 s | 0.977 | 2.87 s | 0.954 | 498 MiB | 496 MiB | 460 MiB | 225 MiB | 51.2% |
| `noon-9@m31` | 1.13 s | 0.958 | 1.06 s | 0.926 | 262 MiB | 231 MiB | 262 MiB | 145 MiB | 44.4% |
| `eco-13@w59` | 6.68 s | 0.970 | 6.64 s | 0.973 | 461 MiB | 273 MiB | 454 MiB | 271 MiB | 40.2% |
| `katsura-12@w59` | 0.89 s | 0.939 | 0.86 s | 0.921 | 196 MiB | 168 MiB | 189 MiB | 118 MiB | 37.6% |
| `mq-full-12-s0@w59` | 4.01 s | 0.948 | 3.83 s | 0.960 | 497 MiB | 493 MiB | 456 MiB | 221 MiB | 51.6% |
| `noon-9@w59` | 1.15 s | 0.958 | 1.09 s | 0.931 | 262 MiB | 232 MiB | 262 MiB | 144 MiB | 45.1% |

The laptop stage left the parallel cascade unread and found symbolic preprocessing 1–11% slower.
Neither shows as a slower call here, at either worker count.

## 5. Same work

- **Digests.** All 496 timed attempts complete, and each row has one digest across its arms and
  worker counts.
- **Shape.** Within every cell the route, batch count, matrix extents and basis size are equal
  across the four arms.
- **Counters.** The dispatcher's reply carries no work counters, so the forced signature engine
  was run once per row and arm with `--stages`. All 17 counters agree on all 20 rows: batches,
  pairs created and singular, the five rejection counts, targets, reducer rows, reductions to
  zero, zero rows, coefficient products, products on zero rows, the matrix extents and the
  signature basis' size.
- The unit tests (`test_id_terms_*`) also compare pair and batch traces, on 12 configurations.

## 6. What changed

- `SigF4Options::id_terms` defaults to `true`. `false` restores full terms.
- `F4Options::signature_id_terms` is new and on at every preset. It is how the switch reaches the
  signature engine under `GradedEngine::Adaptive`, which the forced-engine option never did.
- `m34_matrix` takes `--id-terms` and `--no-id-terms` on every arm.
- #933's symbolic replay reads full terms off its own threads and panics on ids. Its test and
  `sig_f4_study --symbolic` now set `id_terms: false`. `sig_f4_study` keeps full terms unless
  `--id-terms` is given, so earlier study records keep their meaning.

**For the publication read** (package I), built with `--release` and no feature, the two arms
are, per row and worker count:

```
m34_matrix --catalog <record.json> --id <row>@<field> --engine adaptive --workers <N> --no-id-terms
m34_matrix --catalog <record.json> --id <row>@<field> --engine adaptive --workers <N> --id-terms
```

Add `--column-basis` to both for the memory rows. Naming the flag on both arms keeps the argv
valid on either side of this change.

## 7. Against M, and what is next

Library peak at M = 1.5 from `m37-z0-scores.md` §4, against the new default with the column
basis, one worker:

| Row | Peak at M = 1.5 | New default, columns | Met |
|---|--:|--:|---|
| `eco-13@m31` | 91 MiB | 216 MiB | no |
| `eco-13@w59` | 120 MiB | 228 MiB | no |
| `gen-chandrasekhar-h-12@m31` | 160 MiB | 187 MiB | no |
| `gen-chandrasekhar-h-12@w59` | 221 MiB | 200 MiB | yes |
| `gen-chandrasekhar-h-13@m31` | 549 MiB | 630 MiB | no |
| `gen-chandrasekhar-h-13@w59` | 760 MiB | 674 MiB | yes |
| `katsura-12@m31` | 82 MiB | 111 MiB | no |
| `katsura-12@w59` | 109 MiB | 113 MiB | no |

Two of eight. M is read through the polynomial entry point unless package I decides otherwise,
and there no row meets it. The signature phase now holds the peak on these rows, which is the
moment #1415's rows are counted to cut by 23–37%.

## 8. The pinned read

**Measured at:** `a4ddd683` (PR #1494's head, tag `measured/1240-id-terms-pinned`), one
`m34_matrix` built from `git archive` with `--release`, `--engine adaptive`, each arm naming its
flag. `tools/bench-job` job `acf9a6a6c224` in **publication mode** on CPUs 8–23 under the
exclusive reservation, 2026-12-02; 5 repetitions, arms rotated; 300 attempts, none flagged
contaminated. Walls and peaks are the process's. 0.80 bench hours of package D's 3.

Ratio to full terms (`--no-id-terms`), paired per repetition; the gate's line is 1.02.

| Row | On, 1 worker | On, 16 workers | On with column basis, 1 worker | Process peak, column basis: off → on (MiB) | Cut |
|---|--:|--:|--:|--:|--:|
| `eco-13@m31` | 0.971 | 0.968 | 0.959 | 394 → 216 | 45.1% |
| `katsura-12@m31` | 0.987 | 0.968 | 0.936 | 181 → 112 | 38.4% |
| `gen-chandrasekhar-h-13@m31` | 0.991 | 0.974 | 0.957 | 1264 → 636 | 49.7% |
| `mq-full-12-s0@m31` | 0.979 | 0.988 | 0.944 | 452 → 289 | 36.1% |
| `noon-9@m31` | 0.963 | 0.979 | 0.905 | 249 → 135 | 46.0% |
| `eco-13@w59` | 0.982 | 0.978 | 0.969 | 415 → 228 | 45.1% |
| `katsura-12@w59` | 0.984 | 0.965 | 0.951 | 185 → 114 | 38.4% |
| `gen-chandrasekhar-h-13@w59` | 0.987 | 0.962 | 0.958 | 1300 → 734 | 43.6% |
| `mq-full-12-s0@w59` | 0.992 | 0.972 | 0.977 | 457 → 333 | 27.3% |
| `noon-9@w59` | 0.966 | 0.975 | 0.912 | 250 → 156 | 37.6% |

- **The gate holds pinned.** No median is above 0.992 at either worker count, every attempt on a
  row returns one digest, and the peak falls 38–50% on the three memory rows at both fields.
- **Two intervals cross 1.02** at five repetitions: `gen-chandrasekhar-h-13@m31` at one worker
  ([0.980, 1.070]) and `gen-chandrasekhar-h-13@w59` at 16 ([0.885, 1.054]). Their medians are
  0.991 and 0.962.
- The peaks here are whole-process peaks, where §3 reads `call_peak_rss_bytes`; the two agree to
  within 60 MiB except on dense MQ, where the process peak is higher.

The full report is [`pinned/report.md`](../../research/1240-id-terms-default/pinned/report.md).

## 9. Not measured, and uncertain

- **Development mode.** No reservation, and another agent compiled during the one-worker read.
  Ratios are paired within a round, and the two fields ran at once on separate CCDs. The memory
  figures do not depend on the mode; the 2–8% speedups are not publication figures.
- **Three rounds at 16 workers** is a small sample for a 1.02 line. The largest ratio there is
  0.977.
- **Only the signature route was read.** No row here falls back to conventional F4, where the
  option is inert.
- **Untouched rows** were not read: BabyBear, `wide64` and the three M36 rows are package I's.
- **KoalaBear, GF(2) and primes under 46,341** were not read for time. The tests cover the small
  lanes for equality only.
- **The counters come from the forced engine**, whose limits differ from the dispatcher's. The
  dispatched attempts agree on batches, extents and digests.
- **Research builds.** `research-sigf4` and `research-sigf4-replay` were tested after the flip.
  The other research feature sets run nightly and were not run here.

## Instrument retired

The research features this note names (`research-sigf4-replay`) left the tree in #1303. `6f22e1e7`
is the last commit that carried it; build from there to rerun a figure that needs one.
