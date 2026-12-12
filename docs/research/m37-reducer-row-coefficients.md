# Reducer rows that share their element's coefficients (#1415, steps 2 and 3)

**Verdict:** adopted. Shared reducer-row coefficients are on by default after the re-count and pinned read.

**Status:** M37 package D. **Re-count: go. Adopted: `SigF4Options::shared_coefficients` is on by
default.** The gate is met on the code that ships. It was not met on two earlier builds of the
loop, and the third read came after one more change than the gate allowed for; §4 has the
sequence. A pinned read of the PR head confirms it (§6).
**Measured at:** the re-count at `42eb0a30` (tag `measured/1415-recount`): `origin/main` at
`e41edbf3` plus a harness-only edit to `examples/sig_f4_study.rs`. The read at `39ccf106` (tag
`measured/1415-reducer-rows`), with the default still off. `examples/m34_matrix.rs` built with `--release` (thin LTO, 16 codegen units):
plain at `39ccf106` (sha256 `884e4a6bffc16b14…`) for the off and on arms, plain at `42eb0a30`
(`462422f0349ef178…`) for the `main` arm, and with `--features research-sigf4` at `39ccf106`
(`61607c696623aa5f…`) for the work counters. The off and on arms name their flag, so neither
depends on the default. The pinned read of §6 at `66b4170f` (tag `measured/1415-pinned`), in
publication mode, with `883d1a77` as its `main` arm.
**Mode.** Development, bench host, 2026-12-02, no reservation held, other agents free to build
beside it. One worker: `taskset -c 20`, 5 rounds. Sixteen workers: `taskset -c 16-31`, 3 rounds.
The arm order rotates by round and is reversed on odd rounds. Time is `call_ns`, memory is
`call_peak_rss_bytes`, both medians; ratios are paired by round. The re-count's bytes are
lengths times a `size_of` and are deterministic; its resident figures are `VmRSS` sampled every
20 ms, three runs a row.
**Rows.** Ten development rows of [`m37-z0-scores.md`](m37-z0-scores.md) at 2³¹ − 1 (`m31`) and
2⁶⁴ − 59 (`w59`), `--engine adaptive --column-basis`. Every attempt is routed to the signature
engine.
**Evidence:** [`research/1415-reducer-row-coefficients/`](../../research/1415-reducer-row-coefficients/README.md).
**Earlier stages:** [`m37-row-coefficient-count.md`](m37-row-coefficient-count.md) (step 1's
count), [`m37-id-terms-default.md`](m37-id-terms-default.md) (#1240),
[`m37-output-type.md`](m37-output-type.md) (#1342).

## 1. The re-count

Step 1's count was a no-go for steps 1–3 on their own, because the returned hash-map basis held
the peak. Since then the basis can be returned as rows over shared columns (#1342) and the
signature basis holds 12-byte terms (#1240), so the count was repeated on `main` before any code.

**Go rule, written first:** go to the prototype only if the counted cut in the library's peak
from steps 1–3 is at least 20% of the sampled peak on two of Eco-13, Chandrasekhar-H 13 and
Katsura-12, at either field, with `--column-basis` on.

**What holds the peak now.** The signature phase, in one batch, at both fields: batch 16 of 27 on
Eco-13, 11 of 14 on Chandrasekhar-H 13, 10 of 12 on Katsura-12. Final interreduction is below it
on every row, so nothing was counted for it. In that batch the reducer block is 54–78% of the
counted peak and its coefficients are half the block.

**The batch at the peak** (counts; bytes in MiB)

| Row | batch | columns | reducer rows | reducer entries | target entries | basis before it | tables and queue | reducer block | **its coefficients** | share of the sampled peak |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-13@m31 | 16 | 20,755 | 18,331 | 8,251,309 | 638,881 | 34 | 27 | 126 | **63** | 29.5% |
| gen-chandrasekhar-h-13@m31 | 11 | 27,798 | 19,529 | 23,285,891 | 2,343,393 | 126 | 137 | 355 | **178** | 27.6% |
| katsura-12@m31 | 10 | 10,779 | 8,688 | 5,173,529 | 159,933 | 16 | 3 | 79 | **39** | 35.2% |
| eco-13@w59 | 16 | 20,755 | 18,331 | 8,251,309 | 638,881 | 34 | 27 | 126 | **63** | 27.6% |
| gen-chandrasekhar-h-13@w59 | 11 | 27,798 | 19,529 | 23,285,891 | 2,343,393 | 126 | 137 | 355 | **178** | 26.4% |
| katsura-12@w59 | 10 | 10,779 | 8,688 | 5,173,529 | 159,933 | 16 | 3 | 79 | **39** | 34.8% |

**What each step removes from the counted peak** (MiB; share of the sampled library peak)

| Row | counted peak | set by | step 1 | step 2 | step 3 | step 1+2 | step 1+2+3 | then set by |
|---|---:|---|---:|---:|---:|---:|---:|---|
| eco-13@m31 | 204 | batch 16 | 36 (16.7%) | 63 (29.5%) | 18 (8.4%) | 99 (46.2%) | 116 (54.2%) | batch 16 |
| gen-chandrasekhar-h-13@m31 | 663 | batch 11 | 100 (15.6%) | 171 (26.5%) | 50 (7.8%) | 272 (42.3%) | 320 (49.7%) | batch 10 |
| katsura-12@m31 | 101 | batch 10 | 21 (18.4%) | 39 (35.2%) | 10 (9.2%) | 60 (53.6%) | 68 (61.0%) | interreduction, matrix built |
| eco-13@w59 | 204 | batch 16 | 36 (15.6%) | 63 (27.6%) | 18 (7.8%) | 99 (43.2%) | 116 (50.6%) | batch 16 |
| gen-chandrasekhar-h-13@w59 | 663 | batch 11 | 100 (14.8%) | 171 (25.3%) | 50 (7.4%) | 272 (40.4%) | 320 (47.4%) | batch 10 |
| katsura-12@w59 | 101 | batch 10 | 21 (18.2%) | 39 (34.8%) | 10 (9.1%) | 60 (53.0%) | 68 (60.4%) | interreduction, matrix built |

Step 1 is columns and values in separate arrays (the 4 bytes of padding in a `(u32, F)`), step 2
is a reducer row as columns and a reference to its element's coefficients, step 3 is 2-byte
columns; every batch on these rows has at most 2¹⁶ columns. The counted peak is 0.89–1.03 of the
sampled one.

Two things the count found that step 1's note did not have:

- **A coefficient is 8 bytes at both fields.** `Zp2147483647` is a `u64`, so a stored term is
  12 bytes and a `(u32, F)` is 16 at `m31` as at `w59`, and the counts are the same at both.
- **The 31-bit lane does not lower the peak.** At `m31` 9–17 of a row's batches reduce in the
  lane, whose rows are 8 bytes an entry. But the block is built as field rows first and converted
  after, so the high-water mark is the field form.

**Verdict: go.** Steps 1–3 count 54.2%, 49.7% and 61.0% of the sampled peak at `m31` and 50.6%,
47.4% and 60.4% at `w59`: three of three rows at each field. Steps 1 and 2 alone are 40–54%.

## 2. The prototype

`SigF4Options::shared_coefficients`, and `F4Reduction::signature_shared_coefficients` through the
dispatcher; `m34_matrix --shared-coefficients` and `--no-shared-coefficients`.

- A signature-basis element's coefficients are an `Arc<[F]>` (they were a `Vec<F>`). This is in
  both arms.
- On, a reducer row is `{ columns: Vec<u32>, coefficients: Arc<[F]> }`. The columns are the
  handles the symbolic step already produced, so the row is built without a copy. This is steps 1
  and 2 on the reducer block.
- In a batch that reduces in the lane, each lane row is built from a field row that is dropped
  before the next one is built. `src/linalg/lane.rs` is unchanged.
- Not built: step 3 (2-byte columns), and step 1 on the target rows, which are 3–9% of the
  batch's entries.
- The switch needs `id_terms`, and does nothing where a research census reads the block's field
  rows (`research-reuse`, the run test, the row sketch).
- The live-byte budget still charges a row at its field form, so `peak_live_bytes` and the
  budget's decisions are unchanged.

Tests, written first: batches, work counters and the basis equal with the switch on, at 2³¹ − 1,
2⁶⁴ − 59 and Goldilocks, on 1 and 4 workers, with the lane forced and off, the column scan off and
`id_terms` off; a shared pivot reduces as its field form does; the dispatcher passes the switch.

## 3. The pivot loop

The memory followed from the layout at once. The time did not: the first build with the switch
on was 1.33 times the call on Katsura-12 at `w59`, with the same instruction count and fewer
cache misses. What was found, in order:

1. **The index.** A loop over two arrays advances by an index, and the compiler used `inc`, which
   keeps the carry flag and so waits on the Montgomery product before it. Two entries to a step
   advances by `add`. `kernel_shapes.rs` in the evidence directory has the forms on their own:
   one entry to a step is 1.24 times the field row's loop, two to a step is 0.93 of it.
2. **Inlining.** Inside the reduction loop the two-entry form was still 1.19–1.24 times the call.
   Out of line (`subtract_shared`, `#[inline(never)]`) it is not. The field pivot's loop moved
   out of line with it (`subtract_field`), because with only the shared loop moved the field
   loop, whose source had not changed, compiled to the slow form: 3.05 s against 2.50 s on `main`
   on Katsura-12 at `w59`.
3. **Two streams.** A shared pivot starts two streams for the hardware prefetcher to find where
   a field pivot starts one. A prefetch of the two cache lines after each array's first took
   Mq-full 11 at `w59` from 1.038 to 1.020 (on ÷ off).
4. **`as_chunks`.** Clippy rejects `chunks_exact(2)` for `as_chunks::<2>()`. With that the
   shared loop is faster than the field loop at `w59`: on ÷ off went from 0.97–1.03 to 0.93–0.99.

So the off arm is not `main`'s code, and every read carries a third arm: a binary built at the
re-count commit, with neither flag.

## 4. The read

**Gate, written before the first read.** The default flips only if (1) the library's peak is down
at least 20% on two of the three memory rows, at `m31` and at `w59`, on one worker; (2) no row's
paired median of on ÷ off exceeds 1.02 at 1 or 16 workers; (3) one basis digest per row and the
forced engine's work counters equal between the arms. One corrective iteration at most.

**Three reads, and what changed between them.** Conditions 1 and 3 held in all three.

| Read | Commit | Change since the one before | Rows with on ÷ off over 1.02 | Largest on ÷ off |
|---|---|---|---|--:|
| first, one worker | `1617e425` (`measured/1415-read-first`) | | six, all at `w59` | 1.040 |
| second | `e56872f3` (`measured/1415-read-second`) | the prefetch (§3 item 3): the corrective iteration | four, all at `w59`, one worker | 1.031 |
| third | `39ccf106` | `as_chunks` (§3 item 4) and a `Send` bound, both for the lint | none | 0.991 |

The third read is past the gate's one corrective iteration. The change before it was not made
for the clock: the second read's code does not pass `clippy -D warnings`, so it could not ship,
and the code that can ship had not been read. The first two reads are in
`read-first-tables.md` and `read-second-tables.md`. The tables below are the third.

### 1 worker, 5 rounds

| Row | Route | Main (s) | Off (s) | On (s) | Off ÷ main | On ÷ off | (range) | On ÷ main | Peak main | Peak off | Peak on | Cut | 1.5 × grobx at return | Peak on ÷ grobx |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-12@m31` | Signature | 1.00 | 0.98 | 0.97 | 0.974 | 0.991 | 0.963–0.995 | 0.967 | 57 | 58 | 46 | 20.6% | |  |
| `eco-13@m31` | Signature | 6.30 | 6.18 | 6.07 | 0.982 | 0.980 | 0.973–0.986 | 0.960 | 214 | 213 | 156 | 26.8% | 90 | 2.60 |
| `katsura-12@m31` | Signature | 1.47 | 1.47 | 1.41 | 0.992 | 0.971 | 0.949–0.983 | 0.966 | 112 | 112 | 76 | 31.9% | 82 | 1.38 |
| `katsura-13@m31` | Signature | 12.15 | 12.15 | 11.56 | 1.000 | 0.950 | 0.947–0.960 | 0.949 | 431 | 430 | 270 | 37.3% | |  |
| `gen-chandrasekhar-h-12@m31` | Signature | 3.13 | 3.11 | 3.01 | 1.001 | 0.976 | 0.891–1.010 | 0.972 | 187 | 187 | 155 | 17.3% | 160 | 1.45 |
| `gen-chandrasekhar-h-13@m31` | Signature | 15.88 | 15.77 | 15.40 | 0.993 | 0.978 | 0.976–0.980 | 0.970 | 643 | 643 | 525 | 18.4% | 549 | 1.43 |
| `mq-full-11-s0@m31` | Signature | 0.91 | 0.90 | 0.85 | 0.987 | 0.945 | 0.929–0.971 | 0.943 | 65 | 65 | 48 | 26.0% | |  |
| `mq-full-12-s0@m31` | Signature | 6.27 | 6.14 | 5.92 | 0.983 | 0.965 | 0.959–0.971 | 0.946 | 217 | 217 | 144 | 33.4% | |  |
| `noon-9@m31` | Signature | 0.90 | 0.93 | 0.89 | 1.042 | 0.956 | 0.937–0.971 | 0.994 | 130 | 131 | 104 | 20.6% | |  |
| `noon-10@m31` | Signature | 7.22 | 6.88 | 6.65 | 0.962 | 0.966 | 0.955–0.979 | 0.921 | 710 | 710 | 552 | 22.2% | |  |
| `eco-12@w59` | Signature | 1.32 | 1.34 | 1.29 | 1.020 | 0.964 | 0.951–0.967 | 0.981 | 61 | 61 | 41 | 32.1% | |  |
| `eco-13@w59` | Signature | 9.11 | 9.13 | 8.53 | 1.001 | 0.931 | 0.928–0.941 | 0.936 | 228 | 228 | 125 | 45.0% | 120 | 1.57 |
| `katsura-12@w59` | Signature | 2.50 | 2.54 | 2.36 | 1.021 | 0.926 | 0.923–0.932 | 0.944 | 113 | 113 | 54 | 52.3% | 108 | 0.75 |
| `katsura-13@w59` | Signature | 19.21 | 19.48 | 18.38 | 1.014 | 0.944 | 0.939–0.945 | 0.958 | 433 | 433 | 184 | 57.4% | |  |
| `gen-chandrasekhar-h-12@w59` | Signature | 3.90 | 3.90 | 3.79 | 1.000 | 0.971 | 0.963–0.982 | 0.974 | 200 | 200 | 134 | 32.9% | 220 | 0.91 |
| `gen-chandrasekhar-h-13@w59` | Signature | 20.14 | 20.20 | 19.95 | 1.003 | 0.988 | 0.980–0.990 | 0.990 | 674 | 674 | 448 | 33.6% | 760 | 0.88 |
| `mq-full-11-s0@w59` | Signature | 2.98 | 2.89 | 2.73 | 0.966 | 0.947 | 0.945–1.040 | 0.921 | 71 | 70 | 46 | 35.1% | |  |
| `mq-full-12-s0@w59` | Signature | 19.36 | 19.68 | 18.72 | 1.017 | 0.950 | 0.949–0.952 | 0.967 | 222 | 222 | 143 | 35.6% | |  |
| `noon-9@w59` | Signature | 0.93 | 0.90 | 0.88 | 0.959 | 0.981 | 0.961–1.041 | 0.944 | 130 | 131 | 105 | 19.4% | |  |
| `noon-10@w59` | Signature | 7.31 | 6.96 | 6.73 | 0.954 | 0.966 | 0.937–0.969 | 0.920 | 710 | 711 | 553 | 22.3% | |  |

### 16 workers, 3 rounds

| Row | Route | Main (s) | Off (s) | On (s) | Off ÷ main | On ÷ off | (range) | On ÷ main | Peak main | Peak off | Peak on | Cut | 1.5 × grobx at return | Peak on ÷ grobx |
|---|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| `eco-13@m31` | Signature | 4.76 | 4.74 | 4.57 | 0.996 | 0.965 | 0.951–0.966 | 0.955 | 251 | 250 | 194 | 22.2% | |  |
| `katsura-12@m31` | Signature | 0.71 | 0.70 | 0.64 | 0.982 | 0.916 | 0.915–0.964 | 0.933 | 114 | 115 | 86 | 24.7% | |  |
| `mq-full-12-s0@m31` | Signature | 2.63 | 2.51 | 2.27 | 0.959 | 0.904 | 0.901–0.905 | 0.864 | 223 | 224 | 162 | 27.6% | |  |
| `noon-9@m31` | Signature | 0.99 | 1.01 | 0.96 | 1.018 | 0.946 | 0.942–0.959 | 0.976 | 145 | 144 | 117 | 19.1% | |  |
| `eco-13@w59` | Signature | 6.36 | 6.27 | 6.02 | 0.987 | 0.953 | 0.951–0.963 | 0.945 | 271 | 272 | 164 | 39.8% | |  |
| `katsura-12@w59` | Signature | 0.78 | 0.75 | 0.71 | 0.971 | 0.935 | 0.930–0.947 | 0.908 | 117 | 121 | 67 | 44.7% | |  |
| `mq-full-12-s0@w59` | Signature | 3.45 | 3.32 | 3.17 | 0.959 | 0.944 | 0.942–0.960 | 0.920 | 221 | 221 | 149 | 32.6% | |  |
| `noon-9@w59` | Signature | 1.01 | 0.99 | 0.94 | 0.971 | 0.950 | 0.931–0.959 | 0.923 | 145 | 146 | 117 | 19.4% | |  |

Work counters (forced signature engine, `--stages`): 20 rows, 20 counters each (batches, coefficient_products, lane_batches, max_matrix_columns, max_matrix_rows, pairs_created, pairs_singular, peak_live_bytes, products_on_zero_rows, reducer_rows, reductions_to_zero, rejected_duplicate, rejected_koszul, rejected_product, rejected_rewrite, rejected_zero_row, scan_batches, signature_basis_elements, targets, zero_rows). Rows where off and on differ: none.

### Gate

- Attempts: 372, all complete. One digest per row across both arms and worker counts: True.
- Route, batches, matrix extents and basis size equal across arms in every cell: True.
- Work counters unchanged: True.
- Pairs slower than 1.02 (paired median): `noon-9@m31` at 1 (off ÷ main) 1.042, `katsura-12@w59` at 1 (off ÷ main) 1.021.
- Memory rows at m31 with the library peak down at least 20%: 2 of 3 (eco-13 26.8%, gen-chandrasekhar-h-13 18.4%, katsura-12 31.9%).
- Memory rows at w59 with the library peak down at least 20%: 3 of 3 (eco-13 45.0%, gen-chandrasekhar-h-13 33.6%, katsura-12 52.3%).

## 5. Verdict

- **Condition 1, memory: met.** Eco-13 26.8% and Katsura-12 31.9% at `m31` (Chandrasekhar-H 13
  18.4%); 45.0%, 33.6% and 52.3% at `w59`. The cut is smaller at `m31` because a lane batch still
  holds its own rows, 8 bytes an entry, where a field batch's shared row is 4.
- **Condition 2, time: met.** On ÷ off is 0.926–0.991 on one worker and 0.904–0.965 on sixteen.
  No row is slower with the switch on.
- **Condition 3: met.** 372 attempts, one digest per row; 20 work counters equal between the
  arms on all 20 rows.

**The default is on**, at `SigF4Options::default()` and at every `F4Options` preset
(`F4Reduction::signature_shared_coefficients`; the field was on `F4Options` itself at the measured
commit, before #1304 grouped the options).
`m34_matrix --no-shared-coefficients` is the control.

**Against `main`.** On ÷ main is 0.920–0.994 on one worker and 0.864–0.976 on sixteen: every row
is faster than the code this replaces. Off ÷ main is 0.954–1.042, geometric mean 0.993: Noon-9
at `m31` is 1.042 and Katsura-12 at `w59` 1.021 with the switch off. That is the field loop moved
out of line (§3 item 2), and it is what `--no-shared-coefficients` now runs.

### Where the memory rows stand against 1.5 × grobx at return

Library peak in MiB, one worker, against [`m37-z0-scores.md`](m37-z0-scores.md) §4, column "grobx
at return". "Before" is the off arm, which is `main`'s peak to within 1 MiB.

| Row | grobx at return | 1.5 × grobx | Before | ÷ grobx | Now | ÷ grobx | Inside 1.5 × |
|---|--:|--:|--:|--:|--:|--:|---|
| `eco-13@m31` | 60 | 90 | 213 | 3.55 | 156 | 2.60 | no |
| `gen-chandrasekhar-h-12@m31` | 107 | 160 | 187 | 1.75 | 155 | 1.45 | yes |
| `gen-chandrasekhar-h-13@m31` | 366 | 549 | 643 | 1.76 | 525 | 1.43 | yes |
| `katsura-12@m31` | 55 | 82 | 112 | 2.03 | 76 | 1.38 | yes |
| `eco-13@w59` | 80 | 120 | 228 | 2.85 | 125 | 1.57 | no |
| `gen-chandrasekhar-h-12@w59` | 147 | 220 | 200 | 1.36 | 134 | 0.91 | yes |
| `gen-chandrasekhar-h-13@w59` | 507 | 760 | 674 | 1.33 | 448 | 0.88 | yes |
| `katsura-12@w59` | 72 | 108 | 113 | 1.58 | 54 | 0.75 | yes |

Six of the eight cells are now inside 1.5 × grobx, where two were. Eco-13 is the row left, at
both fields: 2.60 at `m31` and 1.57 at `w59`.

## 6. The pinned read

**The gate holds in publication mode on the PR head.** Job `2b232353b39d`, 2026-12-02, CPUs 8–23
under the bench reservation: 300 attempts, all completed, 12 excluded from timing for clock drift,
0.87 bench hours. Three arms, five rounds, 1 and 16 workers, every arm with `--column-basis`:
`off` and `on` are one binary of `66b4170f` (sha256 `b7ad8c3368f8bc39…`), `main` is the PR's base
`883d1a77` (`7cd574f714ac8804…`). Time ratios are of process wall, paired by round; peaks are the
medians of `call_peak_rss_bytes`.

| Condition | Result |
|---|---|
| Peak down ≥ 20% on two of three memory rows | Met at both fields and both worker counts (table) |
| No row slower than 1.02× | Met: on ÷ off 0.940–1.000 at 1 worker, 0.946–1.002 at 16 |
| Digests unchanged | Met: one digest per row across the three arms |

Against `main`, on is 0.937–0.995 at 1 worker and 0.908–0.982 at 16. With the switch off the new
code is 0.965–1.011 of `main` at 1 worker and 0.955–1.007 at 16.

Library peak (MiB) and the cut from off to on:

| Row | 1 worker: off | on | cut | 16 workers: off | on | cut |
|---|--:|--:|--:|--:|--:|--:|
| `eco-13@m31` | 214 | 159 | 25.8% | 250 | 195 | 22.0% |
| `gen-chandrasekhar-h-13@m31` | 630 | 513 | 18.6% | 800 | 566 | 29.3% |
| `katsura-12@m31` | 113 | 77 | 31.6% | 129 | 87 | 32.1% |
| `mq-full-12-s0@m31` | 218 | 145 | 33.4% | 225 | 160 | 28.8% |
| `noon-9@m31` | 131 | 108 | 17.9% | 143 | 118 | 17.8% |
| `eco-13@w59` | 229 | 126 | 44.8% | 267 | 165 | 38.3% |
| `gen-chandrasekhar-h-13@w59` | 675 | 449 | 33.5% | 799 | 565 | 29.3% |
| `katsura-12@w59` | 115 | 55 | 51.9% | 122 | 69 | 43.4% |
| `mq-full-12-s0@w59` | 224 | 144 | 35.5% | 222 | 150 | 32.3% |
| `noon-9@w59` | 132 | 105 | 20.8% | 144 | 116 | 19.4% |

The stray 141 MiB peak of §7 did not recur: the on arm's peaks span at most 9 MiB within a cell.

**The process peak does not follow the library's on every row.** The job's own RSS column
([`report.md`](../../research/1415-reducer-row-coefficients/pinned/report.md)) is unchanged on
Chandrasekhar-H 13 (735 MiB at `w59` in both arms, against a library peak of 449) and nearly so
on Katsura-12 and MQ-12: on those rows the process's peak falls outside the library call, in
`m34_matrix` itself. Where in the harness was not traced. It is not counted against the gate,
which is on the library's peak.

Records: [`research/1415-reducer-row-coefficients/pinned/`](../../research/1415-reducer-row-coefficients/pinned/)
(`manifest.py`, `manifest.json`, both reports, and `peaks.py` with its table).

The argv, per row and field, from one `--release` binary:

```
taskset -c CPU m34_matrix --catalog INPUTS/FIELD/ROW/record.json --id ROW@FIELD --wall-s 900 \
    --engine adaptive --workers 1 --column-basis --no-shared-coefficients
taskset -c CPU m34_matrix --catalog INPUTS/FIELD/ROW/record.json --id ROW@FIELD --wall-s 900 \
    --engine adaptive --workers 1 --column-basis --shared-coefficients
```

and the same with `--workers 16` under `taskset -c` of 16 CPUs. `read.py run` in the evidence
directory issues exactly these, interleaved, and `--control BIN` adds the `main` arm.

## 7. Uncertain

- **The loop's code depends on what surrounds it.** Four forms of one loop read from 1.33 to
  0.93 of the call at `w59`, and a loop whose source was untouched changed with them (§3). A
  later change to the reduction loop, or a compiler release, can move this again in either
  direction. The pinned read should be repeated when either happens, and `w59` on one worker is
  where to look.
- **The third read.** It is one read of the shipped code, in development mode, after two that
  failed on different code. Its margins are not small (the worst row is 0.991, and 16 of 20
  one-worker rows are under 0.98), and the pinned read of §6 confirms it on the PR head.
- **Why `as_chunks` is faster** was not established; the loop's assembly was read for the second
  read's build only.
- **Development mode.** Other agents were building beside the reads. Ratios are paired by round.
- **After #1304.** `main` regrouped `F4Options` (#1304) after the read, and this branch was rebased
  onto it. A three-round check of the rebased build (sha256 `21b0eab7466e58cd…`) on six rows gave
  on ÷ off 0.926–0.974, as the third read did; it is a check, not a read.
- **One stray peak.** In that check one attempt on Katsura-12 at `m31` with the switch on read
  141 MiB where every other reads 76. Eight repeats gave 76 each. It is unexplained.
- **Step 3 was not built.** The count gives it 7–9 points more.
- **Chandrasekhar-H 13 at `m31`** misses the 20% line (18.4%) because the basis and the pending
  queue are 263 MiB of its counted peak, and its peak batch reduces in the lane.

## Instrument retired

The research features this note names (`research-reuse`) left the tree in #1303. `6f22e1e7` is the
last commit that carried it; build from there to rerun a figure that needs one.
