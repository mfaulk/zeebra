# M37 B1, step 1: what the 31-bit lane converts and what stays off it (#1414)

**Verdict:** rejected. The conversion and off-lane shares miss the threshold for per-call coefficient work.

**Status:** count done, 2026-12-01. **The go rule is not met: no-go for per-call coefficient
storage as specified.** The counted ceiling is 3.6–7.7% of the call on the five rows, against 15%
on two families. The lane's sparse arm is where the 31-bit rows spend their time.

**Measured at:** `942bd421` (tag `measured/1414-lane-census`): `main` at `41a6f456` plus the
`research-lane-census` instrument this note adds. `examples/m34_matrix.rs` built with
`--release --features research-lane-census` (Thin LTO, 16 codegen units,
`-C target-cpu=x86-64-v3`), rustc 1.99.1.

**Mode:** development reads. Threadripper PRO 5995WX, one pinned CPU, no CCD reservation, no
`tools/bench-job`, load average 6.0 falling to 3.7. Counts are deterministic and identical across
every attempt. Every time figure is a **share inside one attempt** on the TSC; none is a duration
and none is a publication figure.

The figures predate the column scan (#1407, `58b045ae`), which changes the field-row kernel but
not the conversion or off-lane counts. The census counts a scanning batch as a batch on field rows.

**Data:** [`research/1414-lane-conversion-count/`](../../research/1414-lane-conversion-count/README.md).
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §3 B1 and
the go rule in §6.

## 1. Result

Rows: the M36 panel's development rows at 2³¹ − 1 (`Zp2147483647`), signature engine, one worker,
serial cascade, shipping options (`m34_matrix --engine sig`). The dispatcher's `adaptive` arm takes
the signature route on all five with the same counts. Median of 3 attempts, range in brackets.

| Row | Batches off the lane | Products on field rows | Conversion, of the call | Off-lane kernel, of the call | Ceiling | Rule (≥ 15%) |
|---|---:|---:|---:|---:|---:|---|
| eco-12 | 12 of 25 | 1.622% | 4.7% (4.4–5.1) | 1.6% (1.6–1.8) | **6.3% (6.0–6.9)** | no |
| eco-13 | 10 of 27 | 0.552% | 3.0% (2.7–3.2) | 0.6% (0.6–0.6) | **3.6% (3.3–3.8)** | no |
| katsura-12 | 3 of 12 | 0.504% | 4.2% (4.1–4.4) | 0.8% (0.7–0.9) | **4.9% (4.9–5.2)** | no |
| gen-chandrasekhar-h-12 | 2 of 13 | 0.301% | 3.7% (3.6–3.8) | 0.2% (0.2–0.2) | **3.9% (3.8–4.0)** | no |
| mq-full-11-s0 | 1 of 11 | 0.0002% | 7.7% (6.8–7.8) | 0.0% | **7.7% (6.8–7.8)** | no |

Three readings:

1. **The reuse rule (#1273) costs almost nothing.** It keeps 9–48% of batches on field rows, but
   those batches hold 0.0002–1.6% of the products and 0.0–1.6% of the call.
2. **Conversion is small.** Each entry converted is repaid by 32–88 lane products. About half of
   the conversion share is the one pass that puts the reducer block in lane form (1.6–2.6%).
3. **The lane kernel is 39–62% of the call, and off dense MQ it is the sparse arm** (§4): 34–58% of
   the call on Eco, Katsura and Chandrasekhar-H is the scalar sparse arm alone.

The ceiling is generous: it counts all conversion time and the whole field-row kernel time of the
off-lane batches as removable. Per-call storage would still build each pivot row and load each
target row, and the off-lane batches would still cost their lane time.

## 2. What was counted

The instrument is `sigf4::lane_census` behind the feature `research-lane-census`, read by
`m34_matrix --lane-census batches|arms`. It is off unless started on the calling thread and counts
the one-worker serial cascade only. Its hooks are `cfg`-gated lines in
`src/grobner/sigf4/engine.rs` and one accessor in `src/linalg/lane.rs`; a default build compiles
none of it.

A batch is **on the lane** when `ReducerBlock::lane` is set, else **on field rows**. On a lane
batch the engine converts in five places:

| Conversion | Where | Clocked |
|---|---|---|
| Reducer block, field rows to `LaneRow`s | `LaneRow::from_monic`, once per batch | yes |
| Target row into the working cells | `lane::reduce_in`, entry to first pivot consultation | yes |
| New element's normalized field row to a `LaneRow` | `ReducerBlock::lane_row` | yes |
| `LaneRow` back to a field row, at settlement and for promoted reducers | `LaneRow::to_field` | yes |
| Output entries and one multiplier per application, word to field | inside `lane::reduce_in` | estimated |

The last line is not clocked, to keep clocks out of the kernel's loop. It is priced at the rate
the same attempt paid per entry converted back, which allocates and walks a boxed iterator, so it
is likely over-priced.

**Ceiling** = the five conversions + the kernel time of the batches on field rows, over the
call. The call is the engine call `m34_matrix` times as `call_ns`, on the same clock.

## 3. Counts

Deterministic: identical on all seven attempts of a row, and the census's batches and products sum
to `SigF4Statistics::batches`, `lane_batches` and `coefficient_products`.

| Row | Batches | Off the lane | Products | On field rows | Entries in the lane's batches | Converted in | Converted back | Conversions ÷ lane products |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 25 | 12 (48.0%) | 585,565,039 | 9,500,593 (1.622%) | 10,741,460 | 11,787,611 | 2,114,014 | 0.0241 |
| eco-13 | 27 | 10 (37.0%) | 4,320,103,539 | 23,833,186 (0.552%) | 50,673,378 | 54,654,103 | 8,045,292 | 0.0146 |
| katsura-12 | 12 | 3 (25.0%) | 1,460,142,845 | 7,363,129 (0.504%) | 21,424,188 | 22,930,374 | 3,016,104 | 0.0179 |
| gen-chandrasekhar-h-12 | 13 | 2 (15.4%) | 1,489,616,166 | 4,483,979 (0.301%) | 36,336,119 | 39,654,738 | 6,637,238 | 0.0312 |
| mq-full-11-s0 | 11 | 1 (9.1%) | 1,744,866,936 | 4,070 (0.0002%) | 16,088,301 | 17,355,259 | 2,533,916 | 0.0114 |

"Converted in" is the reducer and target entries of the lane's batches plus the new elements'
rows. "Converted back" is the rows returned to field form plus the kernel's output entries.

### Shares of the call

| Row | Reducer block in | Target load | Elements in | Rows back | In-kernel (est.) | Conversion | Field-row kernel, off-lane batches | Ceiling |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 2.2% (2.1–2.4) | 0.1% | 0.2% | 0.4% (0.4–0.5) | 1.5% (1.5–2.1) | 4.7% (4.4–5.1) | 1.6% (1.6–1.8) | 6.3% (6.0–6.9) |
| eco-13 | 1.6% (1.5–1.7) | 0.1% | 0.1% | 0.2% | 1.0% (0.9–1.1) | 3.0% (2.7–3.2) | 0.6% | 3.6% (3.3–3.8) |
| katsura-12 | 2.6% (2.6–2.7) | 0.1% | 0.2% | 0.4% | 0.8% (0.8–0.9) | 4.2% (4.1–4.4) | 0.8% (0.7–0.9) | 4.9% (4.9–5.2) |
| gen-chandrasekhar-h-12 | 1.9% (1.8–2.0) | 0.3% (0.2–0.3) | 0.2% | 0.4% | 0.9% (0.8–1.0) | 3.7% (3.6–3.8) | 0.2% | 3.9% (3.8–4.0) |
| mq-full-11-s0 | 2.5% (2.5–2.9) | 0.3% | 0.3% (0.2–0.3) | 1.5% (1.1–1.6) | 3.1% (2.3–3.2) | 7.7% (6.8–7.8) | 0.0% | 7.7% (6.8–7.8) |

### The rest of the call

The engine's own stage clocks, as shares of its total, with the lane kernel's share of the call.

| Row | Bookkeeping | Symbolic | Elimination | Interreduction | Lane kernel | Elimination outside kernels and conversions | Ceiling + interreduction |
|---|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 15.0% | 19.3% | 59.0% | 5.5% | 48.7% | 5.6% | 11.6% |
| eco-13 | 11.0% | 15.0% | 69.2% | 3.8% | 61.9% | 4.9% | 7.4% |
| katsura-12 | 2.6% | 19.8% | 71.8% | 4.8% | 61.1% | 6.6% | 9.9% |
| gen-chandrasekhar-h-12 | 25.5% | 20.0% | 48.4% | 5.0% | 38.7% | 6.8% | 9.0% |
| mq-full-11-s0 | 2.0% | 18.1% | 60.6% | 17.7% | 47.5% | 8.8% | 25.0% |

Final interreduction runs on field rows, and per-call storage would let it run on words. That is
a kernel change, not a conversion saved, so the rule does not count it. Counting all of it anyway
reaches 15% on one family only (dense MQ, where interreduction is 17.7%).

## 4. The lane kernel by arm

From the `arms` attempts, which stamp every pivot consultation. An arm's time is the application
plus the scan to the next nonzero column. "Unpivoted scan" is the same interval after a column
with no pivot.

| Row | Dense applications | Sparse applications | Products in the dense arm | Dense cells ÷ product | Dense arm, of the kernel | Sparse arm, of the kernel | Unpivoted scan | Sparse ÷ (dense + sparse) | Dense arm, of the call | Sparse arm, of the call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| eco-12 | 184,186 | 3,153,033 | 10.0% | 3.24 | 6.5% | 89.3% | 3.9% | **93.2%** | 3.2% | 44.0% |
| eco-13 | 484,233 | 13,845,001 | 5.9% | 3.24 | 4.1% | 94.0% | 1.8% | **95.9%** | 2.5% | 58.0% |
| katsura-12 | 537,637 | 1,061,907 | 39.0% | 3.10 | 31.2% | 66.2% | 2.3% | **68.0%** | 19.1% | 41.1% |
| gen-chandrasekhar-h-12 | 77,964 | 4,201,218 | 10.3% | 3.51 | 7.7% | 86.5% | 5.2% | **91.8%** | 3.0% | 33.9% |
| mq-full-11-s0 | 1,184,962 | 114,975 | 97.3% | 1.68 | 89.7% | 6.7% | 3.1% | **6.9%** | 43.6% | 3.2% |

Ranges are within about one point on every cell (`tables.md`). The split agrees with the CPU review's
sample attribution, taken by a different method
([`cpu-performance-review.md`](cpu-performance-review.md) §4.1: 94.9% scalar on Eco-12, 71.5% on
Katsura-12, 10.2% on MQ-12).

Two things the counts add:

- A dense pivot visits 3.1–3.5 cells per product off MQ, close to the 4 its 25% fill threshold
  allows, and 1.7 on MQ.
- Off MQ the dense arm does its products in 0.65–0.80 of the sparse arm's time per product
  (Katsura: 39.0% of the products in 31.2% of the kernel). Since it visits 3.1–3.5 cells for each,
  a dense cell costs 0.20–0.24 of a sparse product. That puts break-even near the 25% fill the
  threshold already uses, so a lower threshold buys nothing; a segmented pivot would gain only
  where a sparse row has locally dense runs. That fill profile is O7's census and is not counted
  here.

## 5. What follows

- **#1414 stops at step 2.** Step 3's prototype is not built. The issue's accept clause allows
  this: "a note recording why the ceiling in step 1 is too small".
- **The next candidate is the sparse arm**, as the plan's B1 anticipates: segmented pivots (CPU
  review O7, a hypothesis). It is 34–58% of the call on three of the four families.
- **#1308** (a lane rule for conventional F4) was conditional on conversion remaining. This count
  is of the signature engine and does not decide it.
- The off-lane batches are not worth a better rule: 1.6% of the call at most.

## 6. Limits

- Development reads: one CPU, three attempts, no reservation. The counts decide the verdict;
  the nearest row is a factor of two under the rule.
- `Zp2147483647` only, the panel's `u64`-backed type. BabyBear and KoalaBear (`u32`-backed) were
  not counted; their conversions do no more work per entry.
- One worker's serial cascade. The parallel cascade's conversions are not hooked.
- An arm's interval includes the scan to the next nonzero column, so the arm figures are not pure
  application time. The scans after unpivoted columns are 1.8–5.2% of the kernel.
- The census moved the call by −1% to +4% (`batches`) and +1% to +5% (`arms`) against the same
  repetition's uncounted attempt, which is inside this host's noise.
- Not measured: any effect of 16-byte field entries on cache traffic outside the clocked
  conversions. "Elimination outside kernels and conversions" (4.9–8.8%) bounds it within
  elimination.

## 7. Reproduce

See [`research/1414-lane-conversion-count/README.md`](../../research/1414-lane-conversion-count/README.md).

## Instrument retired

The research features this note names (`research-lane-census`) left the tree in #1303. `6f22e1e7` is
the last commit that carried it; build from there to rerun a figure that needs one.
