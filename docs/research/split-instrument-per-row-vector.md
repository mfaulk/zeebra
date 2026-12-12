# The symbolic-split instrument's own overhead, and which notes it touched (#1576)

**Verdict:** adopted — remove temporary row construction from the profiling instrument

**Measured at:** before, `9ec3a06b` (`origin/main`); after, `8ac3dc79` (tag
`measured/1576-split-instrument`). `sig_f4_study` built with `--release --features
research-sigf4-split,research-sigf4-usage` (thin LTO, 16 codegen units), rustc 1.95.0.
**Host:** an Apple M4 Pro laptop, macOS 15.7, 2026-12-04. Unpinned, no reservation, one worker,
the two builds alternating, medians of 5 (3 on Noon-10). **Read the shares and the direction, not
the seconds.** An x86 read was not taken.
**Issue:** #1576. **Script:** [`research/1576-split-instrument/`](../../research/1576-split-instrument/README.md).

## 1. Result

1. **The instrument had two costs of its own in the row build, and both are gone.** Its rows now go
   through `View::intern_times_split`, which reads each term's product inside the products clock
   and interns it inside the interning clock, with nothing built first.
2. **With id-backed terms** it collected a `(monomial, hash)` vector per row before its clocks
   started, as #1576 says. That time was in the total and in no part: 14% to 17% of the stage
   before, 3% to 10% after.
3. **With full terms** it fed its scratch buffer through an enum iterator, one match and one
   capacity check a term. #1576 did not name this one. That time was in the products part:
   products fall from 51% to 32% of the stage on Katsura-12 and from 49% to 33% on Eco-13.
4. **The instrument's own symbolic total falls by 6% to 29%.** Counts and bases are identical
   before and after on every row.
5. **One note read a timing share through the old instrument, and its conclusion stands** (§3).
   Every other note that names the feature uses its counts, which did not move.

## 2. Before and after

`read.py`, 2⁶⁴ − 353, the signature engine at one worker. "Full" is the harness's default;
"ids" is `--id-terms`, the engine's default since #1494.

| Row | Terms held | Build | Symbolic total (s) | Reducer search | Products | Interning | Column sort | In no part |
|---|---|---|--:|--:|--:|--:|--:|--:|
| Noon-9 | full | before | 0.294 | 26.5% | 8.6% | 29.3% | 25.4% | 10.1% |
| Noon-9 | full | after | 0.276 | 27.4% | 7.3% | 27.8% | 26.9% | 10.5% |
| Noon-10 | full | before | 1.913 | 30.3% | 9.5% | 33.0% | 19.7% | 7.5% |
| Noon-10 | full | after | 1.782 | 32.4% | 6.4% | 32.1% | 21.3% | 7.9% |
| Katsura-12 | full | before | 0.279 | 2.3% | 50.8% | 39.4% | 4.6% | 2.7% |
| Katsura-12 | full | after | 0.198 | 3.2% | 32.4% | 54.3% | 6.3% | 3.8% |
| Eco-13 | full | before | 0.883 | 3.4% | 48.8% | 39.7% | 4.9% | 3.2% |
| Eco-13 | full | after | 0.628 | 4.7% | 33.4% | 50.4% | 6.8% | 4.6% |
| `mq-random-11-s0` | full | before | 4.219 | 8.9% | 16.5% | 55.0% | 13.7% | 5.9% |
| `mq-random-11-s0` | full | after | 3.928 | 9.1% | 12.4% | 57.6% | 14.7% | 6.2% |
| Noon-9 | ids | before | 0.312 | 25.4% | 8.0% | 26.9% | 24.1% | 15.5% |
| Noon-9 | ids | after | 0.276 | 27.6% | 8.1% | 26.8% | 27.2% | 10.4% |
| Katsura-12 | ids | before | 0.298 | 2.1% | 42.7% | 37.1% | 4.3% | 13.8% |
| Katsura-12 | ids | after | 0.228 | 2.7% | 41.9% | 46.7% | 5.5% | 3.1% |
| Eco-13 | ids | before | 0.978 | 3.1% | 42.9% | 35.5% | 4.5% | 13.9% |
| Eco-13 | ids | after | 0.717 | 3.9% | 42.9% | 43.4% | 6.0% | 3.7% |
| `mq-random-11-s0` | ids | before | 4.839 | 8.0% | 14.4% | 48.3% | 12.3% | 17.1% |
| `mq-random-11-s0` | ids | after | 3.989 | 9.0% | 14.8% | 55.7% | 14.6% | 5.9% |

Terms multiplied and reducer lookups, the same in every run of both builds and both term
representations: Noon-9 11,921,953 and 514,238; Noon-10 76,987,541 and 2,180,553; Katsura-12
23,899,905 and 51,968; Eco-13 60,655,021 and 209,669; `mq-random-11-s0` 352,649,461 and
2,632,266.

**What the parts mean now.** Under id-backed terms the products clock holds the table reads of
each term's monomial and hash, which the shipping path does inside its interning call. The
instrument still takes no packed key and issues no prefetch hint, and its scratch buffer is one
allocation a batch.

## 3. The notes

The iterator arrived with the id-backed terms themselves (`eec64f79`, #1246), so a read before
that commit is untouched by either cost.

| Note | Read at | What it takes from the instrument | Standing |
|---|---|---|---|
| [`m37-noon-9-attribution.md`](m37-noon-9-attribution.md) §4 | `41a6f456`, full terms | shares of the symbolic stage | corrected there; conclusion unchanged |
| [`m33-grobx-attribution.md`](m33-grobx-attribution.md) | `a13983d6`, before `eec64f79` | per-part times | untouched |
| [`sigf4-early-stop-census.md`](sigf4-early-stop-census.md), [`blocked-lead-census.md`](blocked-lead-census.md), [`dropped-element-census.md`](dropped-element-census.md), [`m38-31bit-counts.md`](m38-31bit-counts.md), [`m39-band-census.md`](m39-band-census.md) | after `eec64f79` | counts only | untouched |

No committed script other than `research/1416-noon-9/summarize.py` and
`research/m33-grobx-attribution/summarize.py` reads the instrument's timing parts.

**Noon-9 and Noon-10.** That note read full terms, so its shares carried the iterator and not the
vector. On the laptop the fix moves products down by 1.3 and 3.1 points and every other part by at
most 2.1. The reducer search, the part the note calls removable and bounds from above, moves up by
0.9 and 2.1 points. Its reading stands: the search is the largest removable part, and products and
interning together are the rest. Its own percentages are an x86 read and were not re-taken.

## 4. Limits

- One laptop, unpinned. The bench host's shares differ: the Noon-9 note reads products at 21.9%
  where the laptop reads 8.6% on the same instrument.
- **The instrument issues no prefetch hint.** `test_table_prefetch_keeps_the_batches_counters_and_basis`
  asserted that a prefetch mode issues hints, and so failed under this feature at `9ec3a06b`. That
  one assertion is now skipped under the feature; the test's equalities still run.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
