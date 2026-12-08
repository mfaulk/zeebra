# Monomial-table lookups: probe study and a batched-probe prototype (#1410)

**Verdict:** superseded by [the M38 monomial-table probe study](monomial-table-probes-m38.md) for the current representation and rolling-prefetch gate.

**Status:** study and two prototypes, 2026-12-01. Nothing here changes the crate. Both prototypes
are retained patches, not branches to merge. **Decision on the laptop: no-go for (a).**

**Measured at:** `88551677` (`main`), `examples/m34_matrix.rs` built with `--release
--features research-sigf4` and `CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16`
(no `target-cpu` flag) by rustc 1.95.0. Prototype arms are that commit plus
[`batch.patch`](../../research/1410-monomial-table-probes/batch.patch) or
[`rolling.patch`](../../research/1410-monomial-table-probes/rolling.patch), built from a working
tree. The study build is `rolling.patch` with `--features research-sigf4-probes`. **Development
mode:** Apple M4 Pro (10 performance and 4 efficiency cores, 128 KiB L1d, 16 MiB L2 per
performance cluster), macOS, unpinned (no `taskset` on macOS), no reservation, load average 3.4 to
19 at attempt start, recorded per solve. Read the paired ratios; the absolute walls are indicative.
Records, scripts and tables are in
[`research/1410-monomial-table-probes/`](../../research/1410-monomial-table-probes/README.md).

## 1. Summary

1. **A lookup is almost always a re-find of a monomial the batch has already seen.** On all three
   rows 99.95% or more of lookups hit, and 99.7 to 99.9% of them hit an entry already stamped in
   the current batch. A lookup reads 1.07 to 1.17 slots and compares 1.0 entries; no tag match was
   ever a false one.
2. **The table is small.** 12,319 to 22,788 entries at a load factor of 0.35 to 0.39: 1.0 to
   1.9 MiB with the slots. It fits the M4's 16 MiB L2 and the bench host's 32 MiB L3 whole. The
   "two dependent misses" are L1 misses: in a table-only cache model a 512 KiB cache misses at most
   7% of home slots and 11% of entry compares.
3. **Prototype (a) does not pay on the M4.** Buffering a row's products in batches of 16 and
   prefetching their slots and entries made whole solves 1.04 to 1.17x slower. A rolling
   prefetch with no buffer, 8 or 16 terms ahead, measured 1.00 to 1.04x: inside the 1.00 to 1.03x
   that an unchanged loop in the same binary measured. No arm on any row was faster than the
   baseline by more than its noise.
4. **(b), a 32-byte entry, is feasible and models well, but it is #268's question.** The largest
   exponent interned was 12 to 14, so `u8` exponents fit these rows. In the model, a 32-byte
   entry cuts table misses per lookup in a 128 KiB cache by 23 to 41%, and in a 512 KiB cache from
   0.16 to 0.003 on MQ-12 and from 0.17 to 0.07 on Chandrasekhar-12.
5. **`find_or_insert` is 4.4 to 6.1% of single-worker samples on the M4**, against 7.4 to 9.9%
   whole-process on the Threadripper (`cpu-performance-review.md` §4.1). Hiding its L1 misses
   completely could not reach the issue's bar on this machine at one worker.

The 16-worker acceptance read (at least 3% on two of the three rows) belongs to the bench host;
§6 says what is left there.

## 2. Rows and method

The three rows are the panel's `katsura-12@m31`, `mq-full-12-s0@m31` and
`gen-chandrasekhar-h-12@m31`, from the catalog `research/1333-m36-panel/catalog.py build` writes.
MQ-12 here is `mq-full-12-s0`, the dense wide-corpus family (MQ11's family), not the sparse MQ10
ladder. Every solve is `m34_matrix --engine adaptive`, which routes all three to the signature
engine. Each solve is one fresh process; basis digests agreed across every arm of every row.

The study instrument (`research-sigf4-probes`, in both patches) counts in `find_or_insert` and
`local`, and replays the table's own line touches through four LRU set-associative caches (128 KiB
8-way, 512 KiB 8-way, 16 MiB 16-way, 32 MiB 16-way). The caches see nothing but the table, so their
miss rates are a lower bound and a locality proxy, not a counter reading: this machine has no Linux
`perf`, and nothing here read a hardware counter. `ZB_1410_ENTRY=32` replays the same run with the
entry size the caches see set to 32 bytes, which is how (b) is modelled. The study runs at one
worker; the symbolic side is serial, so its lookups do not depend on the worker count.

## 3. Probe study

| Row | Lookups | Hit | Slots per lookup | 1 / 2 / 3 / 4+ slots | Max | Compares per lookup | False compares | Already in batch | Entries | Slots | Table KiB | Max exponent |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 25.4 M | 0.9995 | 1.085 | 0.931 / 0.057 / 0.009 / 0.003 | 19 | 0.9995 | 0 | 0.9978 | 12,319 | 32,768 | 1,026 | 12 |
| MQ-12 | 69.1 M | 0.9998 | 1.169 | 0.871 / 0.100 / 0.023 / 0.007 | 13 | 0.9998 | 0 | 0.9991 | 12,845 | 32,768 | 1,059 | 13 |
| Chandrasekhar-12 | 44.1 M | 0.9995 | 1.067 | 0.945 / 0.045 / 0.008 / 0.002 | 13 | 0.9995 | 0 | 0.9973 | 22,788 | 65,536 | 1,936 | 14 |

"Already in batch" is the share of `intern` calls whose entry already carried the batch's stamp.
The load factor at the end of the run is 0.38, 0.39 and 0.35; the table grows at 0.5, so it stays
between 0.25 and 0.5. The 32-bit tag over the hash's low half filters every non-match: compares
per lookup equal hits per lookup to four places.

Table-only cache model, per lookup:

| Row | Entry | Cache | Home-slot miss | Entry-compare miss | Hits with both missing | Table misses per lookup |
|---|---:|---|---:|---:|---:|---:|
| Katsura-12 | 64 B | 128 KiB | 0.562 | 0.693 | 0.498 | 1.259 |
| Katsura-12 | 64 B | 512 KiB | 0.003 | 0.006 | 0.001 | 0.009 |
| Katsura-12 | 32 B | 128 KiB | 0.415 | 0.322 | 0.193 | 0.741 |
| Katsura-12 | 32 B | 512 KiB | 0.000 | 0.000 | 0.000 | 0.001 |
| MQ-12 | 64 B | 128 KiB | 0.772 | 0.957 | 0.765 | 1.747 |
| MQ-12 | 64 B | 512 KiB | 0.044 | 0.113 | 0.008 | 0.158 |
| MQ-12 | 32 B | 128 KiB | 0.679 | 0.479 | 0.343 | 1.174 |
| MQ-12 | 32 B | 512 KiB | 0.001 | 0.002 | 0.000 | 0.003 |
| Chandrasekhar-12 | 64 B | 128 KiB | 0.650 | 0.711 | 0.606 | 1.367 |
| Chandrasekhar-12 | 64 B | 512 KiB | 0.067 | 0.104 | 0.033 | 0.172 |
| Chandrasekhar-12 | 32 B | 128 KiB | 0.587 | 0.457 | 0.374 | 1.049 |
| Chandrasekhar-12 | 32 B | 512 KiB | 0.032 | 0.035 | 0.009 | 0.068 |

At 16 and 32 MiB every row misses only on inserts (cold lines), under 0.001 per lookup. The
`local` stamp read never missed: it follows the compare to the same line.

So the issue's "two dependent misses" are real at L1: on MQ-12 three lookups in four miss both the
home slot and the entry in a 128 KiB cache. But both lines come from L2 on the M4, and on the
bench host's 512 KiB L2 the model misses at most 7% of home slots and 11% of entry compares. The rest of the batch's work (the reducer,
the pair and syzygy bookkeeping) shares those caches, so a real core misses more than the model;
how much more is a counter question for the bench host.

**Time share.** macOS `sample` (1 ms, whole process, one worker, baseline binary) puts
`find_or_insert` at 4.7% of Katsura-12's samples, 3.7% of MQ-12's and 4.5% of Chandrasekhar-12's;
4.4 to 6.1% with the harness's digest and formatting symbols left out.

## 4. Prototype (a)

**Batched (`batch.patch`).** `View::intern_times` multiplies 16 products at a time into a stack
buffer, prefetches each one's home slot, then reads each home slot and prefetches the entry it names
on a tag match, then interns the 16 in order through the unchanged `intern`. The prefetches are
hints (`prfm pldl1keep` on aarch64, `_mm_prefetch` on x86-64), so ids, first-occurrence order and
the basis are unchanged; the digests agreed. Arms select by `ZB_1410` in one binary: `buf`
(buffer, no prefetch), `slot` (home slots), `both` (slots then entries).

| Row | Workers | Base s | `buf` | `slot` | `both` |
|---|---:|---:|---:|---:|---:|
| Katsura-12 | 1 | 1.018 | 1.063 | 1.058 | 1.075 |
| Katsura-12 | 14 | 0.435 | 1.147 | 1.143 | 1.171 |
| MQ-12 | 1 | 4.564 | 1.045 | 1.035 | 1.064 |
| MQ-12 | 14 | 2.117 | 1.094 | 1.088 | 1.129 |
| Chandrasekhar-12 | 1 | 2.221 | 1.051 | 1.047 | 1.058 |
| Chandrasekhar-12 | 14 | 1.746 | 1.054 | 1.051 | 1.062 |

Medians of 5, ratio to the baseline binary. The cost is in the buffer, not the prefetch: `buf`
alone loses 4 to 15%, and on Katsura-12 it adds the same 64 ms at 1 and at 14 workers, which is
the serial symbolic side growing by about 2.5 ns per lookup. Slot prefetch recovers 0.3 to 1% of
it; entry prefetch on top costs 1 to 3%, the price of reading every home slot twice. Why the buffer
costs so much was not disassembled; the likely cause is that it splits a fused
multiply-hash-probe loop into a store of 16 56-byte products and a reload.

**Rolling (`rolling.patch`).** No buffer: the loop interns term `k` as before and, from the term
hashes the row already holds, prefetches the home slot of term `k + d` (`slot8`, `slot16`) and
also reads term `k + d/2`'s home slot and prefetches its entry (`both8`). `off` is the unchanged
loop in the same binary, the floor for code-layout noise.

| Row | Workers | Base s | `off` | `slot8` | `slot16` | `both8` |
|---|---:|---:|---:|---:|---:|---:|
| Katsura-12 | 1 | 1.025 | 1.024 | 1.037 | 1.008 | 1.024 |
| Katsura-12 | 14 | 0.445 | 0.998 | 1.014 | 1.011 | 1.039 |
| MQ-12 | 1 | 4.648 | 1.004 | 1.016 | 1.001 | 1.007 |
| MQ-12 | 14 | 2.145 | 1.011 | 1.012 | 1.007 | 1.025 |
| Chandrasekhar-12 | 1 | 2.254 | 1.025 | 1.005 | 1.004 | 1.014 |
| Chandrasekhar-12 | 14 | 1.745 | 1.001 | 1.004 | 1.004 | 1.022 |

Nothing is faster than the baseline. `slot16` is the best arm at 1.001 to 1.011x, which is inside
`off`'s 0.998 to 1.025x. Entry prefetch costs again. Spreads within an arm were 1 to 2%.

**Reading.** The M4's out-of-order window already overlaps consecutive lookups: the next term's
product and hash do not depend on the current lookup, so its loads issue under the current one's
L2 latency. Software prefetch adds instructions and finds the lines in flight or in L2 already.
Fourteen workers is not sixteen, and the M4 is not the Threadripper, so this is not the issue's
accept read, but it is no evidence for one either: the issue's bar is a 3% whole-solve gain, and
the table's whole share here is 4 to 6%.

## 5. (b), a 32-byte entry

Scope only. `Entry<12>` is a 48-byte `[u32; 12]`, an 8-byte hash and two `u32`s: 64 bytes. With
`u8` exponents it is 12 + 8 + 4 + 4 = 28, padded to 32, two entries per line. What it needs:

- an exponent bound and a fallback. These rows peak at 12 to 14, but the crate's `Monomial` is
  `u32`, and a run that exceeds 255 must either refuse narrow entries from the start (a degree bound
  known up front) or rebuild the table wide. That is #268's representation question.
- the stamp and local id could move to a parallel array instead, which gets the entry to 56 bytes
  only, not 32; not worth it alone.
- the compare becomes one 16-byte vector compare instead of three.

Estimated effect from §3: at the bench host's 512 KiB L2, table misses per lookup fall from 0.16 to
0.003 on MQ-12 and from 0.17 to 0.07 on Chandrasekhar-12; at a 128 KiB L1 by 23 to 41%. Since (a)
shows the L1 misses are already overlapped on the M4, a 32-byte entry's gain there is likely small
as well; where it could matter is a host whose L2 is smaller than the table, which the
Threadripper's is.

## 6. What is left for the bench host

1. **The 16-worker accept read.** `rolling.patch`'s `slot16` arm (`ZB_1410=1 ZB_1410_D=16`)
   against `off`, on the three rows at 1 and 16 workers, under a reservation. The prior from this
   note is that it does not reach 3%.
2. **Counters.** L1 and L2 data-cache misses from `perf record` attributed to
   `find_or_insert`, to replace the model's lower bound with real miss rates. If the table's L2
   misses on Zen 3 are far above the model's 4 to 7%, (b) is the lever, not (a).
3. **(b)** belongs with #268 and #1240 (which changes what an entry holds), not here.

## 7. Reproduce

See [`research/1410-monomial-table-probes/README.md`](../../research/1410-monomial-table-probes/README.md).
