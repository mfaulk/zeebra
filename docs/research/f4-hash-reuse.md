# How often does conventional F4 hash a monomial from an earlier batch? (#1942)

**Verdict:** rejected at the count stage. Both AIR chains fall short of
the required majority of hash calls. The control clears it easily.
The [decision rule](../../research/1942-reuse/README.md) was committed
before collection. No table prototype, guard timings or RSS comparisons
were run.

**Measured at:** `fa68499c86d7625700ae56a9019bbacb3ee57b6e`, probe
`cde3596d`, 2026-12-14 UTC. Apple M4 Pro, macOS 15.7.3 arm64, rustc
1.95.0, release without LTO, one worker. Two runs gave byte-identical
[records](../../research/1942-reuse/runs.jsonl.gz) after decompression.
All input and basis digests match [#1939](../../research/1939-width/README.md).

## Why count

After the [pair update](1936-pair-update-lcms.md) and
[reducer search](1937-reducer-support-mask.md) work, the
[eight-worker screen](../../research/1955-frozen/tables.md) still took
1.3780 and 6.5949 seconds on the two chains. The earlier
[grobx measurements](1909-air-chain-attribution.md) were 0.0250 and
0.0851 seconds. The gap warrants investigating the 2× threshold even
though these separate runs cannot establish a matched speed ratio.

## Calls inside nonempty batches

| Input | Batches | Calls | Exponent bytes | Hits | Hit share |
|---|---:|---:|---:|---:|---:|
| AIR 1, BabyBear | 49 | 1,340,172 | 1,683,256,032 | 582,509 | 43.47% |
| AIR 2, BabyBear | 97 | 2,733,928 | 6,692,655,744 | 1,190,364 | 43.54% |
| Katsura-11, M31 | 11 | 14,509,061 | 638,398,684 | 13,236,481 | 91.23% |

The private build observes each `Monomial::hash` call after batch selection
through the end of that iteration. It excludes setup and final interreduction.
A hit requires an equal full exponent vector in a strictly earlier batch.
Ten calls in the first batch containing a key therefore score zero hits,
and ten calls in a later batch score ten. Bytes count the 4N exponent
payload per call, excluding length tags, table probes and copies of cached
hashes. They do not measure physical memory traffic.

## Why the denominator matters

| Input | Distinct | Old | Old share | Retained | Symbolic hits / calls | Symbolic share |
|---|---:|---:|---:|---:|---:|---:|
| AIR 1 | 24,630 | 14,419 | 58.54% | 10,211 | 365,053 / 629,215 | 58.02% |
| AIR 2 | 50,500 | 30,095 | 59.59% | 20,405 | 750,787 / 1,274,090 | 58.93% |
| Katsura-11 | 79,930 | 63,867 | 79.90% | 16,063 | 11,987,426 / 12,940,068 | 92.64% |

Distinct counts each key once per batch and old counts the subset from
earlier batches. Retained counts each key once per run. Symbolic counts
use their own history confined to symbolic preprocessing. Both alternative
measures clear 50%. On AIR 2, for example, new keys account for 20,405 of
50,500 distinct batch keys but 1,543,564 of 2,733,928 calls. Repeated
hashing within the first batch of a key remains a separate opportunity.
These counts cannot attribute a slowdown to dependent probes or retention.

## Design if revisited

The ordinary [matrix builder](../../src/grobner/f4/macaulay.rs) already
maps batch handles to columns through a flat array. A persistent table
would have to earn its cost earlier, including during symbolic interning.
Extract the full-key interner from the private
[signature table](../../src/grobner/sigf4/table.rs) for both engines.
Keep signature-specific reducer choices, scan positions and sentinels
in the signature engine. Both engines already share monomial probing.
Use additive product hashes with exact exponent checks on hash matches.
Preserve deterministic worker merge order and batch-local numbering via
stamps. Sort columns by monomial order using exponents, never by ID.
Charge retained keys, slots, metadata and overlapping allocations on
resize to `max_live_bytes`. On AIR 2, retaining all 20,405 keys
at 612 exponents each would require 49,951,440 bytes for exponents alone.
