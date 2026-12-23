# #2268: a tiled bit reversal in the blocked transform

**Verdict:** adopted. From 256 KiB up the blocked driver's bit reversal moves square tiles through
a buffer instead of swapping one pair at a time. With the packed row over BabyBear and KoalaBear
the transform is 1.75–1.78× faster at 2^20 on one worker and 1.96× on a team of 8, against a gate
of 1.15×; over BN254 Fr and BLS12-381 Fr no size is slower than 1.005×, against a bound of 1.02×.
The output is the same permutation. Development figures; the pinned read is #1208's.

**Measured at:** Zeebra `9bae153c` (tag `measured/2268-tiled-bit-reversal`), Apple M4 Pro
(aarch64), macOS 15.6, rustc 1.95.0, `--release` with thin LTO and 16 codegen units, unpinned and
unreserved, 2026-12-23. These are **development figures**: the ratios are paired within one
process, the absolute times are this laptop's. Records:
[`research/2268-tiled-bit-reversal/`](../../research/2268-tiled-bit-reversal/README.md).

**Issue:** #2268. **From:** #1208
([`1208-packed-butterflies.md`](1208-packed-butterflies.md) §5). **Driver:** #1367
([`1367-multicore-wide-ntt.md`](1367-multicore-wide-ntt.md)).

## 1. What changed

`fft::blocked` starts every transform with the bit-reversal permutation. It was one swap per index
pair, at addresses that share no cache line, so above the cache each swap is two misses. With
packed butterflies that loop had become 38–53% of the transform over a 31-bit field.

The tiled form is COBRA (Carter and Gatlin, 1998). Write an index as `(a, b, c)` with `a` and `c`
of `q` bits. Its reversal is `(c', b', a')`, so the rows `(·, b, ·)` and `(·, b', ·)` map onto
each other, and one such pair of rows is a unit of work:

1. copy the `2^q` rows `(a, b, ·)`, each `2^q` contiguous elements, into a tile at `(a', c)`;
2. swap the tile, column by column, with the rows `(c', b', ·)`;
3. copy the tile back to the rows `(a, b, ·)`, unless `b = b'`.

Every read and write of the buffer is a run of `2^q` adjacent elements, and the tile stays in the
first-level cache.

- `Plan::reversal_bits` is `q`; 0 is the pairwise loop. `Plan::new` sets it.
- **Where it starts:** a buffer of 256 KiB (2^16 elements of 4 bytes, 2^13 of 32).
- **Tile:** at most 32 KiB and at most 2^6 a side, so `q` = 6 at 4 and 8 bytes and 5 at 32.
- **Team:** units are disjoint, and member `i` takes every `workers`th unit. `q` falls until
  there are four units a member; below `q` = 3 the plan keeps the pairwise loop.
- It is in the driver, so it reaches `evaluate_parallel` and `interpolate_parallel` (scalar row)
  as well as the packed kernel, which no public transform calls yet.

## 2. Choosing the tile

A scratch sweep of the permutation alone, before it went into the driver (not recorded; one
process, minimum of 5), set the constants. Times in µs:

| Element | Size | Pairwise | q = 4 | q = 5 | q = 6 | q = 7 | q = 8 |
|---|---|---:|---:|---:|---:|---:|---:|
| 4 bytes | 2^16 | 61 | 33 | 31 | 25 | 29 | 74 |
| 4 bytes | 2^20 | 2,585 | 507 | 496 | 367 | 354 | 763 |
| 4 bytes | 2^22 | 10,928 | 2,261 | 2,054 | 2,050 | 1,808 | 2,850 |
| 32 bytes | 2^14 | 44 | 15 | 16 | 21 | 111 | 45 |
| 32 bytes | 2^18 | 1,669 | 246 | 239 | 258 | 1,188 | 1,582 |
| 32 bytes | 2^20 | 5,402 | 2,134 | 2,324 | 2,033 | 4,959 | 5,688 |
| 32 bytes | 2^22 | 15,374 | 16,248 | 15,813 | 12,619 | 20,850 | 22,483 |

A tile past 64 KiB loses most of the gain, which is why #1208's scratch program, at `q` = 8 and
one element at a time, read 2.7× at 2^20 where this reads 7×. At 2^12 and 2^14 of 4 bytes every
form is level. At 2^22 of 32 bytes (128 MiB) the tiled form is level with the pairwise loop.

## 3. The transform

`ntt_layout`, both arms the blocked transform with the same row, the other arm with
`against-reversal=0`. Ratio is tiled / pairwise per round, median of 7 rounds; the first two
tables give both processes.

**Packed row, one worker** (`packed-31bit.w1.{1,2}.tsv`):

| Size | BabyBear | KoalaBear | Tiled, µs (KoalaBear) |
|---|---|---|---:|
| 2^12–2^15 | 1.00 | 1.00 | (pairwise loop) |
| 2^16 | 0.77, 0.82 | 0.78, 0.77 | 152 |
| 2^18 | 0.62, 0.62 | 0.63, 0.63 | 665 |
| 2^20 | 0.56, 0.57 | 0.57, 0.57 | 3,175 |
| 2^22 | 0.58, 0.57 | 0.59, 0.59 | 15,030 |

**Packed row, team of 8** (`packed-31bit.w8.tsv`, one process): 0.88 at 2^16, 0.70–0.71 at 2^18,
0.51 at 2^20 and 0.42 at 2^22. The pairwise loop does not scale on a team above the cache, and
the tiled one does.

**Scalar row, one worker** (`scalar-narrow.w1.tsv`): KoalaBear 0.88 at 2^16, 0.73 at 2^20 and
0.74 at 2^22; Goldilocks 0.87, 0.80 and 0.88.

**Wide fields** (`wide.w1.{1,2}.tsv`, `wide.w8.tsv`, `wide-large.w1.tsv`):

| Size | BN254 Fr, 1 worker | BLS12-381 Fr, 1 worker | BN254 Fr, 8 | BLS12-381 Fr, 8 |
|---|---|---|---|---|
| 2^13 | 1.00, 0.99 | 1.00, 1.00 | 1.01 | 0.99 |
| 2^14 | 0.99, 0.99 | 0.99, 0.99 | 0.96 | 1.00 |
| 2^16 | 0.99, 0.99 | 0.99, 0.98 | 0.99 | 0.98 |
| 2^18 | 0.97, 0.97 | 0.96, 0.96 | 0.94 | 0.93 |
| 2^20 | 0.99, 0.99 | 0.99, 0.99 | 0.96 | 0.97 |
| 2^21, 2^22 | 1.00, 1.005 | not read | not read | not read |

Over a 32-byte element the permutation is a few percent of a transform whose butterflies are
4-limb Montgomery products, so the whole moves by at most 4% at one worker and 8% on a team.
Below 2^13 both arms run the pairwise loop; the team rows there read 0.97–1.04, which is the
spread of two identical arms when a call is 130 µs of mostly thread start.

## 4. Against the gate

| Clause | Reading | Status |
|---|---|---|
| ≥ 1.15× on the blocked transform at 2^20, 31-bit field, packed kernel | 1.75–1.78× at one worker, 1.96× at 8 | Met, as development figures |
| No size slower than 1.02× over the wide fields | Worst 1.005× (BN254 Fr, 2^22) at one worker | Met at one worker. The team rows below 2^13, where the change is inactive, are noise |
| Equality with the pairwise loop at every size and plan the tests cover | `fft::blocked` tests: every size 2^1–2^16, sides 2^1 to 2^4 forced, teams of 1 to 8, three fields; the default plan at 2^17 and 2^18 | Met |

## 5. What remains

1. **The pinned read**, with #1208's, on the bench host: x86-64 has a different cache and TLB,
   so the three constants (256 KiB, 32 KiB, side 2^6) are to be re-read there.
2. **2^22 and up over 32-byte elements** is level, not faster. A tile pair there spans 128 MiB;
   a software-prefetched or two-level form was not tried.
3. The packed transform's share in the permutation after this change was not re-attributed.
