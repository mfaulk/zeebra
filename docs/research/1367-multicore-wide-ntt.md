# #1367: a cache-blocked multicore wide-field NTT (development stage)

**Verdict:** pending. At 8 workers the opt-in parallel transform reads 0.69–0.87 of `ark-poly`
with `parallel` from 2^12 to 2^22 (development figures); the pinned 8- and 16-worker gate decides.
The serial default is unchanged, because the blocked layout is not faster at every size.

**Measured at:** `c83d4f61` (tag `measured/1367-multicore-wide-ntt`; binaries built from its tree), AMD
Threadripper PRO 5995WX bench host, 2026-12-16, `--release` (thin LTO, 16 codegen units),
`CARGO_INCREMENTAL=0`, target `x86-64-v3`. `ark-ff` and `ark-poly` 0.6.0. Unreserved: `taskset`
only, load average 3–8 from other sessions, so these are **development figures** and only the
paired ratios carry over. Records: [`research/1367-multicore-wide-ntt/`](../../research/1367-multicore-wide-ntt/README.md).

**Issue:** #1367 (laptop stage). **Sibling:** #1208. **Prior reads:** #1364
([`field-ops-vs-arkworks.md`](field-ops-vs-arkworks.md)), #732 ([`multicore-ntt.md`](multicore-ntt.md)).

## 1. What changed

- `src/fft/blocked.rs`: a radix-2 kernel that performs the reference kernel's butterflies on the
  same operands in another order, so its output is identical. After the bit reversal, all passes up
  to a 128 KiB block run block by block in L2 over a contiguous per-pass twiddle ladder; the
  remaining passes stream the buffer, compacting each 256-twiddle tile out of the strided domain
  once per pass. Every phase is a set of disjoint ranges, so a team from `util::team::run` runs it
  with a poisonable barrier between phases (a panicking member releases the rest). The inverse's
  read-back and `1/n` scaling are one more phase.
- `evaluate_parallel`, `interpolate_parallel`, `try_interpolate_parallel`: the kernel on a team,
  for power-of-two power-sequence domains of at least 2^12 points over `Send + Sync` fields
  (`FiniteField::run_concurrent`). Everything else, and `workers <= 1`, is the serial transform.
- The row kernel (`Butterflies::row`) always receives contiguous twiddles. It is the seam for
  #1208's packed 31-bit butterflies: a packed kernel implements `row` and reuses the driver.

No new dependency. Tests: the kernel against the reference, forward and inverse, BN254 Fr,
BLS12-381 Fr and KoalaBear, 2^1 to 2^16, eight plans (1, 2, 3, 8 workers and forced tiny blocks and
tiles); the public functions against `evaluate`/`interpolate` at 1, 2, 4, 8 workers over the same
fields and sizes; fallbacks and panic propagation.

## 2. Single thread: the layout (#1463's hypothesis)

`examples/ntt_layout.rs`, blocked / reference, the median over rounds, then over two processes
(cpu 40, 5 rounds; cpu 41, 9 rounds). Below 1 means the blocked layout is faster.

| Field | 2^10 | 2^11 | 2^12 | 2^13 | 2^14 | 2^16 | 2^18 | 2^20 | 2^22 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| BN254 Fr | 0.98 | 1.00 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.98 | 0.97 |
| BLS12-381 Fr | 0.99 | 1.01 | 1.02 | 1.00 | 1.00 | 0.99 | 0.98 | 0.98 | 0.97 |

Odd sizes in the records agree. A block of 1024 elements reads within 0.02 of the default 4096;
16384 is worse at 2^13–2^14 (1.03–1.07) and level above. On this x86-64 host the 254-bit transform is bound by multiplication, not by twiddle
traffic: the gain is 2–3% and does not grow past L2 or past L3 (2^20 is 32 MiB). Below one block
the ladder is pure overhead, and BLS12-381 reads 1.01–1.02 at 2^11–2^12 in both processes.
**The serial default stays on the reference kernel**: it is exact either way, but not never
slower. Whether the M4 Pro's larger 2^20+ deficit (#1463) is the layout is a laptop read this host
cannot give.

## 3. Single thread against `ark-poly`

The serial transform (unchanged) against serial `ark-poly`, `zeebra / ark`, one process:

| Op | 2^10 | 2^12 | 2^14 | 2^16 | 2^18 | 2^20 | 2^22 |
|---|---:|---:|---:|---:|---:|---:|---:|
| BN254 `fft` | 0.86 | 0.91 | 0.93 | 0.93 | 0.94 | 0.90 | 0.90 |
| BN254 `ifft` | 0.86 | 0.89 | 0.90 | 0.91 | 0.91 | 0.81 | 0.91 |
| BLS12-381 `fft` | 0.87 | 0.90 | 0.90 | 0.92 | 0.92 | 0.95 | 0.93 |
| BLS12-381 `ifft` | 0.86 | 0.90 | 0.89 | 0.92 | 0.91 | 0.93 | 0.91 |

This repeats #1364's bench-host read (0.88–0.95): the single-thread half of the gate is met here.

## 4. Eight workers against `ark-poly` with `parallel`

Zeebra `zworkers=8` against `ark-poly` on 8 rayon threads, both on cpus 48–55, `zeebra / ark`,
median of three processes (range in the records). At 2^10 Zeebra is serial by the size gate.

| Op | 2^10 | 2^12 | 2^14 | 2^16 | 2^18 | 2^20 | 2^22 |
|---|---:|---:|---:|---:|---:|---:|---:|
| BN254 `fft` | 0.75 | 0.73 | 0.73 | 0.80 | 0.83 | 0.83 | 0.70 |
| BN254 `ifft` | 0.76 | 0.69 | 0.74 | 0.80 | 0.83 | 0.80 | 0.72 |
| BLS12-381 `fft` | 0.76 | 0.72 | 0.74 | 0.81 | 0.85 | 0.84 | 0.70 |
| BLS12-381 `ifft` | 0.79 | 0.69 | 0.73 | 0.82 | 0.87 | 0.81 | 0.73 |

Three single rounds read 0.90–1.10 (BN254 at 2^12–2^16 in the first process, BLS12-381 `fft` 2^16
in one); every process median is below 1 from 2^12. Absolute, BN254 `fft`: 2.2 ms at 2^16, 58 ms at
2^20 and 252 ms at 2^22 against 2.8, 70 and 356 ms. Zeebra's own speedup at 8 workers over its
serial transform is about 6x at 2^20 and 5.4x at 2^22.

## 5. What the bench host must decide

- The gate: forward and inverse at or below `ark-poly` at 8 and 16 workers from 2^16, pinned
  inside a reservation, three processes per row. 16 workers was not read here.
- The size gate `PARALLEL_MIN_SIZE = 2^12` and the block size, at 8 and 16 workers.
- Whether to switch the serial default to the blocked kernel anyway (§2: 2–3% from 2^13, 1–2% slower
  at 2^11–2^12 over BLS12-381). A plan that uses the reference kernel below one block would remove
  the small-size cost; it was not built here.

Not done here: the derived operations (#1367 item 3: dense multiply, `evaluate` over a domain,
interpolation inside `multiply`) still call the serial transform, so nothing on the solve path uses
the parallel one yet. #1208's packed kernel is the other consumer of the driver.
