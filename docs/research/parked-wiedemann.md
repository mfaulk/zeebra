# #1969 Reusing a Wiedemann product team

**Verdict:** adopted: the parked team at 25,000 cells a member is `FglmControl`'s default since M45 (#2329), with `without_parked_products()` as the escape. The pinned read ([`m45-s-point.md`](m45-s-point.md) §4) took the call to 0.68–0.71 of the per-product team's at D = 2,401 and to 0.959 [0.936, 0.987] on top of the moment certificate at D = 16,807 at 32 workers. `wiedemann_workers` stays 16: a team of 32 was 1.034× on the call, so #1969's own 32-member rule fails. On the laptop, at eight members, the two conversions took 0.807 and 0.802 of the per-product team's time.

**Measured at:** `4134a829caffe3f89fd421a80fbf043524da0fdc`, 2026-12-13, Apple M4 Pro, 14 logical CPUs, 48 GiB, macOS 15.7.3, rustc 1.95.0. Release with LTO off and research-sigf4. Unpinned development figures, three trials per cell. [Protocol and private counters](../../research/1969-parked/README.md) · [Full table](../../research/1969-parked/tables.md).

## Conversion and dispatch

Both Poseidon2 RF2 seed 0 fixtures used a single graded basis per fixture.
The timing starts before conversion, includes the last operator and ends after
the team joins. Each trial compared every lex polynomial to the initial
conversion. Goldilocks RP2 used adaptive conversion throughout. On KoalaBear
RP3, adaptive selected classical at one worker, so the probe refused that
trial. I repeated the complete KoalaBear sweep with Wiedemann forced.
Both final lex digests agree with the prefixes in the
[certificate study](transpose-certificate.md).

Medians with the original 50,000 cells per member threshold in both arms,
at eight members. Dispatch is the mean time to the first **other** member
starting its block, then the median over trials.

| D | Products | Spawns before → parked | Dispatch µs | Conversion ms | Parked reconstruction |
|---|---:|---:|---:|---:|---:|
| 2,187 | 6,560 | 45,920 → 7 | 13.78 → 8.02 | 1,449.66 → 1,170.16 | 5.29% |
| 2,401 | 7,202 | 50,414 → 7 | 14.86 → 7.91 | 1,308.14 → 1,049.16 | 4.56% |

Each conversion took 2D−1 transpose and D forward products. At one worker,
the parked option starts no threads and the median ratios were 0.999 and
1.001. At caps 16 and 32 the actual members were 14 on KoalaBear and 12
on Goldilocks. The full table reports reconstruction shares for each request.
Dispatch measures only the first remote start. It excludes the wait for the
last block, thread teardown and result assembly. The conversion difference
also includes reusing the forward partition.

## Gate and ownership

With a cap of 32, minimum cells per member of 25k, 50k and 100k gave
1,216, 1,212 and 1,235 ms on KoalaBear and 1,075, 1,168 and 1,135 ms on
Goldilocks. **25k** is the candidate for the host sweep. It had the best
worst slowdown against the fastest of those three choices per fixture.
It gives the same 14 members as 50k on KoalaBear. Neither fixture establishes
a crossover for the sparse Feistel row. The shipped threshold stays at 50k.

The opt-in control owns a scoped team for the whole attempt loop, including
retries, prefix closure and forward evaluation. Each member keeps its column
range. Per-worker channels let members sleep between requests and during
reconstruction. The caller shares a copy of the current vector, computes
block zero and combines replies in range order. This costs one additional
D-vector per parallel step. The classical dependence team owns evolving
span state, whereas this team borrows a fixed operator and changes product
direction. Both use the same scoped spawn and join helpers.

## Bench-host decision left on #1969

Run the regular release `m34_matrix` on Goldilocks RP3 at D = 16,807 with
`--task lex --stages --wiedemann-workers N` for N = 8, 16 and 32, with and
without `--parked-products 25000`. Compare conversion clocks, complete digests
and reconstruction shares. Repeat the private first-worker counter separately
with the host shape enabled. Include Feistel-MiMC r9 at w59, Katsura-13 and
the one-worker guards. Require 32 members at most 0.75 of the 16-member time
and no guard above 1.02. If reuse still misses, examine the per-step barrier
against #1964. The laptop could not distinguish 16 from 32 physical workers.
