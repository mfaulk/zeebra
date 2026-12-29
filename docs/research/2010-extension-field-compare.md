# OpenF4, Zeebra and Singular on matched extension fields: the frozen manifest and a laptop read (#2010)

**Verdict:** pending. The instrument is built and every basis it accepted checks: 41 cells at GF(16), both GF(256) moduli and a GF(31) control, 0 disagreements between engines, Singular's basis among them on all 27 cells where it has the field. On the laptop at a 120 s wall, Zeebra and OpenF4 stop at the same rung on every extension field (MQ n = 18, bilinear 7×7) and Singular one MQ rung lower. Zeebra and OpenF4 differ by at most 2.5× on any cell above one second and a rung costs 5 to 8 times the one below, so the frontier alone will rarely separate them; the bench read has to report times at the top rungs as well. Which engine completes the largest basis under the P620 budget is that read's question.

**Status:** laptop stage done, 2026-12-28. The P620 read, the eight-worker arms and the `openmp` OpenF4 qualification remain.

**Measured at:** Zeebra `771dfe82c0054b00020d3a10a093a34bae216d7a`, with
[`extfield_arm.rs`](../../research/2010-extension-field-compare/extfield_arm.rs) copied into
`examples/`. OpenF4 `7155c6ec4e5f776e0e12202716dc7da58469e77b` (serial driver, Apple clang 17.0.0,
`-O3 -DNDEBUG`), Singular 4.4.1. Apple M4 Pro laptop (macOS arm64), rustc 1.95.0, release build
with thin LTO, one worker, up to three attempts a cell, unpinned: every time below is a
**development figure**. The fixtures, the checks and the agreement are machine-independent.
Records and recipe: [`research/2010-extension-field-compare/`](../../research/2010-extension-field-compare/README.md).

## Summary

| Question | Answer |
|---|---|
| **What is frozen?** | [`manifest.json`](../../research/2010-extension-field-compare/manifest.json): #2006's three moduli, each tied to its crate type, and GF(31); grevlex with x1 > … > xn; #2006's two families; 15 rungs; the held-out seed; the SHA-256 of all 60 fixtures (§1) |
| **Are the inputs held out?** | Yes. A different seed (2010, not 2006) and a different generator: a SHA-256 counter stream any language reproduces, where #2006 used Rust's `StdRng`. Generic random coefficients, no cryptographic structure (§1) |
| **How is a basis checked?** | By the harness's own arithmetic over the stated modulus, no engine consulted: monic, reduced, every generator reduces to zero, every S-pair reduces to zero, the planted point is a zero. Then the engines' bases are compared by canonical digest (§2) |
| **Did every basis check?** | 285 completed attempts, 285 checked. 41 cells, 0 disagreeing. Singular agreed on 27 cells; at 0x11B, which it refuses, Zeebra and OpenF4 agreed on all 10 (§3) |
| **Where does each engine stop on the laptop?** | At 120 s: Zeebra and OpenF4 at MQ n = 18 and bilinear 7×7 on every extension field, Singular at MQ n = 16 and bilinear 7×7. At GF(31) Zeebra and OpenF4 finish MQ n = 20, the top of the laptop ladder (§4) |
| **Who is faster below the stop?** | MQ at an extension field: OpenF4 1.8–1.9× at n = 14, level at n = 16, Zeebra 1.5–1.6× at n = 18. Bilinear: Zeebra 1.9–2.1× from 6×6 up. Singular 2.4–4.4× behind Zeebra at the extension fields, up to 11× at GF(31). OpenF4 holds 4–7× Zeebra's peak memory from MQ n = 16 (§4) |
| **Can the bench host rerun it as is?** | Yes: `run.py run --plan bench` under the `discovery` tier's 1,740 s wall and 64 GiB cap, a capped cgroup an attempt, one and eight workers (§5) |

## 1. The manifest and the fixtures

| Field label | Field | Crate type | Engines |
|---|---|---|---|
| `gf16` | GF(2)[t]/(t⁴ + t + 1) | `Gf16` | Zeebra, OpenF4, Singular `(2^4,a)` |
| `gf256-0x11d` | GF(2)[t]/(t⁸ + t⁴ + t³ + t² + 1) | `Gf256Mq` | Zeebra, OpenF4, Singular `(2^8,a)` |
| `gf256-0x11b` | GF(2)[t]/(t⁸ + t⁴ + t³ + t + 1), AES's | `Gf256` | Zeebra, OpenF4; Singular refuses |
| `gf31` | GF(31), the control | `Zp31` | all three |

- **Moduli.** The three #2006 admitted, unchanged. `fixtures.py check` confirms each is
  irreducible, that its bit pattern is its written polynomial, and that it is on #2006's list. No
  isomorphism is applied: every engine computes over the modulus the fixture states (Singular's
  scripts check that their `a` is a root of it, #1849).
- **Order.** grevlex, x1 > x2 > … > xn, declared in that order to every engine. OpenF4 receives
  `v000`, `v001`, … through the adapter's renaming (#2006 §3).
- **Families.** #2006's: planted dense MQ with m = 2n (every monomial of degree ≤ 2, a uniformly
  random nonzero coefficient on each, the constant set so a random point with nonzero coordinates
  is a root), and planted bilinear k × k with m = 2k + 2 (every product across the two blocks,
  every linear term, the planted constant). Rungs: MQ n = 8, 10, …, 22 and bilinear k = 4, …, 10.
  The laptop plan stops at n = 20 and k = 9.
- **Seeds.** Each coefficient is drawn from SHA-256 of `2010/<row>/<field>/<counter>`,
  rejection-sampled below the field's order. #2006's rows used seed 2006 through `StdRng`, whose
  stream is not promised across `rand` versions; this one is fixed bytes, and a test pins its
  first values. The fixtures are not committed (2.3 MB); their 60 digests are, and `run.py`
  refuses to run unless every regenerated file matches.

## 2. The instrument

- **One process an attempt.** `extfield_arm` runs one engine once on one cell and prints one JSON
  line. Zeebra is the in-process `ZeebraSolver` at default options with the wall as F4's
  `max_wall_time` and the memory ceiling as `F4Options::with_memory_ceiling`; OpenF4 and Singular
  are their adapters' subprocesses. `run.py` adds the parent's process wall, wait4's peak RSS and
  CPU over the arm and the engine it started, and CPU over wall as effective parallelism.
- **No verification inside an attempt.** OpenF4's adapter used to solve with Zeebra inside every
  run to verify it. At the top of a ladder Zeebra may not finish inside the same wall, which would
  leave OpenF4's basis unusable, and a reference solve inside the attempt would count against the
  attempt's memory cap on the bench host. `OpenF4Solver::unverified()` (new here) returns the
  basis as `Complete`, and the harness checks it afterwards like every other engine's.
- **The checks**, on every completed attempt, by `run.py`'s arithmetic over the manifest's field:
  the basis is monic and reduced under grevlex; every fixture generator reduces to zero modulo it
  (the input ideal lies inside the basis's ideal); every S-pair not skipped by the coprime
  criterion reduces to zero (it is a Gröbner basis); the planted point is a zero of every element
  (the ideal is not the unit ideal and contains the planted root). The reverse inclusion is what
  agreement between engines supplies. The tests show each check failing on its own kind of wrong
  basis, a basis read over the other GF(256) modulus included.
- **The ladder rule.** For each engine, family, field and worker count the rungs run smallest
  first, and the first rung that does not complete stops the climb; larger rungs are recorded
  `not-attempted`. A refusal costs nothing and does not stop it.
- **Stops.** OpenF4 and Singular are killed by their supervisors at the wall. Zeebra checks its
  deadline between F4 steps, and on the laptop it overran a 120 s wall by 34–56 s on four MQ-20
  and bilinear-8×8 cells before stopping itself. Once it was still inside one step at wall + 64 s
  and the parent killed it, which `run.py` types `timeout` for Zeebra (as `bench-job` types a
  Zeebra arm killed at its job wall) and `unattributed` for a comparand (the protocol's §3,
  rule 5). None of these changes a frontier here: no overrun ended in a completed basis.

## 3. Verification

| Field | Cells checked | Engines agreeing on each | Singular among them |
|---|--:|---|--:|
| `gf16` | 10 | Zeebra, OpenF4; Singular on 9 | 9 |
| `gf256-0x11d` | 10 | Zeebra, OpenF4; Singular on 9 | 9 |
| `gf256-0x11b` | 10 | Zeebra, OpenF4 | 0, refused |
| `gf31` | 11 | Zeebra, OpenF4; Singular on 9 | 9 |

Every completed attempt (285) passed all five checks, and on every cell every engine's basis had
the same canonical digest. Each basis is the planted point's ideal, x_i − a_i: the systems are
overdetermined enough that the root is unique, so the reduced basis is linear and the quotient
has dimension one. That makes the S-pair check trivial on these rows. It is kept because the
bench host's larger rungs could stop being so.

## 4. Development read

Engine wall in seconds, the least of up to three attempts (one above 10 s). Zeebra's is the basis
stage of the in-process call; OpenF4's and Singular's are process wall from their supervisors,
about 15 ms of which is process start. Peak RSS is wait4's, in MiB.

| Row | Field | Zeebra | OpenF4 | Singular | Zeebra MiB | OpenF4 MiB |
|---|---|--:|--:|--:|--:|--:|
| `mq-n14-m28` | `gf16` | 0.83 | 0.47 | 2.15 | 40 | 29 |
| | `gf256-0x11d` | 0.92 | 0.49 | 2.32 | 31 | 29 |
| | `gf256-0x11b` | 0.93 | 0.52 | refused | 39 | 29 |
| | `gf31` | 0.16 | 0.17 | 1.65 | 26 | 30 |
| `mq-n16-m32` | `gf16` | 6.16 | 6.56 | 15.49 | 92 | 383 |
| | `gf256-0x11d` | 6.92 | 6.95 | 16.39 | 98 | 391 |
| | `gf256-0x11b` | 6.95 | 7.38 | refused | 98 | 391 |
| | `gf31` | 1.14 | 1.91 | 12.96 | 80 | 385 |
| `mq-n18-m36` | `gf16` | 33.2 | 52.5 | > 120 | 240 | 1,142 |
| | `gf256-0x11d` | 36.9 | 56.4 | > 120 | 255 | 1,160 |
| | `gf256-0x11b` | 37.0 | 57.9 | refused | 246 | 1,169 |
| | `gf31` | 5.92 | 13.9 | > 120 | 167 | 1,155 |
| `mq-n20-m40` | extension fields | > 120 | > 120 | not attempted | | |
| | `gf31` | 33.6 | 85.1 | not attempted | 439 | 3,062 |
| `bilinear-6x6-m14` | `gf16` | 0.62 | 1.22 | 2.11 | 42 | 101 |
| | `gf256-0x11d` | 0.64 | 1.28 | 2.18 | 44 | 101 |
| | `gf256-0x11b` | 0.64 | 1.31 | refused | 43 | 103 |
| | `gf31` | 0.22 | 0.43 | 1.51 | 35 | 101 |
| `bilinear-7x7-m16` | `gf16` | 14.1 | 27.1 | 61.3 | 228 | 839 |
| | `gf256-0x11d` | 14.1 | 28.6 | 62.2 | 227 | 965 |
| | `gf256-0x11b` | 14.3 | 29.3 | refused | 237 | 867 |
| | `gf31` | 5.31 | 7.64 | 55.0 | 182 | 979 |
| `bilinear-8x8-m18` | every field | > 120 | > 120 | > 120 | | |

The smaller rungs are in [`laptop/summary.md`](../../research/2010-extension-field-compare/laptop/summary.md).

- **The frontier ties on the laptop.** At every extension field Zeebra and OpenF4 complete the
  same largest rung, MQ n = 18 and bilinear 7×7, and Singular completes MQ n = 16 and bilinear
  7×7. At GF(31) Zeebra and OpenF4 both reach n = 20, the top of the laptop's MQ ladder. Zeebra
  and OpenF4 are within 2.5× of each other on every cell above one second, and a rung costs 5–8
  times the one below it, so a single wall separates two engines only when it falls between their
  times on one rung. The bench read should publish the top two rungs' times beside the
  frontier, which #2010's "per-field verified timings" already asks for.
- **#2006's MQ lead for OpenF4 reproduces on held-out rows and then reverses.** At n = 14 OpenF4
  is 1.8–1.9× faster at all three extension fields, as #2006 measured on its development rows. At
  n = 16 the two are level, and at n = 18 Zeebra is 1.5–1.6× faster. At GF(31) the engines are
  level at n = 14 and Zeebra leads by 2.3–2.5× at n = 18–20. #2006's hypothesis for #1848, a
  per-multiplier table kernel, still fits the small rungs; the large ones are not decided by the
  multiply.
- **The extension premium is Zeebra's larger cost on MQ.** From GF(31) to an extension field at
  n = 18, Zeebra's time grows 5.6× (GF(16)) and 6.2–6.3× (GF(256)); OpenF4's grows 3.8× and
  4.1–4.2×. On bilinear 7×7 it is the other way: Zeebra 2.6–2.7×, OpenF4 3.5–3.8×.
- **Bilinear: Zeebra leads at every rung from 6×6**, by 1.9–2.1× over OpenF4 at the extension
  fields and 1.4–1.9× at GF(31), as #2006 found on its rows.
- **Memory.** OpenF4's matrices are dense: it holds 4–7× Zeebra's peak at MQ n = 16–20 and
  bilinear 7×7, and 15.1 GiB at its 120 s kill on bilinear 8×8 at GF(31), where Zeebra held
  2.0 GiB at its own stop.
  Under the bench host's 64 GiB cap OpenF4 may stop on memory before time.
- **Where the time goes.** Everything outside the basis computation (process start, input
  expansion, output normalization) is at most 0.13 s, and at most 3.4 % of any attempt above one
  second: Zeebra's process wall less its basis stage, OpenF4's less its driver's `solve_ns`,
  Singular's less its `timer`. The whole gap is in the basis computation. Pair counts and matrix dimensions are not reported by OpenF4's driver or Singular,
  so the attribution #2010 asks for is the bench read's, with Zeebra's F4 statistics beside it.
- **Effective parallelism** was 0.97–1.00 on every attempt above one second: each engine used one
  core at one worker.

## 5. What the bench host runs

[`research/2010-extension-field-compare/README.md`](../../research/2010-extension-field-compare/README.md)
has the commands. In short: provision the serial OpenF4 driver, build `extfield_arm` from the
measured commit and keep it in `pinned_store.py`, write and check the fixtures, run the study's
tests, then `run.py run --plan bench --workers 1` under `benchlock.sh` and a reservation. The plan
is #2000's P620 budget at the `discovery` tier: a 1,740 s wall and a 64 GiB cap an attempt, each
attempt in its own capped cgroup (`tools/attempt_cgroup.py`), the whole ladder, three attempts a
cell under 60 s. Then the eight-worker arms: Zeebra, and OpenF4 only through the `openmp` driver
after its bases have matched the serial driver's on every extension-field rung (#2006 §5).
Singular is single-threaded and records a refusal at eight workers.

What the bench read decides, and this note does not:

- the largest verified rung per engine and field under the budget, with the top rungs' times
  and peak RSS;
- whether OpenF4's memory or Zeebra's time ends the MQ ladders first at n = 20–22;
- whether the `openmp` driver is correct at the extension fields, and its eight-worker times;
- one follow-up for #1793, or why none: on this read the candidate is Zeebra's MQ extension
  premium at n = 18 (5.6–6.3× against OpenF4's 3.8–4.2×), which the bench host should confirm
  pinned before #1848's table kernel is costed against it.
