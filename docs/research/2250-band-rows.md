# Eight-row band claims and the sparse step's bounds check (#2250)

**Verdict:** adopted as an option: `SignatureTuning::band_width = 8` stays **opt-in**, and the
hoisted bounds check is adopted.
The band's sparse step is memory-bound at 9×9's degree-10 shape: a development screen puts it at
15 times the cost per product of an L2-resident band (§2). On bilinear 8×8 at 32 workers, one
paired attempt per row, eight-row claims take 0.950× the four-row wall at BabyBear
(850.5 s → 807.7 s; elimination 0.943×). The Goldilocks pair, which never bands, reads 0.997×.
Both arms return #2137's basis digests, and peaks are within 0.9%. One pair is descriptive. No guard
row has been read at eight rows, so the default stays 4 (#2242's rule). A 5% win, or even the
screen's best case of 1.55× on the kernel alone, does not bring 9×9 under 4 h by #2137 §8.3's model
(§4), so 9×9 is not re-attempted.
**Status:** 8×8 read 2026-12-18, 08:41–10:41 UTC, job `db9b80aaab50`, 4 of 4 attempts clean; screen
2026-12-18, 08:31 UTC.
**Measured at:** Zeebra `107ff4b29ed9028e937ce477cca3670da48e4c2f` (tag `measured/2250-band-width`), one
`m34_matrix` for both arms (SHA-256 `81318938…`), `--release` (thin LTO, 16 codegen units),
`RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, built into an empty target directory. Threadripper PRO
5995WX, `bench-job` publication mode, CPUs 8–39 under `bench-reserve.sh reserve 1,2,3,4`. The
screen ran at `107ff4b2` with only the test's own loop count changed, on CPUs 40–47 outside any
reservation (a development figure).
**Records:** [`research/2250-band-width/`](../../research/2250-band-width/README.md) (`screen.txt`,
`build.json`, the manifest under `jobs/`); the job's journal under `/buildcache/bench-jobs/db9b80aaab50/`.
**Issue:** #2250, from #2137 ([`2137-ranked-cascade-p620.md`](2137-ranked-cascade-p620.md) §9).

## 1. What changed

- **Band width.** `SignatureTuning::band_width` (4 or 8) sets how many targets a band-cascade
  claim sweeps together. Eight rows take one 64-byte cell per column, so one pivot entry's
  read-modify-write covers a whole cache line and serves eight rows instead of four. The serial
  pass and phase A keep four. `m34_matrix --band-width 4|8` sets it.
- **Bounds check.** The sparse AVX2 step checks a pivot's last column once and indexes without a
  check inside the loop. `Lane::pivot` now asserts that sparse columns ascend, which makes that
  one check cover every entry.
- **Equality.** The band suites check four- and eight-row bands against one row at a time, on the
  AVX2 and portable steps, with frozen rows. A ranked-cascade test checks eight-row claims against
  the serial pass at 8 and 32 workers. The 8×8 digests agree (§3).

## 2. Memory or arithmetic: a development screen

`perf_event_paranoid` is 2, which allows user-mode counters on a process the user starts.
#1952's capture skips ranked batches, so there is no replay of the real degree-10 band. The
ignored test `band_kernel_screen` instead builds a band of that batch's shape: 384,973 columns, and
64 random sparse pivots of about 22,000 entries each (5.7% dense, 6.39 G entries over 290,767
rows). It applies them with the shipped step until 2³⁰ cells have been stepped, one arm per process
under `perf stat`. The runs were on CPUs 40–47, one CCD with 8 cores sharing a 32 MiB L3, as on
the bench, where 32 workers fill four CCDs. A band small enough for L2 (8,192 columns, same
density) is the reference for arithmetic.

| Arm | Band per thread | ns per product | IPC | DRAM fills per product |
|---|--:|--:|--:|--:|
| 8 threads, 4 rows | 12.3 MB | 3.60 | 0.21 | 0.178 |
| 8 threads, 8 rows | 24.6 MB | 2.32 | 0.29 | 0.109 |
| 8 threads, 4 rows, per-entry check | 12.3 MB | 3.67 | 0.32 | 0.179 |
| 8 threads, 4 rows, L2-resident | 256 KiB | 0.24 | 3.28 | 0.000 |
| 8 threads, 8 rows, L2-resident | 512 KiB | 0.22 | 2.91 | 0.000 |
| 1 thread, 4 rows | 12.3 MB | 0.32 | 2.10 | 0.000 |
| 1 thread, 8 rows | 24.6 MB | 0.58 | 1.07 | 0.006 |

DRAM fills are `ls_any_fills_from_sys.mem_io_local`; the full counters are in `screen.txt`.

- **The step is memory-bound at this shape.** Eight threads with degree 10's band spend 15 times
  the L2-resident cost per product, at an IPC of 0.21. Eight bands of 12.3 MB do not fit one CCD's
  32 MiB L3, so the scattered read-modify-write goes to DRAM. This is the counter evidence §9 of
  the #2137 note could not give.
- **Eight rows halve the lines per product.** Each eight-row pivot entry costs about twice a
  four-row one (18.6 ns against 14.4) but serves twice the rows: 1.55× per product. DRAM fills per
  product fall by 0.61×.
- **Eight rows lose when four fit in L3.** One thread's 12.3 MB band fits the L3 and its 24.6 MB
  band does not (0.58 ns against 0.32). The width pays only where the team's bands already spill
  to DRAM, which depends on the batch's column count and on how many workers share a CCD.
- **The hoisted check is worth about 2%.** It removes 36% of instructions at four rows, but the
  loop waits on memory (3.67 ns → 3.60).

## 3. Bilinear 8×8 at 32 workers

| Row | `zeebra-w4` wall | `zeebra-w8` wall | w8 ÷ w4 | Elimination w8 ÷ w4 | RSS w4 → w8 | Digest (both arms) |
|---|--:|--:|--:|--:|--:|---|
| BabyBear | 850.5 s | 807.7 s | **0.950** | 0.943 (712.6 → 672.0 s) | 27.81 → 27.83 GiB | `b7363eee…` |
| Goldilocks (null control) | 2,720.3 s | 2,711.8 s | 0.997 | — | 32.50 → 32.78 GiB | `91fbdf8d…` |

- **BabyBear.** Eight rows save 43 s, almost all of it in elimination (40.6 s). The median clock of
  the w8 attempt was 3% lower than w4's (1.33 against 1.37 GHz in `bench-job`'s grouped rule), so
  the gain is not a clock artefact. Both arms swept 81,222 rows in bands.
- **Goldilocks.** It has no 31-bit lane, so the switch cannot act. Its 0.997 is the noise of this
  pair, and BabyBear's 0.950 lies well outside it.
- **Digests** equal #2137's for both rows (`tables-8x8.md` there), and peaks move by under 1%.
- **Why 8×8 gains less than the screen.** 8×8's large batches have fewer columns than 9×9's
  degree 10, so more of each worker's band stays in L3. §2 shows that eight rows only pay once the
  bands spill.

## 4. Against the 9×9 model (#2137 §8.3)

The model puts a 9×9 completion at about 13–16 h at 32 workers. Elimination is 11,217 s of degree
10's 13,444 s. Even if the screen's 1.55× held for every elimination from degree 10 on, the
model's remaining work would shrink to roughly 9–11 h. 8×8's measured 0.943× on elimination would
leave it near 13–15 h. Neither brings a 4 h completion within reach, so #2250's condition for
re-attempting 9×9 is not met. A lever that cuts DRAM traffic by several times is still needed: for
example narrower accumulators, a column-blocked sweep that keeps the band's working set in L3, or
fewer workers per CCD on these batches.

## 5. Decision

- **`band_width = 8` stays opt-in.** It wins 5% on the one banding row read, with no measured loss.
  But one pair is descriptive, and the screen shows it can lose where four-row bands fit in L3. A
  default change needs #2242's guard rows at eight rows, and nine pairs for a speed claim (M44
  plan §4).
- **The hoisted bounds check is adopted.** It is behaviour-neutral, the equality suites pass, and
  it is worth about 2% where memory dominates.
- **The screen is retired with this note.** `band_kernel_screen` was last carried at commit
  `dc7ea60f` (tag `measured/2250-band-screen`; `research/2250-band-width/screen.sh` runs against it).
