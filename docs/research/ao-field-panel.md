# The AO-field panel against grobx: a laptop development read (#1189, item 1)

**Verdict:** reference. Laptop AO-field comparisons and capability checks.

**Measured at:** `27e4afd8` (the `examples/m34_matrix.rs` harness commit; `src/` identical to
`origin/main` at `15a70eb8`). grobx 0.155.1 at `8005a2a1`, through the pinned
`tools/external/grobx-driver` built on this host (sha256 `c616976bda7b6c16…`).
**Mode:** development, on a laptop (Apple M4 Pro, 14 cores, macOS). Unpinned, unreserved, one
attempt per arm, a 120 s wall. Zeebra was built with thin LTO and 16 codegen units, not the
repository's fat-LTO release profile. **No figure here decides anything.**
**Issue:** #1189. **Data:** [`research/1189-ao-field-panel/`](../../research/1189-ao-field-panel/README.md).

## Scope

This covers item 1 of #1189 only: the structured panel rows re-keyed at the fields that
arithmetization-oriented hashes and proof systems use, and item 3's three tasks on those rows.
Item 2, public round-reduced AO permutation generators, waits on the owner's decision about which
AO systems are public (#668; M35 plan §6.4). This panel has no AO permutation rows.

It is a **new panel**. It does not edit #1162's panel, its baseline or its regime declaration,
and it reads no M35 validation or confirmation cohort. It uses no `zb/planted-*` and no MQ row.
13 of its 42 records are also #1162/#1200 development records, such as `katsura-12@babybear` and
`eco-12@m31`. Those are rebuilt here by the same generators and have the same digests.

## Summary

- **Coverage.** There are 7 structured rows (Katsura-9 and -12, Eco-12, Cyclic-7, Noon-9,
  Chandrasekhar-H 11 and 12) at BabyBear, KoalaBear, Mersenne31 and Goldilocks, plus capability
  rows at BN254 and BLS12-381: 42 records and 350 attempts. Each record has three tasks
  (grevlex basis, lex basis, one point) at 1 and 14 workers. grobx ran in its default mode and
  its exact mode.
- **grobx runs on macOS/arm64.** The pinned driver builds from its locked source with
  `target-cpu=native`. Every completed basis agreed with Zeebra's under `reduced-basis-v1`:
  every grevlex digest on every row, and every lex digest wherever both systems finished. No
  digest disagreed.
- **The three 31-bit fields behave as one.** At BabyBear, KoalaBear and 2³¹ − 1, grobx's default
  is 2.3–8.7× faster than Zeebra's best one-worker grevlex time. This is #1162's 31-bit gap, and
  it is not specific to the Mersenne prime.
- **At Goldilocks this host reverses the sign.** Zeebra is 0.25–0.63× grobx's time on every row
  but Noon-9 (1.4×), and on lex 0.09–0.53×. On #1162's x86 bench host the same families at
  2⁶⁴ − 59 were 1.0–1.4×. Read this as a property of the arm64 build until the bench host
  repeats it. grobx's 64-bit kernel is tuned for x86-64-v3, and this host's route rankings are
  known not to transfer (FGLM-route ranking differed between Mac and bench host before).
- **Zeebra's lex and point tasks stop under default limits where grobx's lex completes.**
  Katsura-12 stops at every field (`OperatorStorageExceeded`, `OperatorBytesExceeded`), where
  grobx takes 4.7 s at the 31-bit fields and 117 s at Goldilocks. Noon-9 hits the 120 s deadline
  in Wiedemann; grobx's lex also hits the deadline there.
- **grobx's exact mode** finished only where its default took under 1 s. It took 0.8–4 s on
  Katsura-9 and Cyclic-7, 38–43 s on Noon-9, and 101 s on Chandrasekhar-H 11 at the 31-bit
  fields. It did not finish in 120 s on Katsura-12, Eco-12 or Chandrasekhar-H 12 at any field, or
  on Chandrasekhar-H 11 at Goldilocks. On every row it finished, Zeebra's exact grevlex basis is
  faster.
- **Capability rows.** At BN254 and BLS12-381, Zeebra completes the grevlex basis on all 7 rows
  (0.07–28 s at one worker, 0.02–6.9 s at 14). It completes the lex basis and point on 4 of the 7.
  The pinned grobx driver refuses each one with `invalid modulus`, which was observed rather than
  assumed: **completes / cannot run.**
- **Workers.** At the four AO fields, Zeebra's grevlex basis is 1.0–4.2× faster at 14 workers
  than at one: 4.2× on Katsura-12, 2.1× on Chandrasekhar-H 12 and 1.0× on Noon-9. At the pairing
  fields it gains up to 6.3× (Katsura-12). Lex gains less, because FGLM
  dominates it and gains about 1.1×. grobx ran at one worker only. The pinned driver refuses
  `workers != 1`, so the declared 16-worker grobx arm cannot run at this revision.

## 1. Method

- **Harness.** `m34_matrix` gains `--task gb|lex|point`:
  - `lex` converts the engine's grevlex basis by FGLM inside the remaining wall budget, and
    digests the result with order `lex`.
  - `point` adds the library's one-point search (`solve_from_lex_basis`, with a seeded RNG) and
    reports `point` (found / none / inconsistent) and the coordinates.
  - `grevlex_ns`, `fglm_ns` and `search_ns` split `call_ns`, so one `point` attempt also gives the
    lex time.
  - Coefficients and characteristics are read as decimal of any width, so the BN254 and
    BLS12-381 scalar fields are instantiated (`Bn254Fr`, `Bls12_381Fr`).
  - BabyBear, KoalaBear, Mersenne31 and Goldilocks were already instantiated (#1200, #1080).
- **Records.** `catalog.py` writes the panel as `corpus-instance-v1` records:
  - Katsura, Eco, Cyclic and Noon come from `m33_qualify --input-only`.
  - At the pairing fields, each generator's coefficients are lifted from its m31 and goldilocks
    records as symmetric residues. The two lifts are asserted equal, and they are for all four
    families: every coefficient is a small integer, including Noon's 10 and −11.
  - Chandrasekhar-H is reduced from its exact M34 input at every prime.
- **Arms.**
  - Zeebra: `f4` (shipping default) and `adaptive` for the grevlex basis, and `adaptive` for lex
    and point, each at 1 and 14 workers. "gb" below is the faster of `f4` and `adaptive`.
  - grobx: raw (its randomized default) for grevlex and lex, and certified (deterministic `rows`
    reduction plus its exact checker) for grevlex, at one worker. grobx has no point objective in
    the driver, so the point task has no grobx arm.
- **Correctness.** Each completed basis is digested as `reduced-basis-v1`: Zeebra's in the
  harness, grobx's by `m34_public_corpus.basis_digest` from its printed basis.

## 2. Band table (development mode, seconds, library call)

"Ratio" is Zeebra's one-worker time over grobx's default. Below 1, Zeebra is faster. "none" means
the search completed and proved there is no base-field point. "stopped" is a typed limit or the
120 s deadline.

| Record | gb 1w | gb 14w | grobx gb | grobx exact gb | gb ratio | lex 1w | lex 14w | grobx lex | lex ratio | point 1w | point 14w | Digests gb / lex |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `katsura-9@babybear` | 0.01 | 0.01 | 0.00 | 0.83 | 3.1 | 0.03 | 0.02 | 0.02 | 1.5 | 0.03 | 0.02 | agree / agree |
| `katsura-9@koalabear` | 0.01 | 0.01 | 0.00 | 0.84 | 3.3 | 0.03 | 0.02 | 0.02 | 1.7 | 0.03 | 0.02 | agree / agree |
| `katsura-9@m31` | 0.01 | 0.01 | 0.00 | 0.84 | 3.2 | 0.03 | 0.02 | 0.02 | 1.6 | 0.03 | 0.03 | agree / agree |
| `katsura-9@goldilocks` | 0.01 | 0.01 | 0.04 | 1.37 | 0.30 | 0.03 | 0.03 | 0.26 | 0.12 | 0.04 | 0.03 | agree / agree |
| `katsura-12@babybear` | 2.84 | 0.68 | 0.45 | stopped | 6.3 | stopped | stopped | 4.73 | – | stopped | stopped | agree / – |
| `katsura-12@koalabear` | 2.84 | 0.68 | 0.44 | stopped | 6.4 | stopped | stopped | 4.74 | – | stopped | stopped | agree / – |
| `katsura-12@m31` | 2.83 | 0.70 | 0.44 | stopped | 6.4 | stopped | stopped | 4.74 | – | stopped | stopped | agree / – |
| `katsura-12@goldilocks` | 2.91 | 0.73 | 11.77 | stopped | 0.25 | stopped | stopped | 117.27 | – | stopped | stopped | agree / – |
| `eco-12@babybear` | 1.34 | 0.95 | 0.22 | stopped | 6.2 | 1.91 | 1.52 | 0.78 | 2.5 | 1.92 | 1.54 | agree / agree |
| `eco-12@koalabear` | 1.32 | 0.96 | 0.22 | stopped | 6.1 | 1.89 | 1.54 | 0.78 | 2.4 | 1.91 | 1.56 | agree / agree |
| `eco-12@m31` | 1.32 | 0.95 | 0.22 | stopped | 6.1 | 1.94 | 1.57 | 0.78 | 2.5 | 1.97 | 1.60 | agree / agree |
| `eco-12@goldilocks` | 1.39 | 1.00 | 4.09 | stopped | 0.34 | 2.07 | 1.68 | 16.06 | 0.13 | 2.11 | 1.72 | agree / agree |
| `cyclic-7@babybear` | 0.14 | 0.07 | 0.02 | 1.52 | 8.4 | 0.27 | 0.19 | 0.05 | 5.8 | 0.27 | 0.20 | agree / agree |
| `cyclic-7@koalabear` | 0.14 | 0.07 | 0.02 | 1.52 | 8.7 | 0.27 | 0.19 | 0.05 | 5.9 | 0.27 | 0.19 | agree / agree |
| `cyclic-7@m31` | 0.13 | 0.07 | 0.02 | 1.52 | 7.6 | 0.29 | 0.23 | 0.05 | 6.4 | 0.29 | 0.23 | agree / agree |
| `cyclic-7@goldilocks` | 0.16 | 0.07 | 0.25 | 3.93 | 0.63 | 0.34 | 0.25 | 0.65 | 0.53 | 0.34 none | 0.25 none | agree / agree |
| `noon-9@babybear` | 0.77 | 0.75 | 0.33 | 38.01 | 2.4 | stopped | stopped | stopped | – | stopped | stopped | agree / – |
| `noon-9@koalabear` | 0.77 | 0.75 | 0.33 | 38.18 | 2.4 | stopped | stopped | stopped | – | stopped | stopped | agree / – |
| `noon-9@m31` | 0.77 | 0.76 | 0.34 | 38.37 | 2.3 | stopped | stopped | stopped | – | stopped | stopped | agree / – |
| `noon-9@goldilocks` | 0.80 | 0.77 | 0.57 | 42.99 | 1.4 | stopped | stopped | stopped | – | stopped | stopped | agree / – |
| `gen-chandrasekhar-h-11@babybear` | 0.79 | 0.44 | 0.25 | 101.42 | 3.1 | 4.50 | 4.14 | 2.71 | 1.7 | 4.55 none | 4.19 none | agree / agree |
| `gen-chandrasekhar-h-11@koalabear` | 0.79 | 0.44 | 0.25 | 101.28 | 3.1 | 4.50 | 4.19 | 2.71 | 1.7 | 4.56 none | 4.24 none | agree / agree |
| `gen-chandrasekhar-h-11@m31` | 0.82 | 0.44 | 0.26 | 101.23 | 3.2 | 4.67 | 4.31 | 2.72 | 1.7 | 4.75 none | 4.40 none | agree / agree |
| `gen-chandrasekhar-h-11@goldilocks` | 0.84 | 0.45 | 2.65 | stopped | 0.32 | 5.07 | 4.69 | 56.76 | 0.09 | 5.16 none | 4.78 none | agree / agree |
| `gen-chandrasekhar-h-12@babybear` | 3.95 | 1.90 | 1.28 | stopped | 3.1 | 28.47 | 26.47 | 21.17 | 1.3 | 28.55 none | 26.55 none | agree / agree |
| `gen-chandrasekhar-h-12@koalabear` | 3.89 | 1.90 | 1.28 | stopped | 3.0 | 28.34 | 26.43 | 21.25 | 1.3 | 28.43 none | 26.52 none | agree / agree |
| `gen-chandrasekhar-h-12@m31` | 4.02 | 1.96 | 1.29 | stopped | 3.1 | 29.73 | 27.86 | 21.45 | 1.4 | 29.91 none | 28.05 none | agree / agree |
| `gen-chandrasekhar-h-12@goldilocks` | 4.14 | 2.00 | 13.83 | stopped | 0.30 | 32.66 | 30.42 | stopped | – | 32.86 | 30.64 | agree / – |

Full output: `summarize.py probe-dev.jsonl`.

**Bands.** At one worker, Zeebra's grevlex basis is in the 1–300 s band on Katsura-12, Eco-12
and Chandrasekhar-H 12 at all four fields: 12 of 28 rows. Katsura-9, Cyclic-7, Noon-9 and
Chandrasekhar-H 11 are under 1 s. Item 2's AO rows were meant to fill the band, which is why the
issue asks for them at 1–300 s.

**Why the lex rows stop.** On Katsura-12, Zeebra's FGLM crosses its default operator budgets:
20 M stored entries at the 31-bit fields and Goldilocks, and 320 MB of operator bytes at the
pairing fields. On Noon-9 at every field, and on Chandrasekhar-H 12 at the pairing fields, it is
still in the Wiedemann stage at the 120 s deadline. These are default-limit and deadline stops,
not wrong answers. Raising a limit would not
count as an improvement (M35 plan §8.3).

## 3. Capability rows: BN254 and BLS12-381

| Record | Zeebra gb 1w | gb 14w | lex 1w | point 1w | grobx |
|---|---:|---:|---:|---:|---|
| `katsura-9@bn254` / `@bls12-381` | 0.07 / 0.07 | 0.02 / 0.02 | 0.36 / 0.36 | 0.74 / 0.77 | cannot run / cannot run |
| `katsura-12@bn254` / `@bls12-381` | 26.39 / 25.97 | 4.20 / 4.15 | stopped / stopped | stopped / stopped | cannot run / cannot run |
| `eco-12@bn254` / `@bls12-381` | 11.14 / 10.87 | 6.86 / 6.78 | 18.85 / 18.67 | 20.75 / 20.75 | cannot run / cannot run |
| `cyclic-7@bn254` / `@bls12-381` | 1.80 / 1.79 | 0.27 / 0.27 | 4.11 / 4.12 | 4.36 none / 4.40 none | cannot run / cannot run |
| `noon-9@bn254` / `@bls12-381` | 1.28 / 1.28 | 1.08 / 1.08 | stopped / stopped | stopped / stopped | cannot run / cannot run |
| `gen-chandrasekhar-h-11@bn254` / `@bls12-381` | 5.36 / 5.30 | 1.40 / 1.39 | 57.32 / 57.77 | 61.52 none / 62.35 none | cannot run / cannot run |
| `gen-chandrasekhar-h-12@bn254` / `@bls12-381` | 28.26 / 28.04 | 6.33 / 6.30 | stopped / stopped | stopped / stopped | cannot run / cannot run |

"cannot run" is the pinned driver's `invalid modulus`: it reads the modulus as `u64`, and grobx
supports primes below 2⁶⁴. At one worker, Zeebra's 256-bit grevlex basis costs 6–9× its
Goldilocks time on Katsura-12, Eco-12 and Chandrasekhar-H, and 1.6× on Noon-9.

## 4. Declared panel and priced manifest

[`panel.json`](../../research/1189-ao-field-panel/panel.json) declares the following:

- six fields, two of them capability-only;
- five families and seven rows;
- three tasks;
- the arms, with 1 and 16 workers;
- the 300 s envelope.

It also records what it leaves out and why:

- Eco-13 and Chandrasekhar-H 13, for time on this host;
- Cyclic-8, which is positive-dimensional;
- the MQ rows, which cannot be generated above 2⁶³ and share a lineage with M35's confirmation
  rows.

[`catalog-digests.json`](../../research/1189-ao-field-panel/catalog-digests.json) has every
record's `normalized_input_digest` and the catalog's SHA-256.

The manifest is priced from these development times by `summarize.py probe-dev.jsonl --price
panel.json`:

- 9 repetitions under 60 s and 3 above;
- 1 repetition for each capability attempt;
- a stopped or timed-out attempt costs the 300 s cap;
- 1.9 s of harness time per attempt.

| Group | Attempts | Solve (h) | Harness (h) | Total (h) |
|---|---:|---:|---:|---:|
| Zeebra gb (f4, adaptive; 1 and 14 workers) | 960 | 3.08 | 0.51 | 3.58 |
| Zeebra lex + point (adaptive; 1 and 14 workers) | 408 | 4.71 | 0.22 | 4.93 |
| grobx default gb | 252 | 0.10 | 0.13 | 0.24 |
| grobx default lex | 216 | 1.75 | 0.11 | 1.87 |
| grobx exact gb | 156 | 3.93 | 0.08 | 4.01 |
| capability rows (Zeebra only) | 84 | 2.25 | 0.04 | 2.30 |
| **total** | | | | **16.92** |

12.6 h of the 16.9 h is attempts that stopped, each priced at the 300 s cap: mostly grobx exact
deadlines and Zeebra lex stops. A cheaper plan runs a stopped cell once, as a frontier cell, and
runs `f4` at one worker only. It costs about 8.8 h, more than the 6 h M35-A was budgeted (plan
§12.1), so the bench-host read should be split by task.

## 5. Not done here

- **Item 2** (AO permutation generators) waits on the owner decision on #1189: textbook,
  published round-reduced models only, or drop item 2 in favour of item 1 alone.
- **The deciding read.** This needs the bench host, a CCD reservation, the 300 s envelope,
  16 workers and the fat-LTO profile. The Goldilocks sign reversal especially needs the bench
  host before it is quoted.
- **grobx at 16 workers.** This needs a driver revision that admits `workers > 1`.
- **grobx one-point.** The driver has no point objective.
