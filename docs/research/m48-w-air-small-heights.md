# Where the small AIR chain calls spend their time, against msolve (#2629)

**Verdict:** reference; nothing is built in this PR. On AIR chain heights 1 and 2, Zeebra's batches and finishing already take less time than msolve's whole F4 clock: 171 ms against 200 ms at height 1 and 710 ms against 1,090 ms at height 2, both at 8 workers. What puts the call behind msolve's clock is the work before the first batch. That is 35% of the call at height 1, made of conventional setup (56 ms) and the adaptive dispatcher's feature scan (37 ms). msolve does the matching work outside its F4 clock, in a 560–620 ms parse and setup. Removing setup would return 1.27× at height 1 with 8 workers and 1.66× with one worker, the only fixed cost that clears 1.2×. #2522 builds that change (basis terms kept as sparse keys). Removing the dispatcher's scan entirely would return 1.16×, under the bar, so it goes to a follow-up issue (#2642). Team start, term maps and output are each under 6% of the call.
**Measured at:** `d9fdab76aff470810d9427180896659599e1291e` (main). `m34_matrix` built `--release --locked -j24` from a `git archive` of that commit into an empty target directory, `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0` (SHA-256 `a59135f05a4660fa…`). msolve 0.12.0 ran through the pinned `comparand_arm` (`7256d4c490605582…`, commit `559a2b7f`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX), 2026-12-30. `tools/bench-job` dev job `c6e3fa4c9e14`, unattended, CPUs 8-23, beside other sessions. Arms were interleaved for 9 repetitions. The session verdict flagged 35 of 108 attempts for clock drift and called the session void as a timing session; those 35 are left out below. Every wall figure here is a development figure, used for attribution and not for standing.
**Records:** [`research/2629-air-small-heights/`](../../research/2629-air-small-heights/README.md) (`split.jsonl.gz`, the job manifest, `split.py`, `split_manifest.py`).
**Issues:** #2629 (M48 package W, `docs/MILESTONE-PRODUCT-RATE.md` §3), #2522 (the build this points at), #2642 (the dispatcher's scan).

## 1. What was split

Three arms ran on Poseidon2 AIR chain heights 1 and 2 over BabyBear, at 1 and 8 workers:

- **plain:** `m34_matrix --task gb --engine adaptive`. Its `call_ns` brackets the library call and is the timing.
- **staged:** the same binary with `--stages`. It adds conventional F4's stage clocks and the remainder clocks and pays 0.2–0.6% for them (paired staged ÷ plain, 1.002–1.006). Its numbers attribute the call; they are not the timing.
- **msolve:** msolve 0.12.0 with `-v 1`, through `comparand_arm`, which records the log's TIMINGS block at 10 ms resolution.

Zeebra's call splits into four parts:

- **dispatch:** call minus F4's total clock. Everything before `f4_run` starts its clock, which on this route is the adaptive dispatcher's `signature_route` feature scan over the input.
- **setup:** the remainder clock `setup_ns`, all work before the first batch. That covers making the generators monic, writing `MonicBasis`, the support-key sort (shown in brackets), and the support and sparse-key indexes.
- **batches:** total minus setup minus finishing.
- **finishing:** interreduction plus the remainder's `other_ns`.

The digest of the output runs after the call (`post_call_ns`, 3–9 ms) and is outside all four.

## 2. The split

Medians of the clean attempts, in ms. "Before the first batch" is (dispatch + setup) ÷ call.

| Row | Workers | plain call | dispatch | setup (sort) | batches | finishing | before the first batch | finishing share | n staged |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| height 1 | 1 | 359.6 | 37.6 | 142.6 (57.1) | 168.5 | 11.3 | 50% | 3% | 5 |
| height 1 | 8 | 264.2 | 36.5 | 55.5 (13.8) | 159.9 | 11.5 | 35% | 4% | 5 |
| height 2 | 1 | 1,468.1 | 134.1 | 602.1 (217.3) | 668.5 | 50.7 | 51% | 4% | 3 |
| height 2 | 8 | 1,049.2 | 135.0 | 206.1 (54.6) | 653.5 | 56.4 | 32% | 5% | 7 |

Inside the batches (ms):

| Row | Workers | symbolic | construction | elimination | extraction | pair update | basis update | interreduction |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| height 1 | 1 | 46.2 | 12.3 | 29.3 | 26.2 | 29.5 | 21.5 | 7.4 |
| height 1 | 8 | 45.9 | 12.4 | 20.8 | 26.6 | 29.2 | 21.6 | 7.4 |
| height 2 | 1 | 150.4 | 52.7 | 81.4 | 140.6 | 157.4 | 72.4 | 37.6 |
| height 2 | 8 | 152.1 | 53.0 | 63.1 | 141.2 | 157.4 | 72.2 | 42.0 |

msolve's wall, split as far as its log allows (ms). "Before F4" is computation time minus F4 overall. It holds msolve's parse of the input file and its own setup.

| Row | Workers | process wall | computation | F4 overall | before F4 | output | Zeebra plain call ÷ msolve F4 | n |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| height 1 | 1 | 784 | 760 | 200 | 560 | 0 | 1.798 | 7 |
| height 1 | 8 | 852 | 820 | 200 | 620 | 0 | 1.321 | 5 |
| height 2 | 1 | 3,385 | 3,320 | 1,160 | 2,160 | 0 | 1.266 | 6 |
| height 2 | 8 | 3,326 | 3,250 | 1,090 | 2,160 | 0 | 0.963 | 8 |

## 3. The fixed costs, and what removing each would return

"Returns" means call ÷ (call minus the cost), at the medians above. It is an upper bound: nothing removes a cost to zero.

| Cost | Where it is | Height 1, 1 worker | Height 1, 8 workers | Height 2, 8 workers |
|---|---|--:|--:|--:|
| Conventional setup | `setup_ns` | 142.6 ms, 1.66× | 55.5 ms, **1.27×** | 206.1 ms, 1.24× |
| (of which term maps: the support-key sort) | `setup_sort_ns` | 57.1 ms, 1.19× | 13.8 ms, 1.06× | 54.6 ms, 1.05× |
| Dispatcher feature scan | call − total | 37.6 ms, 1.12× | 36.5 ms, 1.16× | 135.0 ms, 1.15× |
| Finishing and output | interreduction + other | 11.3 ms, 1.03× | 11.5 ms, 1.05× | 56.4 ms, 1.06× |
| Team start | not separable | — | — | — |
| Setup and scan together | | 180.2 ms, 2.00× | 92.0 ms, 1.53× | 341.1 ms, 1.48× |

- **Setup** is the only cost that clears 1.2× at height 1. It writes every input term at full width several times (#1916's counts: five full-width passes over 130,243 input terms of 314 exponents at height 1, where the mean term has 2.57 nonzero exponents). #2522 is the build that removes those passes: the basis keeps sparse (variable, exponent) keys and writes a full-width monomial only where an element leaves the engine. #2629 does not build it a second time.
- **The dispatcher's scan** runs at the same cost at 1 and 8 workers, so it is serial. It grows 3.6× from height 1 to height 2, against 3.9× for terms × variables (260,455 × 612 against 130,243 × 314). That fits a full-width walk of every input monomial. `signature_route` walks each monomial's exponents three times (support, top degree, held variables). A single pass over the nonzero exponents would remove most of it. Even removing the scan entirely returns at most 1.16×, under the issue's bar, so it is filed as #2642 and not built here. The code is in `src/grobner/sigf4/dispatch.rs`, where #2627 is working now.
- **Team start** does not appear in any clock. No stage grows from 1 to 8 workers: batches go from 168.5 to 159.9 ms and the scan from 37.6 to 36.5 ms. Only 3 of the 49 batches at height 1 run on the team. Whatever the team's thread spawns cost is inside setup's 8-worker figure, which is still 2.6× faster than the 1-worker one.
- **Output** is small on both sides. Zeebra's finishing is 4–5% of the call and its digest runs after the call. msolve reports 0 ms of output time at 10 ms resolution.

## 4. Against msolve

The M48 ratio compares Zeebra's call with msolve's F4 clock. msolve's clock starts after its parse and setup, and those take 560–620 ms at height 1: three times its F4. Zeebra's call starts before its own setup. At height 1 with 8 workers, Zeebra's batches plus finishing (171 ms) are 0.86 of msolve's F4 clock. The 92 ms before the first batch is what turns that into 1.32. At height 2 the batches and finishing are 0.65 of msolve's F4, and the call is 0.96 even with setup and the scan inside it.

On the like-for-like clock, Zeebra's whole call against msolve's computation time, Zeebra takes 0.32 of msolve's time at height 1 and 0.32 at height 2, with 8 workers.

For the M48 Successful line (heights 1 and 2 at 8 workers not behind msolve), height 2 is there on this read and height 1 is 1.32 behind. If #2522 brings setup down by half or more and the dispatcher's scan by most of its 37 ms, height 1 reaches parity. Neither change alone does: setup at zero gives 208.7 ms against 200 ms.

## 5. Budget

The job's child wall was 0.22 P620 hours (108 attempts, process wall including the catalog load), out of package W's 8. (Corrected in #2522 from 0.14, which summed `main_ns` alone.)
