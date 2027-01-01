# #2751: a work and memory model for AIR chain heights 5 and above, checked at heights 5–8

**Verdict:** reference. Heights 5–8 fit any milestone budget on the P620, and the model says they add no new regime. So they belong in M49's **panel**, not its scored set. A model fitted on heights 1–4 was frozen before any taller height ran. It predicted the library call at heights 5–8 to within 1.6–5.9% (it runs slightly low, because the final interreduction grows as h^2.7), and every work count exactly: 48h + 1 batches, 26,267h − 1,240 columns and 994,050h² + 2,115h + 1 pair candidates. At height 8 (2,400 variables) the call takes 8.1 s at 8 workers and the computation adds 1.7 GB above its 14.7 GB of dense input. The binding cost is the harness, not the engine: `m34_matrix`'s catalog read is the whole measured peak at heights 1–4 (30.6 GB at height 4) and projects to 45–130 GB and 20–50 s per attempt at heights 5–8. That fits the P620's 503 GB one cell at a time, and #2773 is filed to remove it. Against grobx the ratio does not widen with height. Zeebra ÷ grobx's default at one worker goes 2.25, 2.00, 1.83, 1.76 at heights 5–8 (2.34–2.67 at heights 1–4), and at 8 workers 2.41, 2.29, 2.21, 2.08. grobx's plain F4 at 8 workers slows down at height 8 (6.8–8.9 s against 2.74 s at one worker, three runs), so that arm is unstable there.

**Status:** laptop stage, 2027-01-01: **development figures**. The counts are machine-independent. A pinned read at heights 5 and above stays on the bench host.

**Measured at:** Zeebra `b288d196` (tag `measured/2749-air-stage-attribution`, #2749's tree: 0.13.0's engine plus #2642). The probe (`research/2751-air-tall-chains/memprobe/`) was built against that checkout `--release` (thin LTO, 16 codegen units), rustc 1.95.0, SHA-256 `e948f2ecdd916687…`. grobx 0.202.2 at `4062aef6` through #1909's probe. Apple M4 Pro (48 GiB), macOS 15.7.3, unpinned.

**Records:** [`research/2751-air-tall-chains/`](../../research/2751-air-tall-chains/README.md), with heights 1–4's stage and harness runs in [`research/2749-air-stage-attribution/`](../../research/2749-air-stage-attribution/README.md).

**Issue:** #2751, M49 laptop track. Method after [`m48-n-9x9-projection.md`](m48-n-9x9-projection.md)'s model-then-probe. The stage split it fits is [`2749-air-stage-attribution.md`](2749-air-stage-attribution.md). Files #2773.

## 1. The taller chains

`tests/fixtures/air/export.rs --poseidon2 --chain-rows 8` writes eight chained permutations; its first four rows are the pinned trace, byte for byte. `air_chain DIR h` then lowers heights 5–8 (#2749's PR raised its row limit and added the heights). The inputs have 16 + 298h variables and generators and 130,243h terms. Their msolve-format digests are `3b9b1a91…`, `2925006a…`, `81a134fc…` and `ef0edecb…`, and every height's witness satisfies every generator.

Zeebra's call was read through a scratch probe rather than `m34_matrix`. The probe builds the system with `air_chain`'s own lowering, runs `f4_reported` under `GradedEngine::Adaptive` with `F4Options::recommended`, and polls the process's physical footprint every 2 ms. At heights 1–4 it reproduces `m34_matrix`'s counters exactly and its call time to within 4%. It also skips the catalog record, whose parse is what the harness's peak measures (§3).

## 2. Time and work: the model against the probes

**The model.** Each of #2749's stage clocks is fitted as a·h^b on heights 2–4 (height 1 is dominated by fixed costs), and the predicted call is their sum. The counts are exact polynomials in h on heights 1–4, with zero residual except scan steps (20 in 303 million). Input footprint is a quadratic in h, and the call's increment above it is a power law. `predictions.json` was written before any probe above height 4 ran.

| Height | Workers | Predicted call (s) | Probe (s) | Probe ÷ predicted | Batches, predicted = probe | Columns, predicted = probe | grobx plain (s) | grobx default (s) | Zeebra ÷ default |
|--:|--:|--:|--:|--:|--:|--:|--:|--:|--:|
| 4 | 8 | fit | 1.88 | | 193 | 103,828 | 0.39 | 0.72 | 2.60 |
| 5 | 1 | 3.27 | 3.39 | 1.037 | 241 | 130,095 | 0.74 | 1.51 | 2.25 |
| 5 | 8 | 2.85 | 2.91 | 1.022 | 241 | 130,095 | 0.70 | 1.21 | 2.41 |
| 6 | 1 | 4.74 | 4.82 | 1.016 | 289 | 156,362 | 1.22 | 2.41 | 2.00 |
| 6 | 8 | 4.17 | 4.24 | 1.017 | 289 | 156,362 | 1.17 | 1.85 | 2.29 |
| 7 | 1 | 6.51 | 6.63 | 1.019 | 337 | 182,629 | 1.86 | 3.62 | 1.83 |
| 7 | 8 | 5.77 | 5.98 | 1.036 | 337 | 182,629 | 1.78 | 2.70 | 2.21 |
| 8 | 1 | 8.59 | 9.10 | 1.059 | 385 | 208,896 | 2.74 | 5.18 | 1.76 |
| 8 | 8 | 7.66 | 8.05 | 1.051 | 385 | 208,896 | 8.67¹ | 3.87 | 2.08 |

¹ Three runs: 8.67, 8.88 and 6.80 s, against 2.74 s at one worker and 1.78 s at height 7 with 8 workers. grobx's default arm at the same cell is 3.87 s.

- **Every count the model names came out exact:** pair candidates 24,861,826 to 63,636,121, initial nonzeros 2,794,735 to 4,479,181, and the largest matrix 4,416 × (6,546h + 1). The work is as regular as the chain's construction suggests. Each row adds the same 298 variables, the same 48 batches and the same matrices.
- **The call runs 2–6% above the model, and the excess grows with h.** The stages with the largest exponents are the final interreduction (2.7) and the pair update (2.2), and a power law fitted on three points underestimates a stage that is still steepening. Both are on #2749's list (#2769 and #2750 rank 1). Once either is built, the exponents need refitting.
- **grobx's work is also linear in h** (rounds 48h + 1, pairs 1,199h − 14 on plain, exact at all eight heights, zero reductions 87h) and its time is also superlinear. Zeebra ÷ grobx's default falls with height: at one worker from 2.67 at height 2 to 1.76 at height 8. The comparison is not getting worse as the chain grows.

## 3. Memory

Physical footprint, median of the probe's runs (GB, except the increment):

| Height | Dense input (model / probe) | Call's increment above it, MB (model / probe) | Harness peak, `m34_matrix` (measured, or projected) |
|--:|--:|--:|--:|
| 1 | 0.30 | 32 | 2.5 |
| 2 | 1.14 | 98 | 9.8 |
| 3 | 2.47 | 260 | 15.0 |
| 4 | 4.22 | 418 | 30.6 |
| 5 | 6.45 / 6.41 | 596 / 649 | 45–50 |
| 6 | 9.15 / 8.80 | 826 / 905 | 62–72 |
| 7 | 12.31 / 11.73 | 1,088 / 1,283 | 81–99 |
| 8 | 15.94 / 14.69 | 1,381 / 1,672 | 102–130 |

- **The engine's own memory is small.** The increment grows as h^1.8 to 1.7 GB at height 8. The model underestimates it by 9–21%, which does not matter at this size.
- **The input is dense.** `MultivariatePolynomial<N>` holds every term at 4N bytes, so the input grows as h² to 14.7 GB at height 8. That is where a library caller pays, and it is the same representation `m34_matrix` builds.
- **The harness's peak is its catalog read.** A `--route-only` run reaches the same peak as a full one at heights 1–4 (#2749's records). M48's "28.26 GiB at height 4" is therefore this number, not F4's. The projection range is a quadratic fit (high) and a power law (low). The parse also sets each attempt's wall: 0.9, 3.3, 6.7 and 12.5 s at heights 1–4 for calls of 0.15–2.1 s, projecting to about 20–50 s at heights 5–8.

## 4. Budget and placement

The P620 read the AIR chain 1.35 times slower than this laptop at height 4 with 8 workers (M48 §4: 2.51 s against 1.88 s). On that factor, one Zeebra attempt at height 8 is about 11 s of call inside about 75 s of process. Three pairs a session across heights 5–8 at one worker count is about 0.15 P620 hours, and nine pairs about 0.45, against M48's total of 12.95. Time does not decide this.

- **Memory decides how cells run.** Until #2773, a tall cell needs 45–130 GB for the harness alone. The P620 can hold one such cell beside the other sessions, but not two.
- **Recommendation: heights 5–8 in M49's panel, at 8 workers, at three pairs a session, one cell at a time, with the scored set kept at heights 1–4.** The panel then shows whether the ratio to grobx keeps falling with height on the bench host. Scoring them would add no new regime to M49's AIR package: the same algorithm, the same stage growth laws and the same work per row. And a scored cell should not rest on grobx's plain arm, which is unstable at height 8.
- If M49's AIR builds (#2750 ranks 1–2, #2769) change the exponents, refit §2 from heights 1–4 before relying on any projection past height 8.

## 5. What this does not say

- Laptop figures, with one or two probe runs per taller cell. The stage exponents come from three heights of #2749's stage read.
- grobx was read through the probe, whose clock includes its parse of the input. Zeebra's call excludes input construction, as `m34_matrix`'s `call_ns` does.
- Heights above 8 were not generated. The model would extend, but a height-16 system has 4,784 variables, and its dense input alone is about 60 GB.
