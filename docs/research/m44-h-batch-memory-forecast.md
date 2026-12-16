# M44 H: forecasting batch memory and recording live heap by phase (#2153)

**Verdict:** reference — the advisory forecast prices conventional F4 construction within 1.02–1.26× of measured live heap and whole batch peaks at 0.63–0.97×, an underestimate from unpriced extraction and pair-update structures; no default changes, P620 calibration pending (#2133)

**Measured at:** `56480f35`, 2026-12-15: the fixtures in `tests/memory_forecast.rs` and
`examples/batch_memory_forecast`, one worker unless stated, on the bench host while a
publication job held it (unpinned, unreserved): development figures, not scored ones.

**Scope.** Laptop evidence for #2153, part of M44 package H ([plan](../MILESTONE-FOUR-HOUR-BARRIER.md#h--memory)).
Everything here is advisory and opt-in: no default changes, no solving path reads a forecast,
and no figure here is a scored timing or a P620 peak.

## 1. What was built

`grobner::memory_forecast` ([guide](../guide/f4.md#forecasting-a-batchs-memory-advisory-2153)):

- **`BatchShape` → `MemoryForecast`.** Payload bytes by component (built entries, fill-in, row
  headers, column metadata, worker scratch, extracted rows, retained live bytes, retained
  capacity) and by phase (construction, elimination, extraction). Components live in the same
  phase are summed. Entry width follows the index and coefficient widths with alignment. Checked
  arithmetic: an overflow is `ForecastOverflow` naming the component.
- **`verdict(limit)`**, inclusive, and **`spill_candidates()`**: what is live at the peak phase
  and untouched by it. Nothing spills.
- **`PhaseRecorder`**, an observer on conventional F4 (two windows a batch) and the signature
  engine (one window a round), fed by a caller's `LiveHeap`, normally a counting global
  allocator. Each window keeps live bytes at start, peak and end, the resident size at its end,
  and the matrix shape. Three quantities, kept apart: the forecast (an estimate), the live heap
  (what the allocator handed out), and RSS (what the kernel charged).

What already existed and was reused: `examples/support/tracking_allocator.rs` (two methods added),
`BatchObserver` and `SignatureBatchObserver` (no engine edits), the per-row and per-column costs
of `resource_policy.rs`, and `util::resident_bytes`.

## 2. Reconciling with #1759

#1759 and #2103 fit resident size to charged live bytes and found ratios up to 9.36× on
confirmation rows, with 12 of 144 guard observations above even that, and concluded: keep
resident monitoring. This note agrees and does not replace it. A forecast prices payload; the
gap to RSS is allocator slack, freed-but-retained pages, the basis's two copies and structures the
shape does not describe. `PhaseRecorder` measures the first gap (forecast against live heap) per
window; the second (live heap against RSS) is what #1759's ratios describe, and the recorder's
`resident_at_end` lets a P620 run report both from one process.

## 3. Laptop calibration

A counting global allocator (`examples/support/tracking_allocator.rs`) measured each window;
the forecast was taken from the window's shape. A forecast/measured ratio above 1 overestimates.

**Fixtures** (`tests/memory_forecast.rs`, asserted bands in brackets). The matrix is a
deterministic 300 × 600 sparse matrix at 6% density over 2³¹ − 1, 10,742 entries.

| Fixture | Forecast | Measured | Ratio [band] |
|---|---:|---:|---:|
| Sparse construction: entries, row headers, column metadata | 193,472 B | 179,072 B | 1.08 [1.00, 1.25] |
| Sparse elimination growth: fill to 108,952 entries with doubling slack, one scratch row | 3,319,392 B | 2,991,280 B | 1.11 [1.00, 1.50] |
| Dense construction (`DenseRows`): cells and row headers | 1,461,600 B | 1,447,200 B | 1.01 [0.95, 1.10] |
| Dense-backend elimination growth: fill and one dense working copy as scratch | 3,011,360 B | 3,194,080 B | 0.94 [0.85, 1.15] |
| Katsura-6 conventional F4, every construction window over 16 KiB | | | 1.07–1.28 [0.80, 1.50] |

**Retained capacity is real.** Without the slack term the sparse elimination forecast was 0.53×.
After elimination the rows held capacity for 196,139 entries against 108,730 stored, 1.80×:
rows grown by pushing keep their doubling. `with_doubling_slack` prices that bound (2×); the
dense backend writes rows back at their exact length and needs no slack.

**Conventional F4, per batch** (`examples/batch_memory_forecast`, release, windows over 64 KiB):

| System, workers | Construction windows: n, forecast/measured min–median–max | Whole batch peak: n, min–median–max | Process VmHWM |
|---|---|---|---:|
| Katsura-7, 1 | 5, 1.06–1.08–1.13 | 5, 0.87–0.91–0.93 | 5 MiB |
| Katsura-8, 1 | 6, 1.04–1.09–1.15 | 7, 0.73–0.85–0.93 | 6 MiB |
| Katsura-8, 4 | 6, 1.04–1.09–1.15 | 7, 0.76–0.86–0.94 | 6 MiB |
| Cyclic-6, 1 | 5, 1.03–1.05–1.10 | 8, 0.82–0.96–0.97 | 5 MiB |
| Eco-9, 1 | 11, 1.02–1.07–1.26 | 12, 0.63–0.90–0.96 | 7 MiB |
| Eco-9, 4 | 11, 1.02–1.07–1.26 | 12, 0.66–0.91–0.97 | 7 MiB |

A whole batch peak is forecast as the live bytes when the batch opened plus the forecast's
peak growth, with fill from the run's per-degree peak entries where the degree had one batch.
It is measured as the higher peak of the batch's two windows.

- **Construction is priced well.** The per-row and per-column costs from `resource_policy.rs`,
  at the system's real monomial size, overestimate by 2–26%.
- **The elimination window is not.** Its forecast (fill plus scratch) is 0.01–0.35× of its
  measured growth. The window also covers extraction, the pair update and the basis insert,
  which the shape does not describe, and on these systems the reported fill is near zero. The
  window's growth is small beside construction, so the whole-batch forecast is low by 3–37%.
  The P620 rows should say whether that gap scales with the batch or with the basis.
- **RSS is a different quantity.** These systems peak at 5–7 MiB resident, mostly the binary;
  nothing here bears on #1759's resident-to-live ratios at 10–200 GiB.

## 4. Calibration template for the P620 (#2133)

One row per batch window that reaches the run's peak, read with `PhaseRecorder` (or, on the
signature route, `--stages`' per-round rows) and the process's `VmHWM`. The forecast columns come
from the window's shape; fill from the batch's peak live entries; workers and retained bytes from
the run. Empty cells are for the bench host.

| Case | Route, workers | Batch, degree | Rows | Columns | Density | Entry B (index + coefficient) | Forecast entries + fill GiB | Forecast scratch GiB | Retained live GiB (measured at window start) | Forecast peak GiB | Live heap peak GiB | Process VmHWM GiB | Forecast / live | RSS / live |
|---|---|---|---:|---:|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `mq-full-16-s0@m31` (dense MQ-16) | | | | | | 8 + 8 | | | | | | 174.9 (M43, process) | | |
| `mq-full-16-s0@goldilocks` | | | | | | 8 + 8 | | | | | | 184.0 (M43, process) | | |
| `poseidon2-rf2-rp4-s0@goldilocks` | conventional | largest: 243,285 rows (M43) | 243,285 | | | 8 + 8 | | | | | | 53.4 at the stop (M43, sampled) | | |
| `bilinear-9x9-s1@babybear` | signature, 32 | batch 10, degree 10 (M43) | | | | | | | | | | 104.8 at the stop (M43, sampled, flagged) | | |

The M43 figures in the VmHWM column are quoted from [m43-f-frontier.md](m43-f-frontier.md) §2
and are not reads at this commit. For dense MQ-16 the plan asks for library and process peaks
separately: M43 measured 150.4 GiB inside the call and 174.9 GiB for the process.

## 5. What this does not do

No disk I/O; spill candidates are named only. No engine change, no default change, no stop on a
forecast. The signature engine's window covers a whole round, so its construction and
elimination are not separated, and its shape is recorded at default widths. The recorder's
counter is process-wide: run one computation per process.
