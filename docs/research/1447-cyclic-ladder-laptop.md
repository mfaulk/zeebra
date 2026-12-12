# Cyclic-9 and Cyclic-10, laptop preparation (#1447)

**Verdict:** pending. The input and control checks passed. The reserved runs at GF(32003) remain open.

**Status:** laptop stage complete, 2026-12-08.

**Measured at:** Zeebra `4bedc156616ded74a25eb3c8c56d4bf7555a33b1`, Rust 1.99.1 release build with `research-sigf4-split,research-sigf4-usage`, M4 Pro macOS arm64. The binary was reused from #1446. Solver, driver and build sources were identical at the catalog checkout, `254a8dc599de33de3a3d3acc0f4e1aba6d1d4026`. [Recipe and records](../../research/1447-cyclic-ladder/README.md)

All six gamba fixtures for Cyclic-8 through Cyclic-10 at GF(32003) and Mersenne31 matched the generated affine equations up to variable names and generator order. The GF(32003) rows regenerated with the frozen #1442 identities. The fixture revision is `f18c2db3a288f20f63f752b44e0171cf1cb86163`.

## Cyclic-8 control

Conventional F4 and forced signature F4 each completed the exact GF(32003) reduced grevlex basis at 1 and 16 workers. All four runs returned 372 basis elements and digest `50b8f4c13efef2256fc490f4849564a59b319fde4633ff9f0c0e30e54653c115`. The counts below agreed between worker counts within each engine.

| Engine | Batches | Max matrix rows | Max matrix columns | Zero rows |
|---|---:|---:|---:|---:|
| Conventional F4 | 38 | 5,888 | 6,530 | 6,014 |
| Signature F4 | 37 | 10,327 | 11,081 | 635 |

## Reserved runs

The issue description predates the recorded Mersenne31 Cyclic-9 completion on conventional F4, which returned 1,344 basis elements with matching digests at 1 and 16 workers. That record predates this checkout and gives a useful second-field anchor. The primary campaign remains GF(32003) with both exact engines. [Prior Cyclic-9 completion](f4-live-budget.md#what-the-raise-costs)

The campaign's exponent-capacity check already covered 26 variables and exponents of 70,000. Keep the typed overflow stop in the outcome contract and record the actual maximum degree of each run. Check Cyclic-9 for positive dimension and Cyclic-10 for quotient dimension 34,940 over GF(32003). The Cyclic-9 record ends at the grevlex basis and dimension classification. [Capacity prerequisite](https://github.com/mfaulk/zeebra/issues/1442), [overflow follow-up](https://github.com/mfaulk/zeebra/issues/1505)
