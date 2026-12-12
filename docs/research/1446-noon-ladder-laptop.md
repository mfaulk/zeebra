# Noonburg scaling to 12 variables, laptop preparation (#1446)

**Verdict:** pending. The larger-rung admission and counter reads are still open.

**Status:** laptop stage complete, 2026-12-08.

**Measured at:** Zeebra `4bedc156616ded74a25eb3c8c56d4bf7555a33b1`, M4 Pro macOS arm64, Rust 1.99.1 release build with `research-sigf4-split,research-sigf4-usage`. grobx 0.202.1 `0ac297af` supplies the independent exact-basis check. The [artifact directory](../../research/1446-noon-ladder/README.md) has the commands and raw replies.

The inputs use the original Noonburg equations over 2⁶⁴ − 353. Noon-9 matched the archived #1416 identity and Noon-10 through Noon-12 matched the frozen #1442 campaign. The Noon-9 and Noon-10 dry runs each use one worker and the exact signature route. Their basis digests agree with both the retained #1416 values and exact grobx. The grobx report stays on the signature engine for Noon-9 and hands over to plain F4 after one round on Noon-10, as in #1416.

The reducer index from #1434 was enabled by default in this build. The usage counter `reducer_scanned` includes linear-scan entries and index visits. The #1416 measurements of 1,077 and 3,117 masks per lookup predate the index. Use the entries examined by the current search and the per-lookup average when comparing later rungs. The split and usage features add instrumentation overhead, so this study publishes work counts.

## Counter growth

From Noon-9 to Noon-10, peak matrix rows grew 4.76×, entries examined by the reducer search grew 6.57×, and pair-creation mask tests grew 11.42×. The highest symbolic batch degree rose from 19 to 21.

| Row | Normalized input digest | Basis digest (m33) |
|---|---|---|
| noon-9@wide64 | `be88961eb5eb02c4bd894ed2241703cb7e8b942362ca286c8349dc31e67f3e16` | `23ca8da44f96ba6b6c79986b3abf2e5c0b118a8e5ad2fa9525ecc52e1bc3cb09` |
| noon-10@wide64 | `67f4f6dac90e465ca86060d6fbbfaa03ad39356d1cd9ea47b073ac8f369512d1` | `aecd32af806c4ca4203c187c0b80080e92ee3160d49f7c2808a26d13844ce6ed` |
| noon-11@wide64 | `3b552f92da3837b5cab1cb1894960221f0fdedb8d670542ace62004631e2f64d` | — |
| noon-12@wide64 | `e7ff73896de12746450ce335c4be449efd5c0be7feffaca4e17b64699df7b33b` | — |

| Counter | Noon-9 | Noon-10 | Growth |
|---|---:|---:|---:|
| Reducer lookups | 533,195 | 2,237,515 | 4.20× |
| Reducer search entries examined | 52,480,220 | 345,009,148 | 6.57× |
| Search entries per lookup | 98.4 | 154.2 | 1.57× |
| Symbolic searches | 514,238 | 2,180,553 | 4.24× |
| Terms multiplied and interned | 11,921,953 | 76,987,541 | 6.46× |
| Rewriter calls | 11,039 | 29,945 | 2.71× |
| Pairs created | 6,974,796 | 53,477,656 | 7.67× |
| Pair-creation criterion mask tests | 238,590,231 | 2,724,900,851 | 11.42× |
| Target rows | 4,419 | 11,966 | 2.71× |
| Reducer rows | 370,582 | 1,713,310 | 4.62× |
| Zero reductions | 683 | 1,623 | 2.38× |
| Highest batch degree | 19 | 21 | 1.11× |
| Peak batch rows | 110,547 | 526,074 | 4.76× |
| Peak batch columns | 123,343 | 563,373 | 4.57× |
| Peak batch entries | 3,004,191 | 19,226,868 | 6.40× |
| Batch elimination products | 17,448,049 | 128,471,069 | 7.36× |
| Final interreduction entries | 2,788,029 | 17,387,272 | 6.24× |
| Final interreduction products | 5,858,777 | 57,053,870 | 9.74× |

## Workstation follow-up

Use the #1442 manifest's discovery tier for Noon-11 and selected tier for Noon-12, after the first rung confirms the intended growth. The original issue requires explicit row, column, and live budgets as well as the outer process cap. Keep the default refusal as a separate observation. A reserved Noon-11 completion and a Noon-12 completion or typed stop with its binding stage and limit are still needed. Then append the two rungs to the growth table and confirm the largest completed rung over Mersenne31. [Issue #1446](https://github.com/mfaulk/zeebra/issues/1446)

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
