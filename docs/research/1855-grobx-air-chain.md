# The coupled AIR chain: grobx solves it in under a second, and Zeebra's default route is the wrong engine (#1855, #1895)

**Verdict:** reference: Zeebra's dispatcher sends both AIR chain rows to the signature engine, which does not finish; conventional F4, a route Zeebra already has, returns a verified point on `poseidon2-air-chain-1@babybear` in 8.6 s and on `-2` in 37.8 s. The opt-in rule `SignatureTuning::sparse_cubic` (#1878) picks that route from two workers and not at one. grobx's basis is still 17 and 38 times faster than conventional F4's. The 128-variable limit that hid all of this was the grobx adapter's own and is lifted.

**Status:** development reads, one attempt per cell, 2026-12-12. No default changed here. Since #1895 the rule is on by default from one worker and both rows start on conventional F4: [`1878-poseidon2-koalabear-dispatch.md`](1878-poseidon2-koalabear-dispatch.md) §8.

**Measured at:** `28f72318` (`main` `5f5df7e0` plus the change to `tools/external/grobx-driver`),
both binaries built `--release --locked`. grobx 0.202.1 at `0ac297af`. Bench host, `taskset` on
CPUs 40-55 (cores outside the standing reservation), beside other sessions' work: no reservation
and no contamination record. Records, binary hashes and commands:
[`research/1855-grobx-air-chain/`](../../research/1855-grobx-air-chain/README.md).

## 1. The limit

`grobx-driver` refused chain 1 in 3 s with `invalid ordered variables` (M42 package A,
[`m42-a-z0.md`](m42-a-z0.md) §3.2). The check was `variables.len() > 128` in the adapter's own
input validation, there since the adapter was added. grobx's source at the pinned commit states
no variable bound that a search for one finds, and a 314-variable system goes through it in both
orders (the adapter's test). The bound is removed.

## 2. The rows

| Row | Variables and equations | Degree 3 | Linear | Terms |
|---|--:|--:|--:|--:|
| `poseidon2-air-chain-1@babybear` | 314 | 282 | 32 | 130,243 |
| `poseidon2-air-chain-2@babybear` | 612 | 564 | 48 | 260,455 |

Both at 2³¹ − 2²⁷ + 1. Task `T-PT1`, the discovery tier's limits (1,740 s, 64 GiB), 16 workers.
Each ideal is one point.

## 3. To a verified point

| Row | Arm | Outcome | Basis | Solve stage | Peak RSS |
|---|---|---|--:|--:|--:|
| chain 1 | grobx, lex with exact reduction | verified point | 0.118 s | 0.295 s | 0.75 GiB |
| chain 1 | Zeebra, dispatcher (the default) | timeout, stopped by the driver at 1,771 s | – | – | 55.0 GiB |
| chain 1 | Zeebra, conventional F4 forced | verified point | 2.01 s | 4.83 s | 2.36 GiB |
| chain 2 | grobx, lex with exact reduction | verified point | 0.350 s | 0.81 s | 2.67 GiB |
| chain 2 | Zeebra, conventional F4 forced | verified point | 13.14 s | 23.85 s | 8.77 GiB |

"Solve stage" is the arm's whole process as the pipeline clocks it: for Zeebra it holds the
basis, the conversion, the point search and the harness's own parsing. The pipeline's totals,
with input construction and the check against the original equations, are 3.9 s (grobx) and 8.6 s
(Zeebra on F4) on chain 1, and 17.2 s and 37.8 s on chain 2. Every accepted point passed the
check and its mutations were rejected.

Chain 2 on the dispatcher was not reread here. Package A read it at Z0 `610eb940`, at 16
workers: timeout at the selected tier's 4 hours, peak 135.1 GiB (`m42-a-z0.md`, the
selected-tier table). Its chain 1 read (1,774 s, 57.5 GiB, 32 workers) agrees with this one, so
nothing merged since has moved the default route.

## 4. The route

`m34_matrix --task gb`, call seconds. A dash is an attempt that did not finish.

| Row | Workers | Dispatcher | Dispatcher with `--sparse-cubic` | Conventional F4 forced |
|---|--:|--:|--:|--:|
| chain 1 | 1 | not read | – (`Signature`; stopped at 181.8 s under a 60 s wall) | 2.05 |
| chain 1 | 8 | not read | 2.06 (`Shipping(SparseCubic)`) | 1.94 |
| chain 1 | 16 | – (`Signature`; stopped at 143.8 s under a 60 s wall, in degree 5) | 2.11 (`Shipping(SparseCubic)`) | 2.10 |
| chain 2 | 1 | not read | not read | 15.79 |
| chain 2 | 16 | not read | 12.49 (`Shipping(SparseCubic)`) | 13.75 |

- **The gap is the route, not the engine.** Conventional F4 finishes chain 1 in 2 s at every
  count read; the signature engine had reached degree 5 after four batches when it was stopped.
- **`sparse_cubic` already names this shape.** Both rows pass its test, and with the switch on
  the dispatcher returns conventional F4's basis (equal digests). Chain 2 was not used to choose
  anything, so it is a held-out row for the rule.
- **Its worker clause is wrong for this family.** The rule starts at two workers, because on
  Poseidon2 at KoalaBear the signature engine was 1.6 times faster at one
  ([`1878-poseidon2-koalabear-dispatch.md`](1878-poseidon2-koalabear-dispatch.md)). Here
  conventional F4 at one worker is at least 88 times faster than the signature attempt. A rule
  that covers both needs a second feature; none was fitted.
- **Conventional F4 does not scale on these rows**: 2.05 s at one worker and 2.10 s at sixteen on
  chain 1, 15.8 s and 13.8 s on chain 2.
- **The signature attempts overran their walls** by 84 s and 122 s. That is #1870 on the
  signature route, which is what #1841 asked about.

## 5. Why grobx is fast, as far as this read goes

- Constant propagation alone solves chain 1: substituting known values and taking each equation
  left in one variable fixes all 314 variables in three passes (a scratch script, not committed).
  The first two passes fix 32 variables and the third the other 282.
- Zeebra's existing linear-generator substitution (`linear_generator_count --substitute`, #1431)
  stalls after nine passes with 152 cubics left. Conventional F4 on that system takes 0.82 s
  against 2.10 s unsubstituted, with the same basis digest.
- What grobx itself does was not read; its report is in the driver's reply and the pipeline
  record keeps only stage times.

## 6. What this does not say

- One attempt per cell, unpinned, beside other work. The ratios to grobx (17 and 38 on the basis)
  are development figures.
- Nothing about other sparse cubic families, the guard rows, or a default. #1878 lists the reads
  its rule still owes.

## 7. Installing the adapter change

The installed driver (`~/.local/opt/zeebra-ext/bin/grobx-driver`) keeps the limit until
`tools/external/provision-grobx.sh` is run again. That changes its SHA-256, which committed
manifests name, so it was left for whoever next opens a comparand session.
