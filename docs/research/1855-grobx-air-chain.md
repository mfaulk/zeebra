# grobx solves the coupled AIR chain in under a second; Zeebra does not in 30 minutes (#1855)

**Verdict:** reference: the 128-variable limit was the adapter's, not grobx's, and is lifted. With it gone, grobx returns a verified point on `poseidon2-air-chain-1@babybear` in 0.42 s of engine time, and Zeebra's point route stops at the tier's 30-minute wall. R8 now has a comparand baseline and Zeebra has no completion against it.

**Status:** one development read per arm, 2026-12-12. The Zeebra gap is filed as #1895.

**Measured at:** `28f72318` (`main` `5f5df7e0` plus this change to `tools/external/grobx-driver`),
both arms built `--release --locked`. grobx 0.202.1 at `0ac297af`. Bench host, `taskset -c 40-55`
(16 cores outside the standing reservation), 16 workers, beside other sessions' work: single
attempts with no reservation and no contamination record. Records, binary hashes and the command:
[`research/1855-grobx-air-chain/`](../../research/1855-grobx-air-chain/README.md).

## 1. The limit

`grobx-driver` refused the row in 3 s with `invalid ordered variables` (M42 package A,
[`m42-a-z0.md`](m42-a-z0.md) §3.2). The check was `variables.len() > 128` in the adapter's own
input validation, there since the adapter was added. grobx's source at the pinned commit states
no variable bound that a search for one finds, and a 314-variable system goes through it in both
orders (the adapter's new test). The bound is removed.

## 2. The row

`poseidon2-air-chain-1@babybear`: 314 variables and 314 equations at 2³¹ − 2²⁷ + 1, of which 282
have degree 3 and 32 are linear, 130,243 terms in all. Task `T-PT1`, the discovery tier (1,740 s,
64 GiB).

| Arm | Outcome | Engine time | Peak RSS |
|---|---|--:|--:|
| grobx, lex with exact reduction | verified point; quotient dimension 1 | basis 0.118 s, conversion 0.008 s, solve 0.295 s | 0.75 GiB |
| Zeebra, `m34_matrix --task point --engine adaptive` | timeout: stopped by the driver at 1,771 s | none returned | 55.0 GiB |

The pipeline spends a further 2.8 s building the input and 0.8 s checking grobx's point against
the original equations. The check accepted the point and rejected its mutations.

Zeebra's figure agrees with package A's read at Z0 `610eb940` (the driver's wall at 1,774 s, peak
57.5 GiB, 32 workers), so nothing merged since has moved this row.

## 3. What this does and does not say

- The ideal has one point and grobx reaches its basis in a tenth of a second. That is the mark of
  a system that is close to triangular, not of a hard one. Zeebra's dispatcher does not see that
  and builds matrices until memory and the wall stop it. Which structure grobx uses was not read.
- It is one row and one attempt per arm. The ratio is at least 4,200 on engine time and is a
  lower bound, since Zeebra did not finish.
- Zeebra's attempt ended with no typed stop: the engine did not return within the 35 s between
  its own wall and the driver's kill. That is #1870's defect on a second route.
- `poseidon2-air-chain-2@babybear` was not read under grobx.

## 4. Installing the change

The installed driver (`~/.local/opt/zeebra-ext/bin/grobx-driver`) still has the limit until
`tools/external/provision-grobx.sh` is run again. That changes its SHA-256, which committed
manifests name, so it was left for whoever next opens a comparand session.
