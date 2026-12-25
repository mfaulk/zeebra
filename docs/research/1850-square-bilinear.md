# `bilinear_conventional` with a generator count: square inputs stay on the signature engine (#1850)

**Verdict:** adopted: `SignatureTuning::bilinear_conventional`, with the square shape left on the signature route, is the default since #2334 ([`m45-s-dispatch.md`](m45-s-dispatch.md) §3; confirmed in [`m45-s-combined.md`](m45-s-combined.md) §3 and §4, where `gen-phosphorylation-7@p31` stays on the signature route and reads 0.940–1.012 of Z0 with the ranked rule). When written: Pending the bench-host read. Requiring more generators than variables in `DispatchFeatures::partial_bilinear` leaves `gen-phosphorylation-7@p31` on the signature engine at 1, 8, 16 and 32 workers and still sends all 13 overdetermined Kipnis–Shamir rows to conventional F4 at every count; over the catalog it is the only row the clause moves. The rule stays off by default; there is no flip.

**Status:** laptop stage, 2026-12-16. Route counts only, which are machine-independent; no timing
is taken here. The pinned adoption read stays on the bench host.
**Measured at:** Zeebra `3ea369766a1fac96588701d6ff56f755fb012334` (on `main` `3a52110c`, tag `measured/1850-square-bilinear`),
`m34_matrix --route-only`, `--release --locked --features research-sigf4`. Records and commands:
[`research/1850-square-bilinear/`](../../research/1850-square-bilinear/README.md).

## 1. Why a clause, and which

M43 R's bench-host read (#2067, [`m43-r-adoption.md`](m43-r-adoption.md) §2.3) rejected
`bilinear_conventional` as fitted. Its family passed, 52 of 52 Kipnis–Shamir cells within 1.018
of forced F4, but the rule also moved `gen-phosphorylation-7@p31`, which read 1.409 at one worker
and 1.118 at eight against the signature route. That row is square, 24 generators in 24
variables; every Kipnis–Shamir row read has more generators than variables (18 in 13 to 36 in
26). `partial_bilinear` now also needs `generators > variables`.

**The clause applies at every worker count**, not only below 16. Both versions separate the rows
#2067 read, so the simpler one is taken. On the phosphorylation row #2067 read:

| Workers | 1 | 8 | 16 | 32 |
|---|---|---|---|---|
| `default` (signature route), regret | 1.008 | 1.002 | 1.045 | 1.711 |
| `bilinear` (conventional F4), regret | 1.409 | 1.118 | 1.000 | 1.011 |

A clause gated below 16 workers would also take the 32-worker cell, where conventional F4 saves
6.4 ms. But that is one cell of one generated row, a 1.711 that is the shipped dispatcher's and
not the rule's (the same reading §2.3 gives the square pencil's eight-worker cell), and a worker
gate would send every other square partial-bilinear input to conventional F4 from 16 workers
without a read behind it. The unconditional clause leaves square inputs where the shipped
dispatcher puts them.

## 2. Route census

`research/1878-frontier-routes/census.py`, the tool and command #1999 used
([`m43-r-frontier-routes.md`](m43-r-frontier-routes.md) §3), over every cached catalog row at
1 and 8 workers (`routes.tsv`). The cache now holds 510 rows: #1999's 484 and 26 cached since,
13 of them the overdetermined Kipnis–Shamir rows #2067 read. 14 are refused, the same 14.

| Against #1999's census (`routes-head.tsv`, `c3ba4448`), the 484 rows | Cells |
|---|--:|
| `bilinear_conventional` arm, `gen-phosphorylation-7@p31`: `Bilinear` → `Signature` | 2 (1 and 8 workers) |
| every arm, 11 Poseidon2 rows at KoalaBear at one worker: `SparseCubic` → `Signature` | 44 |
| anything else | 0 |

- **The clause moves one row, phosphorylation-7**, back to the signature engine. Under the switch
  the 484 rows now route exactly as the default does: no panel or guard row moves, as before.
- **The 44 Poseidon2 cells are not this change.** They are #2067's `sparse_cubic_linear` flip,
  now the default, and they move identically in every arm.
- **All 13 overdetermined Kipnis–Shamir rows take `Bilinear`** under the switch at 1 and 8
  workers in the catalog census, and at 1, 8, 16 and 32 in `r-routes.tsv` (#2067's row set
  rebuilt by `research/1878-r-adoption/rows.py`): 52 of 52 cells, the cells #2067 read. In that
  set the switch moves nothing else; the square pencil `minrank-ks-m5-n5-k4-r3-s1@gf31` (10 in 10)
  keeps its route, the signature engine at 1 and 8 workers and `WorkerCrossover` at 16 and 32.
- **No other row is near the clause.** Among the 510 rows, the bilinear ones under the 2/3 share
  are the 13 Kipnis–Shamir rows and phosphorylation-7; it is the only square one.

## 3. What remains

The pinned read on the bench host: the 13 Kipnis–Shamir rows and phosphorylation-7 at 1, 8, 16
and 32 workers against Z0, under #2067's gate (`research/1878-r-adoption/plan.py`), then the flip
if it passes. This note publishes no timing, and the census cannot stand in for that read. The
fitted shapes of 17 and 19 variables are still not built by `m34_matrix`.
