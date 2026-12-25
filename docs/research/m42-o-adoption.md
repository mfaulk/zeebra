# M42 O: the pinned read of the border ceiling on Katsura-13 and -14 (#1778)

**Verdict:** rejected as a default: `--border-ceiling` stays opt-in, confirmed at M45 by citation ([`m45-a-baseline.md`](m45-a-baseline.md) §5; final table in [`m45-s-combined.md`](m45-s-combined.md) §5). Blocking row: Katsura-14's peak, 6.24× of its operators against a bound of 6×. When written: `--border-ceiling` stays opt-in. With it Katsura-14 completes in the discovery tier where the Z0 default is stopped at the 64 GiB limit, and Katsura-13's peak falls from 19.9× to 5.9× of its operators with construction no slower; Katsura-14's peak is 6.24× of its operators, over the gate's 6×.
**Status:** read done, 2026-12-10, single reads on Katsura-14. The structure that held the peak and the bounds behind the switch are in [`1778-border-closure-memory.md`](1778-border-closure-memory.md); this note is the bench-host read it left open, against the gate in [`MILESTONE-SOLVING-AT-SCALE.md`](../MILESTONE-SOLVING-AT-SCALE.md) §6.
**Measured at:** Zeebra `610eb940653049ab18733665eb39364f039de07e` (Z0, tag `measured/1804-z0`, the frozen binary, which carries #1813's switch), `--release`: both arms are that one binary, with and without `--border-ceiling 64G`. Threadripper PRO 5995WX (64 cores, 502 GB), 2026-12-10, `tools/bench-job` attempts at 8 workers on one whole CCD (CPUs 40–47 or 48–55) with the SMT siblings idle. **Dev mode beside other sessions.** Peak RSS is the solver process's; a ratio of seconds is paired inside one job.
Records: [`research/1778-o-adoption/`](../../research/1778-o-adoption/).
**Issue:** #1778.

## 1. The read

`m34_matrix --task lex --stages --workers 8` on package A's conversion rows with the discovery tier's limits (30 minutes, 64 GiB). Both rows take the classical route at Z0, so the operators are all built.

| Row | Arm | Outcome | Operators' bytes | Peak RSS (GiB) | Peak ÷ operators | Operator construction (s) | Dependence (s) | Call (s) | Lex digest |
|---|---|---|--:|--:|--:|--:|--:|--:|---|
| `conv-katsura-13@wide64` (D = 4,096) | default | complete ×3 | 1,129,690,816 | 20.94 | 19.90 | 47.8 | 101.4 | 152.9 | `0db8cc0c4398` |
| same | `--border-ceiling 64G` | complete ×3 | 1,129,690,816 | 6.23 | 5.91 | 45.8 | 105.1 | 154.7 | `0db8cc0c4398` |
| `conv-katsura-14@wide64` (D = 8,192) | default | stopped at the 64 GiB RSS limit after 43 s | – | over 64 | – | – | – | – | – |
| same | `--border-ceiling 64G` | complete ×1 | 4,829,747,536 | 28.07 | 6.24 | 674.8 | 867.5 | 1,570.9 | `ae892d2f132f` |

- **Katsura-13**, three pairs: operator construction with the ceiling ÷ without, 0.954 (pairs 0.954, 0.973, 0.953); the whole conversion 1.014 (1.001, 1.044, 1.014). The dependence stage is not the switch's and reads 4% slower in these three pairs; that is inside the lane's spread and is not claimed either way.
- **Katsura-14** is one attempt an arm. With the ceiling the call returns in 1,570.9 s, inside the tier's 1,740 s solver wall, at 30,140,059,648 bytes peak. The default arm's process was killed at the RSS limit 43 s in, during operator construction; dev mode flagged that attempt for foreign load, which does not bear on a memory stop.
- The Katsura-14 digest is the one the Wiedemann route returns on the same row in package W's read (`ae892d2f132f`).

## 2. Verdict against the gate

| Gate | Result | Deciding figure |
|---|---|---|
| Peak RSS at 8 workers ≤ 6× the operators' bytes on Katsura-13 and -14 | **not met on Katsura-14** | 5.91× on Katsura-13 (Z0: 19.9×); 6.24× on Katsura-14 |
| Katsura-14 completes in the discovery tier (30 minutes, 64 GiB) | met | 1,570.9 s, 28.1 GiB; the default is stopped at 64 GiB |
| Operator construction no slower than 1.05× of Z0 | met on Katsura-13; no Z0 figure on Katsura-14 | 0.954 on three pairs; Z0 does not finish Katsura-14's construction |

The miss is 4% of the bound on one attempt, so the gate is not met and nothing changes by default. What the read does settle: the switch is what lets Katsura-14 convert by the classical walk on this tier at all, and it costs nothing on Katsura-13.

## 3. Limits and what would decide it

- One attempt an arm on Katsura-14 (26 minutes each); three pairs on Katsura-13. Dev mode beside other sessions.
- 8 workers only. The plan's gate is stated at 8; 16 and 32 were not read.
- The ceiling passed was the tier's, 64 GiB. The peak (28 GiB) is well under it, so the ratio is what the batch's own sizing gives with room to spare, not what the ceiling forces. A read at a ceiling of about 6× the operators (27 GiB on Katsura-14) would say whether the batch can hold the gate's bound when it is asked to, and what that costs in construction time.
- With package W's rule and a Wiedemann team, Katsura-14 converts in 121 s at a 5.2 GiB peak ([M42 W](m42-w-adoption.md)), so on these rows the classical walk's memory matters only where that route is forced or refused.
