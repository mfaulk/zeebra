# The retained M32 parallel symbolic stage: port cost against current `sigf4` (#1040, step 1)

**Verdict:** pending — a parallel closure redesign needs a current stage read

**Measured at:** not a measurement. Line and commit counts of `origin/feat/940-parallel-symbolic`
(`aa10467e`, which holds `measured/940-gate-s` and `measured/940-gate-s2`) against `main` at
`5e7e464b`, 2026-12-04. Nothing was built or timed.
**Issue:** #1040, deliverable 1. **Script:** [`research/1040-port-cost/`](../../research/1040-port-cost/README.md).

## 1. Record

**Deferred: port cost.** Both of #1040's stop conditions hold, so steps 2 to 4 (the reprofile, the
regime analysis and the evidence summary) are not started.

| #1040's condition | Bound | Found |
|---|---|---|
| Net changed lines of the port | about 600 | 1,461 under `src/` and `examples/`; 993 without the branch's own tests |
| Touches files with open work | none | `engine.rs` and `mod.rs`, which M39's #1608 and #1609 hold today |

The line count understates it. The branch does not port: it would be written again (§3).

## 2. Counts

| | |
|---|---|
| Fork point | `ce67df76`, 2026-11-19 |
| Commits since, on the branch | 12 |
| Commits since, on `main` | 343, of which 79 touch `src/grobner/sigf4/` |
| `engine.rs`, lines at the fork and now | 1,220 and 3,893 (`main` added 2,862 and removed 189) |
| `mod.rs`, lines at the fork and now | 259 and 879 |
| Trial merge into `main` | conflicts in `engine.rs` (2 hunks), `mod.rs`, `examples/sig_f4_study.rs` and two documents |

The branch's own change:

| File | Added | Removed |
|---|--:|--:|
| `src/grobner/sigf4/symbolic.rs` (new) | 882 | 0 |
| `src/grobner/sigf4/symbolic_tests.rs` (new) | 468 | 0 |
| `src/grobner/sigf4/engine.rs` | 122 | 25 |
| `src/grobner/sigf4/mod.rs` | 17 | 5 |
| `examples/sig_f4_study.rs` | 2 | 0 |

## 3. Why it is a rewrite

The retained module parallelizes the closure as it stood at the fork
([`m32-parallel-symbolic.md`](m32-parallel-symbolic.md) §1): terms interned into a per-batch
`MonomialMap` keyed by monomial, a worklist of monomials, and a reducer cache `monomial ↦ (best,
scanned)` in a second map. Its workers scan a level against those maps under read guards and the
caller merges their slices.

None of those structures is in the engine now:

| The module uses | `main` has |
|---|---|
| `MonomialMap` for `seen`, the cache and each worker's local set (5 uses) | no `MonomialMap` in `engine.rs`; one run-wide `MonomialTable` of ids (#994) |
| monomials as worklist items and row terms | table ids; basis terms held as ids since #1494, products by `intern_times` with an additive hash |
| the reducer cache as a map it reads and inserts into | the cache inside the table's entries (`MonomialTable::reducer`, `set_reducer`) |
| a merge that inserts monomials into the batch map in slice order | interning that assigns the batch-local column as it probes |

`least_ratio` and the lead masks are the two things it uses that survive. A parallel closure on
today's engine needs a read-only probe of the table from the team, inserts and batch-local columns
deferred to the merge, and the same for the reducer cache. That is a new design against #994's
table, with its own correctness argument, not the 59-line fix pass Gate S's re-read was allowed.

## 4. What this leaves open

- **#1040's question is not answered.** Whether a feature separates the rows where the design won
  from Noon-7 at 16 workers, where it lost at 1.057 against a bound of 1.05, was not studied. The
  retained records cannot answer it for today's engine: the serial stage the design was measured
  against has changed under it.
- **The serial remainder has to be read again first.** M33 to M38 changed the symbolic stage's cost
  per term. M39's #1609 attributes the worker-scaling deficit by stage at 8 threads; its symbolic
  share at 8 and 16 workers is the number that says whether a parallel closure is worth designing.
- **The tags stay.** `measured/940-gate-s`, `measured/940-gate-s2` and
  `measured/933-symbolic-replay` are the design's record and its replay instrument.

## 5. Recommendation

Leave #1040 deferred until #1609 reports. If the symbolic stage is then a leading serial share at
8 to 16 workers, open a design issue for a parallel closure over the monomial table, with the
replay ceiling re-taken on the current engine before any implementation, as #933 did. If it is
not, close #1040 as rejected and keep the tags.
