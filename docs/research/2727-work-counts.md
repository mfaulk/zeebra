# Work counts at one worker as a regression check (#2727)

**Verdict:** adopted, with a limit. A lib test compares exact work counters from both engines with committed counts on six BabyBear systems at one worker, and runs in PR CI in about a second. It catches a change in *work*: with Buchberger's coprime criterion disabled, 51 conventional-F4 counters move on four of the six systems (katsura-7's row operations 23,412 → 31,116). It does **not** catch a change in the *cost of the same work*. Replayed on #2522's branch, the build that lost 11% on Cyclic-7 and the commit that fixed it give identical counts on all seven systems, Cyclic-7 included. That regression was more instructions per term in `shifted_terms`, not more terms. The guard read on the bench host stays the check for constant-factor regressions; this test removes the work-changing ones from what it has to find.

**Measured at:** counts are machine-independent and carry no timing; the replay ran #2522's commits `173cf115` (the build that regressed) and `bc51e9e7` (its fix) from PR #2651's head. macOS laptop, debug test build, 2026-12-31.

**Issue:** #2727. From #2629 and #2522 (Cyclic-7), #2628 and #2590 (the noise floor a work regression hides under).

## 1. What is counted

`src/grobner/work_counts.rs` runs katsura-7, cyclic-6, eco-8, noon-6, a dense quadratic system in 7
variables and a planted affine bilinear 3×3, all over BabyBear (the guard set's narrow ring),
through conventional F4 and the signature engine at one worker. It writes one line per counter
and compares the result with `src/grobner/work_counts.txt` exactly.

| Engine | Counters |
|---|---|
| Conventional F4 | batches, elements added, largest batch rows and columns, pairs considered, reduced and inserted, pair-update candidates, Gebauer–Möller eliminations, reducer rows, zero rows, row operations, coefficient products, initial and final nonzeros, monomials enqueued, divisor scan steps, inserted terms |
| Signature F4 | batches, targets, pairs created, rejections by the Koszul, rewrite, zero-row and duplicate criteria, matrix entries, reducer rows, zero rows, coefficient products, products on zero rows, signature and reduced basis elements, interreduction products |

Every counter already existed in `F4Statistics` or `SigF4Statistics`, so the check costs nothing
when it is off and adds no feature. At one worker each is a function of the input: the parallel
forward pass's counters, which depend on the schedule, are left out by pinning
`ParallelForward::Serial` (#2726 found them moving with it). A second test runs the set twice in
one process and requires equal counts.

**Guard-set sizes.** The guard rows themselves (katsura-12, eco-12, mq-full-11 and the rest) take
0.5–1.5 s each at one worker in a release build, and many times that in the debug build PR CI
runs. The test uses smaller members of the same families so that it stays in PR CI.

**The AIR chain** at height 1, which the issue names, is left out of this change pending an owner
decision; it can be added as one more `count` line.

## 2. Updating the counts

A change that moves a count fails the test, which lists each moved counter as `old -> new`.

```text
ZEEBRA_UPDATE_WORK_COUNTS=1 cargo nextest run --lib -E 'test(work_counts)'
```

rewrites the file with an empty `# reason:` line, and the test fails until that line says why the
counts moved. The pull request carries the new file, so the reviewer sees both the reason and the
moved counters in the diff.

## 3. What it would have caught

| Case | Change | Counts |
|---|---|---|
| Positive control: `are_relatively_prime` always false | more pairs survive the update | 51 conventional-F4 counters move, 11–14 each on katsura-7, cyclic-6, eco-8 and noon-6; katsura-7: pairs reduced 166 → 206, zero rows 130 → 170, row operations 23,412 → 31,116. The signature engine does not use this test, and its counts stay put |
| #2522's first build (`173cf115`) against its fix (`bc51e9e7`), with Cyclic-7 added | `shifted_terms` chained two optional iterators per term | identical on all seven systems |
| #2628's 8×8 peak, +5.6% | memory, not work | not counted |

The replay used the set above plus Cyclic-7; `pair_update.candidates`, which those commits do not
have, was written as 0 on both. The two rows that matter for the issue's motivation, Cyclic-7's
11% and the 8×8 peak, are both outside what a work counter sees. The test's reach is algorithmic:
pairs, criteria, matrix shape, products. It shortens the list of regressions a bench-host guard
read has to find, without replacing that read.
