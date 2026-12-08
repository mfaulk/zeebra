# One sort per element type: the harness's sort copies (#1546)

**Verdict:** adopted — share the harness sort by element type

**Measured at:** `02487dce` (the baseline, `main`) and `d50497c1` (tag `measured/1546-sort-copies`:
the change), 2026-12-03. Apple M4 Pro, 14 cores, 48 GiB, macOS 15.6. rustc 1.99.1, `cargo build
--release` (`profile=release; lto=thin; codegen-units=16`), `CARGO_INCREMENTAL=0`, default `-j`
(14), a private target directory, no compiler wrapper. The laptop was shared with other sessions,
and nothing was pinned: macOS has no `taskset`. Each build row gives the 1-minute load around it.
**Scripts and records:** [`research/1546-sort-copies/`](../../research/1546-sort-copies/README.md).

## Summary

#1462 found the standard library's sort to be 40% of the milestone harness's machine code: every
`sort_by` in a function generic over `N` and `F` was compiled once per (field, variable count)
shape, because a closure's type carries every generic parameter of the function it is written in.
The harness compiles 201 shapes.

Every sort the harness reaches now goes through `src/sorting.rs`, whose functions carry only the
generic parameters their elements need, or is a sort whose element type is the shape's own. None
takes a `dyn` comparator: the comparison is still inlined, and no site pays an indirect call.

| | `02487dce` | `d50497c1` |
|---|---:|---:|
| sort call sites compiled once per shape | 31 | 2 |
| sort copies per shape | 36.0 | 2.8 |
| `core::slice::sort` machine code | 30.1 MB | 3.3 MB |
| `__text` | 97.9 MB | 74.5 MB (−24%) |
| cold `--release --example m34_matrix`, CPU (median of three) | 2345 s | 1896 s (−19%) |
| the same, wall (median of three) | 324 s | 299 s (−8%) |
| the same, peak resident set | 20.9–21.2 GiB | 17.1–17.8 GiB (−16%) |

Runtime is no worse on any row read, and F4 is 3% faster (§3). Every row returns the same
`basis_sha256` from both builds.

The build loses a fifth of its work and less of its wall. That fits #1462's account of the wall
(§2.2 there): a single-threaded front end, then LLVM stages that end when their largest codegen
units do. The sorts were spread across every unit and the engines are what make the large ones.
The bench host was not available to this session. What the change buys there at `-j24` is still to
be read.

## 1. Where the copies were

`research/1546-sort-copies/sort_sites.py` reads the harness binary with `nm -n` (Mach-O has no
symbol sizes, so a function's size is the gap to the next symbol) and attributes each
`core::slice::sort` function to the function that defines its comparator closure. Field types and
variable counts are erased to `F` and `N`. The full tables are `sites-base.txt` and
`sites-after.txt`. The 31 per-shape sites at `02487dce`, grouped by what they sort:

| elements | sites | copies | machine code | change | copies after |
|---|---|---:|---:|---|---:|
| polynomials by leading monomial | `f4::reduction::reduce_batch_observed_in`, `f4::interreduce` (2), `fglm::conversion::convert`, `fglm::wiedemann::reconstruct`, `buchberger` (2: `reduce_grobner_basis_reporting`, `minimal_basis_for_interreduction`) | 2,316 | 15.0 MB | keys first: `sort_by_monomial_{ascending,descending}` sorts `(Monomial<N>, u32)` and permutes in place | 23 + 23 (one each per `N`) |
| `(Monomial<N>, F)` terms | `f4::symbolic::MonicBasis::new`, `sigf4::engine::sorted_monic`, `poly::…_arithmetic` (2: `Reducer::new`, `sorted_terms`) | 790 | 2.7 MB | one function, `sort_terms_descending`; ascending callers reverse after | 235 (one per shape) |
| `(&Monomial<N>, &F)` terms | `Display for SparseMultiPoly`, `m34_matrix::digest_of_elements` | 603 | 2.3 MB | keys first; the example sorts `(&Monomial<N>, usize)` in a function generic over `N` alone | shared with the row above; 23 for the example |
| row indices by a key | `MacaulayMatrix::partition_reducers_first`, `promote_first`, `sigf4` `by_lead` | 555 | 2.7 MB | keys computed into a `Vec<(u8, usize)>`, then `positions_by_key`, which is not generic | 1 |
| column positions by monomial | `sigf4` `interreduce_in_columns`, `symbolic` | 350 | 1.2 MB | `positions_descending`, generic over `N` | 26 |
| monomials | `fglm::QuotientBasis::new_controlled`, `fglm::batch::closure`, `ColumnBasis::from_polynomials`, `MacaulayMatrix::build_measured` | 838 | 2.3 MB | `sort_monomials_{ascending,descending}`, `sort_handles_descending`, generic over `N` | 23 + 34 + 23 |
| `(index, value)` entries | `fglm` (6: two coordinate sorts, `ReadOff::column`, `closure`, shape powers, the border job's results), `ColumnBasis` rows | 1,475 | 1.9 MB | `sort_entries<I, T>`, generic over the element alone | 12 + 17 + 12 |
| signature entries, element ids | `sigf4` `Engine::batch`, `minimal_ids` | 306 | 1.3 MB | `sort_pending<N>`; `minimal_ids` calls `columns::minimal`, the same computation, which was already generic over `N` alone | 19 + 0 |

The two per-shape sites left are `sort_terms_descending` (235 copies, 0.8 MB), whose elements hold
a field element, and the heap multiplication's `descending` (335 copies, 0.6 MB). The second is
not new code: at `02487dce` ThinLTO had inlined the heap multiplication into its callers, and with
less code beside it the multiplication is now out of line, so its sort is visible as its own
symbols. Both could go to one copy per `N` the way the polynomial sorts did, at the price of a
permutation. They are 1.4 MB together, against 29.3 MB before, and were left.

The keyed sort is stable over equal keys, as `sort_by` was: equal leading monomials keep their
given order (`test_keyed_sorts_match_a_stable_sort_with_ties`). Every other site sorts distinct
keys, so stability decides nothing there, and the stable or unstable choice of each site is kept.

## 2. Build time

`research/1546-sort-copies/build_mac.sh`: an empty target directory each time, so a row includes
the library. The two trees are `git worktree add --detach` of the two commits.

| build | commit | wall | user + sys CPU | peak RSS | `__text` | load before → after |
|---|---|---:|---:|---:|---:|---|
| base 1 | `02487dce` | 462 s | 2513 s | 16.3 GiB | 97.9 MB | 2.9 → not recorded |
| after 1 | `d50497c1` | 311 s | 1925 s | 17.2 GiB | 74.5 MB | not recorded → 13.6 |
| after 2 | `d50497c1` | 299 s | 1896 s | 17.7 GiB | 74.5 MB | 4.0 → 8.7 |
| base 2 | `02487dce` | 324 s | 2345 s | 20.9 GiB | 97.9 MB | 8.7 → 11.7 |
| base 3 | `02487dce` | 321 s | 2333 s | 20.9 GiB | 97.9 MB | 10.2 → 14.3 |
| after 3 | `d50497c1` | 295 s | 1881 s | 17.8 GiB | 74.5 MB | 14.3 → 9.5 |
| base 4 | `02487dce` | 336 s | 2370 s | 21.2 GiB | 97.9 MB | 9.5 → 14.8 |
| after 4 | `d50497c1` | 329 s | 1934 s | 17.1 GiB | 74.5 MB | 14.8 → 18.8 |

The load figures are mostly the builds themselves: 14 cores busy read as a load near 14.

**The first pair is not used.** Base 1 is the only build out of line with the rest: 462 s and
2513 s, against 321–336 s and 2333–2370 s for three later builds of the same tree. It ran first,
by hand with `--timings`, with another session's measurement running beside it; which of those cost
it 140 s was not established. Its peak RSS is out of line too, which suggests the units were
scheduled differently. Its pair would claim −33% of wall, which the three later pairs do not
support.

Over the three later pairs, each pair's change over its base is 0.92, 0.92 and 0.98 of wall and
0.81, 0.81 and 0.82 of CPU. The CPU figure is steady because it is the work, and that is what the
change removes. The wall is the critical path, which also depends on what else the machine runs.
The peak resident set is the example's `rustc`, and it falls by about 3.5 GiB with the code.

## 3. Runtime

`research/1546-sort-copies/ab_mac.py` is #1462's `ab.py` without `taskset`: the two binaries
alternate, the order rotating by round, and the ratio is taken inside each round. Process wall,
one worker, on rows of `research/m34-public-corpus/catalog.json`. The second session ran the arms
in the other order. Cells are the change over the baseline, `median [min, max]` over 15 rounds;
below 1 is faster.

| cell | what it reaches | base, median | session 1 | session 2 |
|---|---|---:|---|---|
| `gen-chandrasekhar-h-11@p31 --engine f4` | F4: `MonicBasis::new`, the matrix build, both row partitions, batch extraction, the interreduction and its minimal basis | 4.14 s | 0.971 [0.964, 1.142] | 0.971 [0.960, 0.983] |
| the same with `--column-basis` | as above, and `ColumnBasis::from_polynomials` | 4.15 s | — | 0.972 [0.966, 0.991] |
| `gen-chandrasekhar-h-11@p31 --engine adaptive` | the signature engine: `sort_pending`, `sorted_monic`, the column positions, the interreduction's `by_lead` | 0.73 s | 0.998 [0.987, 1.030] | — |
| `gen-chandrasekhar-h-12@p64 --engine adaptive` | the same at a 64-bit prime | 3.78 s | 0.993 [0.988, 1.001] | 0.994 [0.988, 1.005] |
| `gen-chandrasekhar-h-11@p31 --engine f4 --task lex` | F4, then FGLM: `QuotientBasis`, the closure, the coordinate sorts, `convert` | 7.75 s | 0.983 [0.978, 0.989] | 0.984 [0.973, 1.019] |

Load was 3.2 to 5.3 through both sessions. Both builds returned the same `basis_sha256` on these
rows and on `--column-basis` with `adaptive`, `--task point`, and a 64-bit F4 row (`digests.txt`).

No row is slower. F4 is 3% faster in both sessions, and that is not noise at these spreads. The
likely source is the batch extraction and interreduction sorts, which computed `leading_monomial`
(a scan of every term) twice per comparison and now compute it once per element; that reading was
not confirmed with a profile. The signature rows are within 1%.

**Sites no row reaches.** `fglm::wiedemann::reconstruct` (the Wiedemann route, which loses to the
classical walk on this machine and is not chosen), `fglm::shape`, `decompose::f4_decomposed`,
`Display for SparseMultiPoly`, and `symbolic_replay` (behind `research-sigf4`). Each sorts once per
call over a basis or a column set, outside any inner loop, and each changed in the direction the
read rows did: keys computed once, or the same comparator in a function with fewer parameters.

## 4. Not done, and uncertain

- **Bench host.** The issue's build figures and #1462's are the bench host's; these are a laptop's,
  unpinned, on a shared machine. The build ratio should carry, since it follows the machine code
  removed, but the bench host's cold harness build at `d50497c1` is still to be read, and the
  development guide's build table (`docs/guide/development.md`, *What a build costs*) keeps its
  bench-host figures until it is.
- **Pinned runtime.** The runtime ratios are unpinned. The bench host's pinned read on #1462's five
  rows, which include `katsura-9@bn254` for multi-limb arithmetic, is the confirmation.
- **Other examples.** `sig_f4_study`, `lex_pipeline` and `feature_costs` dispatch over shapes the
  same way and reach the same library sites, so they gain too; their builds were not timed.
- **Not covered:** `Vec::from_iter`, #1462's next entry, as the issue says.
