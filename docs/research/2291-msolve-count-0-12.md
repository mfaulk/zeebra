# #2291: msolve's work counters on the 0.12.0 tree

**Verdict:** reference. `tools/external/msolve-count.py` now takes the msolve 0.12.0 tree beside
0.11.0's and refuses any other. On `mq-random-10` 0.12.0's conventional arm (`--signature-f4 0`)
does 0.973× of 0.11.0's coefficient products for the same basis, and the difference is five named
source changes: with four of them switched off in a scratch build, every elimination call of
degrees 2 to 6 and the final reduction count the same as 0.11.0 to the unit, at GF(32003) and at
2³¹ − 1. What is left is 0.28% of the forward products, in the last three rounds, not attributed.
0.12.0's default arm, the signature engine, does 0.324× of 0.11.0's products on that row.

**Measured at:** Zeebra `35405832` plus this note's PR, which changes the tool only. Apple M4 Pro
(aarch64), macOS 15.7.3, Apple clang, Homebrew GMP, MPFR, FLINT and libomp. msolve 0.11.0 and
0.12.0 from the GitHub tag archives, SHA-256 `0f4e8276cacc26eb6abef47982dcb39a6d98d17c5a20b34488d6fd8676d4822d`
and `59d2b3d6e9cc44e37c0fd2d9c545a2a56b0938fa0e59efade70c0584d3c6b7ba`. These are not the lip6
tarballs `tools/external/provision.sh` pins, which this machine cannot reach. **Mode: counts
only.** Every figure is a deterministic work count from one thread; there is no time and no memory
figure below. The counts are development figures in one respect: with the stable sort they do not
depend on the machine for 0.11.0 (#1352), and that was not checked on Linux for 0.12.0 (§5).

## 1. What the tool takes

It identifies a tree by how often each of its patterns matches, per file. Nothing is written
unless one table matches in full.

| pattern | 0.11.0 | 0.12.0 |
|---|---|---|
| `gb.c`: the include the counters go before | `la_ff_16.c`, 1 | `la_ff_8.c`, 1 |
| `sort_r.h`: the end of the include guard | 1 | 1 |
| sparse reducer on one row, `dts = pivs[i];` | `la_ff_16.c` 2, `la_ff_32.c` 9 | `la_ff_8.c` 1, `la_ff_16.c` 1, `la_ff_32.c` 8, `la_ff_64.c` 1, `la_ff_small_prime.c` 1 |
| echelon entry point | `la_ff_16.c` 1, `la_ff_32.c` 1 | `la_ff_common.c` 1 |
| `/* interreduce new pivots */` | `la_ff_16.c` 5, `la_ff_32.c` 5 | `la_ff_common.c` 5 |
| sparse reducer on a group of interleaved rows | | `la_ff_common.c` 1, `la_ff_64.c` 2 |
| sparse reducer on a heap row | | `la_ff_common.c` 1 |
| dense reducer on one row | | `la_ff_32.c` 1, `la_ff_64.c` 1, `la_ff_small_prime.c` 2 |
| dense reducer on a block of rows | | `la_ff_common.c` 1, `la_ff_64.c` 1 |
| dense interreduction entry | | `la_ff_common.c` 1 |
| `sigf4.c`: accounting statements, one row / a band | | 7 / 4 |
| `sigf4.c`: returns of the band kernel, one row / a band | | 2 / 2 |
| `sigf4.c`: end of a round | | 1 |

`la_ff_common.c` is compiled four times and `la_ff_small_prime.c` three; a site in either is one
edit that adds to the same counters from every instance. In the release tree
`la_ff_small_prime.c` holds kernels for primes below 2¹⁸, included by the 8-, 16- and 32-bit
files, not a path below 2¹⁵. `-l 2` reaches it only through the dense reducer on one row.

## 2. The definitions

An application is one reducer row subtracted from one row, at a column where that row is nonzero.
Its products are the reducer's nonzero entries, the leading one included. That is what 0.11.0's
`ZB_COUNT(dts[LENGTH])` counts, and the 0.12.0 sites keep it where the kernel does something
else:

- **Interleaved groups** (`reduce_dense_rows_by_known_pivots`): one application per row of the
  group that is nonzero in the pivot column. The kernel updates all 8 or 16 lanes, so its
  arithmetic is more than the count.
- **Dense reducers** (`reduce_dense_row_by_dense_new_pivots`, `reduce_dense_rows_by_dense_block`):
  the products are the reducer's nonzero entries, found by scanning it. The kernel walks the
  stored row, zeros included.
- **Phases.** 0.12.0 interreduces the new pivots of the final reduction and 0.11.0 does not. In
  0.12.0 `final` is everything inside the final call, and `newpiv` is the interreduction of every
  other call.

The signature engine has its own kernels and one phase. Its counters sit on msolve's own
per-round count `sg->nsubs`, which charges a pivot's length times the rows it is subtracted from:
`sig_products` adds what each accounting statement adds, `sig_apps` one per row, and `sig_native`
adds `sg->nsubs` at each round's end. `sig_products == sig_native` on every run below. A row of a
band reduced by an earlier row of the same band is not counted, as msolve does not count it. The
script's docstring has the full list of what is not counted.

**Check of the definitions.** §4's fourth arm runs 0.12.0's grouped and dense-block kernels on
0.11.0's matrices (437,752 pivots applied to groups, 2,357 to blocks), and they count what
0.11.0's one kernel counts, to the unit, in 7 of 10 rounds and the final reduction. The 64-bit
kernels (`la_ff_64.c`) have no 0.11.0 counterpart, which stops at 2³¹; at 4294967291 their
new-pivot counts equal the 32-bit instance's at 2³¹ − 1 (2,488 / 783,538). **The heap kernel
(`reduce_sparse_row_by_pivots`) was never entered** in the conventional arm of the five runs
checked for it (`mq-random-10` at 32003, 65537 and 2³¹ − 1, `katsura-9`, `cyclic-7`), so its
counter is placed by reading the source and is not checked by a count.

## 3. The counts

`-t 1 -g 2 -l 2`, applications / products. All arms of a row write the same basis file.

| row | arm | forward | new-pivot | final | signature |
|---|---|---:|---:|---:|---:|
| `mq-random-10`, 32003 | 0.11.0 | 5,344,937 / 280,568,561 | 2,089 / 644,764 | 281 / 93,441 | |
| | 0.12.0 `--signature-f4 0` | 4,356,572 / 272,833,237 | 2,488 / 783,500 | 273 / 93,409 | 0 |
| | 0.12.0 default | 14 / 123 | 2 / 30 | 29,301 / 1,909,185 | 1,462,711 / 89,231,554 |
| `mq-random-10`, 65521 | 0.11.0 | 5,345,000 / 280,567,940 | 2,089 / 644,786 | 281 / 93,441 | |
| | 0.12.0 `--signature-f4 0` | 4,352,111 / 272,435,384 | 2,488 / 783,524 | 273 / 93,409 | 0 |
| `mq-random-10`, 65537 | 0.11.0 | 5,345,001 / 280,571,656 | 2,089 / 644,800 | 281 / 93,441 | |
| | 0.12.0 `--signature-f4 0` | 4,351,724 / 272,565,892 | 2,488 / 783,538 | 273 / 93,409 | 0 |
| `mq-random-10`, 2³¹ − 1 | 0.11.0 | 5,345,076 / 280,577,385 | 2,089 / 644,800 | 281 / 93,441 | |
| | 0.12.0 `--signature-f4 0` | 4,351,796 / 272,571,325 | 2,488 / 783,538 | 273 / 93,409 | 0 |
| | 0.12.0 default | 14 / 123 | 2 / 30 | 29,301 / 1,909,198 | 1,462,743 / 89,234,458 |
| `mq-random-10`, 4294967291 | 0.11.0 | refuses a characteristic ≥ 2³¹ | | | |
| | 0.12.0 `--signature-f4 0` | 5,628,817 / 276,852,560 | 2,488 / 783,538 | 281 / 93,441 | 0 |
| `katsura-9`, 32003 | 0.11.0 | 614,023 / 38,905,215 | 54 / 4,615 | 16 / 322 | |
| | 0.12.0 `--signature-f4 0` | 521,196 / 38,126,349 | 474 / 90,264 | 10 / 262 | 0 |
| | 0.12.0 default | 7 / 55 | 0 | 417 / 69,343 | 39,817 / 4,979,618 |
| `cyclic-7`, 32003 | 0.11.0 | 426,854 / 60,669,465 | 7,762 / 1,366,248 | 49 / 6,438 | |
| | 0.12.0 `--signature-f4 0` | 445,807 / 61,120,611 | 9,266 / 1,686,352 | 49 / 6,438 | 0 |
| | 0.12.0 default | 395,930 / 54,269,061 | 6,375 / 1,005,268 | 49 / 6,438 | 40,539 / 6,956,450 |

0.11.0's `mq-random-10` rows are #737's and #1352's to the unit. Each prime exercises a different
instance of the template: 32003 and 65521 the 16-bit one, 65537 the 32-bit one with the kernels
for primes below 2¹⁸, 2³¹ − 1 the 32-bit one, 4294967291 the 64-bit one.

The default arm on `mq-random-10` and `katsura-9` finishes in the signature engine. Its `forward`
and `new-pivot` are the echelon form of the input generators, and its `final` is large because
the signature rounds leave tails unreduced (a 3,724 × 4,078 final matrix against 247 × 601). On
`cyclic-7` the engine hands over after its early rounds and F4 does the rest, so both sets of
counters are nonzero. Over all phases the default arm does 91,140,892 products on `mq-random-10`
at GF(32003), against 281,306,766 in 0.11.0 and 273,710,146 in 0.12.0's conventional arm.

### By round, `mq-random-10` at GF(32003)

| deg | 0.11.0 matrix | forward | new-pivot | 0.12.0 matrix | forward | new-pivot |
|---|---|---:|---:|---|---:|---:|
| 2 | 14 × 40 | 23 / 187 | 2 / 35 | 8 × 34 | 14 / 153 | 2 / 35 |
| 3 | 82 × 178 | 410 / 5,614 | 5 / 264 | 62 × 158 | 295 / 5,076 | 5 / 264 |
| 4 | 459 × 622 | 9,523 / 274,473 | 166 / 31,016 | 372 × 535 | 7,310 / 264,881 | 166 / 31,016 |
| 5 | 1,404 × 1,538 | 135,831 / 6,565,598 | 646 / 177,070 | 1,134 × 1,268 | 105,921 / 6,275,238 | 646 / 177,070 |
| 6 | 3,430 × 3,404 | 733,791 / 40,445,514 | 1,041 / 355,803 | 2,701 × 2,675 | 583,737 / 38,737,127 | 1,261 / 431,751 |
| 6 | 4,954 × 5,199 | 494,162 / 26,348,736 | 199 / 69,931 | 3,684 × 3,929 | 410,795 / 25,566,114 | 358 / 125,644 |
| 6 | 4,877 × 5,195 | 184,100 / 9,767,943 | 26 / 9,225 | 3,518 × 3,836 | 149,912 / 9,383,069 | 41 / 14,525 |
| 7 | 9,977 × 9,607 | 3,441,510 / 179,588,959 | 4 / 1,420 | 7,868 × 7,501 | 2,823,826 / 176,011,075 | 9 / 3,195 |
| 7 | 8,889 × 9,195 | 258,993 / 13,264,988 | 0 | 6,657 × 6,963 | 215,806 / 13,174,175 | 0 |
| 8 | 9,883 × 10,226 | 86,594 / 4,306,549 | 0 | 7,737 × 8,082 | 58,956 / 3,416,329 | 0 |
| final | 252 × 606 | 281 / 93,441 | | 247 × 601 | 273 / 93,409 | |

Each round has the same rows to be reduced and the same columns without a known pivot in both
releases, except the 3 and 2 pairs below. 0.12.0's matrices are smaller only in reducer rows and
their columns: 7,138 against 9,244 at degree 7.

## 4. Where the difference comes from

Each change was switched off by an environment variable in a scratch copy of the counting build.
The copy is not in the repository and was used for this section only. `mq-random-10` at GF(32003),
forward and new-pivot and final:

| arm | forward | new-pivot | final |
|---|---:|---:|---:|
| 0.12.0 `--signature-f4 0` | 4,356,572 / 272,833,237 | 2,488 / 783,500 | 273 / 93,409 |
| − `reduce_tails_by_linear_elements_p` | 5,636,890 / 277,138,844 | 2,488 / 783,500 | 281 / 93,441 |
| − the dense branch | 5,637,205 / 277,234,532 | 2,089 / 644,764 | 281 / 93,441 |
| − `fr_find_reducer`, `sort_input_generators` | 5,322,116 / 279,622,575 | 2,089 / 644,764 | 281 / 93,441 |
| − the product-criterion rule | 5,355,643 / 281,362,264 | 2,089 / 644,764 | 281 / 93,441 |
| 0.11.0 | 5,344,937 / 280,568,561 | 2,089 / 644,764 | 281 / 93,441 |

1. **`reduce_tails_by_linear_elements_p` (`f4.c`, called from `run_f4` after each update).** Once
   the basis holds a linear element, the terms its lead variable divides are replaced in the other
   elements. The input here has one, a multiple of `x10 + c`. The monomials divisible by `x10`
   leave the matrices and take their reducer rows with them: 22.7% of the forward applications,
   which are short, and 1.55% of the forward products. It also accounts for the whole difference
   in the final reduction, 247 × 601 and 273 / 93,409. This work is outside the linear algebra and
   is not counted. `substitute_linear_generators_p` changes nothing on this row.
2. **The dense branch of `exact_sparse_linear_algebra` (`la_ff_common.c`).** Where the rows to be
   reduced hold at least half as many nonzeros as their block on the columns without a known
   pivot has entries, 0.12.0 reduces them by the known pivots
   only (`sparse_AB_CD_linear_algebra`), echelonizes the dense remainders
   (`exact_dense_linear_algebra`) and interreduces them (`interreduce_dense_matrix`). A remainder
   whose lead column is free becomes a pivot without being reduced by the pivots found before it,
   which 0.11.0's forward pass does. That reduction moves into the interreduction: +399
   applications and +138,736 products in `new-pivot`, −315 and −95,688 in `forward`. It takes the
   six rounds from degree 6 on. The first four take the sparse branch, and there 0.12.0's
   dense-block interreduction counts the same as 0.11.0's sparse one.
3. **`fr_find_reducer` (`symbol.c`).** 0.11.0's `find_multiplied_reducer` takes the first basis
   element whose lead monomial divides the column. 0.12.0 takes one of the shortest, and among
   those the one whose multiple adds the fewest new monomials. On this row that is 5.9% more
   forward applications and 0.85% fewer forward products. **`sort_input_generators` (`f4.c`)**
   enters the generators by decreasing lead monomial, which changes which element is first. The
   two were switched off together, by taking the first divisor in basis order.
4. **The product-criterion rule in `remove_pairs_by_new_elements` (`update.c`).** An old pair is
   also removed where its lcm is the lcm of a new pair that has coprime lead monomials. msolve's
   own statistic moves from 31,890 pairs removed by Gebauer–Möller to 31,895: 3 fewer pairs at
   degree 7 and 2 fewer at degree 8.

With changes 1 to 3 off, the seven calls of degrees 2 to 6 and the final reduction count exactly
as 0.11.0 in every phase, at GF(32003) and at 2³¹ − 1. With change 4 off as well, every round
selects as many pairs as 0.11.0. The last three rounds then still differ: the first degree-7
matrix has 10 more reducer rows, and the forward products of the three are 0.40% above 0.11.0's
(0.28% of the run's). **That residual is not attributed.**

On the other two rows the same switches were checked less far, and change 3 does not split the
same way. With changes 1 and 2 off, `new-pivot` and `final` equal 0.11.0's on both. With the
first divisor taken as well and `sort_input_generators` left on, `forward` is within 0.14% in
applications and 0.05% in products on `katsura-9`, and within 8 applications and 69 products on
`cyclic-7`, where 22 of 27 calls are identical. With `sort_input_generators` off too, which is
the arm that reproduces 0.11.0 on `mq-random-10`, the forward products are 5.4% and 7.8% above
0.11.0's. So the generator order 0.11.0 works in is not recovered by one switch on every row, and
the small differences left on these two rows are not attributed. The reducer choice has no fixed
sign: against the first divisor it lowers the forward products by 0.85% on `mq-random-10` and
1.34% on `katsura-9`, and raises them by 0.95% on `cyclic-7`.

## 5. The stable sort stays

0.12.0 still sorts with `sort_r` and `qsort` and its comparators still have ties. Built with the
platform's sort, the conventional arm on `mq-random-10` at GF(32003) counts 4,363,910 /
272,989,561 forward against 4,356,572 / 272,833,237 with the stable sort, for the same basis. The
signature rounds count the same either way (89,231,554). That glibc's order gives the stable
sort's counts is #1352's result for 0.11.0. It was not checked for 0.12.0: no Linux host was used.

## 6. Not done

- No count was taken on the bench host, and none through the lip6 tarballs.
- `-l 1` and the probabilistic variants are not counted in either tree. Over GF(2), GF(16),
  GF(256), QQ and ZZ nothing is counted.
- The 0.28% residual of §4, and the split inside change 3 on `katsura-9` and `cyclic-7`.
- No run checked enters the heap kernel, so that counter is unchecked (§2).
- The three-arm recount against Zeebra is #2257's.

## 7. Reproducing

On this Mac, from a GitHub tag archive (a lip6 tarball is already configured and skips
`autogen.sh`). libtool drops `-Xclang` from link lines, so the OpenMP flags go in `CPPFLAGS`:

```sh
cd msolve-0.12.0 && ./autogen.sh
./configure CFLAGS="-O3 -g0" \
  CPPFLAGS="-Xclang -fopenmp -I/opt/homebrew/include -I/opt/homebrew/opt/libomp/include" \
  LDFLAGS="-L/opt/homebrew/lib -L/opt/homebrew/opt/libomp/lib -lomp"
make -j8                      # once, so the copy only rebuilds what the edits touch
python3 -I tools/external/msolve-count.py msolve-0.12.0 <fresh dir>     # the same for 0.11.0
DYLD_LIBRARY_PATH=<fresh dir>/src/neogb/.libs <fresh dir>/.libs/msolve \
  -f mq10-32003.ms -o out -t 1 -g 2 -l 2 -v 2 --signature-f4 0 2>&1 | grep -o 'ZB_COUNT.*'
```

The inputs are `examples/msolve_gap.rs --characteristic P --write-input FILE` for `mq-random-10`
and `examples/small_prime_work.rs --field gf32003 --name ROW --write-input FILE`
(`--features research-work`) for the other two.
