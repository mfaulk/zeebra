# Why the inlining candidate lost Noon-9, and two placements that do not (#1630)

**Verdict:** adopted. The inlining passed the off-arm rule and entered M40 Z0 ([M40 disposition](../MILESTONE-SERIAL-STAGES.md#13-integration-report-1657)).

**Measured at:** candidates `0a004375` (tag `measured/1630-pinned`) and `53ee1ad4` (tag
`measured/1630-no-mask`); `main` at `873b783e`; M39's Z0 `6cf14a21` (tag `measured/1605-z0`);
the placement variants of §2 are `4851f729` with `#[inline]` marks added by
`research/1630-noon9-placement/variants.py`; `dc792392` (tag `measured/1626-inline`) is #1626's
binary. Every binary is `m34_matrix --engine adaptive` at one worker, built `--release --locked`
from a `git archive` in an empty target directory with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`.
Counts are exact. **Every ratio here is indicative**: one pinned CPU a row, arms interleaved, on
the bench host with no reservation and other agents compiling, 2026-12-05. None is the off-arm
read, which is a bench job (§5). Scripts and records:
[`research/1630-noon9-placement/`](../../research/1630-noon9-placement/README.md).

**Result.** `dc792392` lost Noon-9 to one of its marks, the one on `signature::mask`. It puts
`Engine::reject_by_syzygy` out of line, and the signature each query is about is then stored and
reloaded. The product's mark costs a second caller, `MonomialTable::intern_times`, the same way,
which is 1.4% more instructions on dense MQ-11. With both callers kept inline the candidate reads
0.94 of Z0 on Noon-9 and Noon-10 where `dc792392`'s marks read 1.00 and 0.98, and keeps the gain
at 12 variables.

## 1. What the marks move

`research/1630-noon9-placement/symbols.py`: the variable counts at which two callers are
functions of their own. Both are inlined at every count in Z0 and in `main`.

| Binary | `reject_by_syzygy` out of line | `intern_times` out of line |
|---|---|---|
| Z0, `main` | never | never |
| Product marked | never | 6 to 21 |
| Product, quotient and mask marked | 8 to 16, 24 to 26 | 6 to 21 |
| All of `dc792392`'s marks, and `dc792392` itself | 8 to 16, 24 to 26 | 6 to 21 |
| `53ee1ad4`, `0a004375` | never | never |

- An `#[inline]` function is inlined into its callers in the crate's own optimization, before
  ThinLTO. The caller is larger by the time it is itself considered for inlining, and is left out.
- The leaves themselves were never the question at 9 variables: Z0 has the product, the quotient
  and the mask inline there (`chain.py callsites`, #1626 §3).

## 2. Noon-9, by mark

Retired instructions over the whole process, and the solve's time against Z0 or `main` in the
same interleaved run:

| Marks on `4851f729` | Instructions, Noon-9 | Noon-9 ÷ Z0, 15 repetitions |
|---|--:|--:|
| none (`main`) | 23.644 G | 0.999 (0.984–1.011) |
| product | 23.451 G | 0.957 (0.949–0.995), 11 repetitions |
| product, quotient | 23.451 G | 0.960 (0.951–0.963) |
| product, quotient, forwarders, `times` | 23.450 G | 0.965 (0.953–0.975) |
| product, quotient, mask | 23.201 G | 1.003 (0.993–1.022), 11 repetitions |
| all five, as `dc792392` | 23.200 G | 1.002 (1.000–1.018) |
| all five, `reject_by_syzygy` pinned inline | 23.502 G | 0.959 (0.954–0.969) |

- **The mask's mark is the loss.** Every variant with it and without the pin is at 1.00. Every
  variant without it, or with the pin, is at 0.96. It retires 250 M fewer instructions and takes
  more cycles, which is what #1626 saw.
- **Why.** Out of line, `reject_by_syzygy` is the mask and a call to `covering_masked`. Its
  `&Signature` argument has to be in memory. At its two call sites in `Engine::batch`, the
  selection query and the pair-creation query, the signature is copied to a stack slot with a
  32-byte store, and at pair creation it is a product stored and reloaded once already. The callee
  opens with a 32-byte load of that slot. Inlined, as in Z0, the mask is computed from registers.
- A cycle profile of the last two rows (`perf record -e cycles:u`, one run each, 16.7 k samples):
  `reject_by_syzygy` is 401 samples out of line and `batch` is 71 samples lighter for it. That is
  2% of the process and about 5% of the solve.
- **The product's mark is a gain at 9 variables,** though the product was inline there already.
  In `main` it is inlined late, into a caller that is already optimized, and its operand is
  rebuilt from nine 4-byte stack slots with `vpinsrd`. Marked, the operand stays in registers:
  `batch` is 964 samples in `main` and 630 with the product's marks.
- On #1626's code the two effects netted to 1.024. On today's `main` they net to 1.00.

## 3. Dense MQ-11, the second caller

| Binary | Instructions, dense MQ-11 | ÷ Z0, 21 repetitions |
|---|--:|--:|
| `main` `873b783e` | 21.599 G | 1.004 (1.001–1.014) |
| all five marks on `4851f729` | 21.900 G | 1.017 (1.012–1.021) |
| `53ee1ad4` | 21.624 G | 1.004 (0.996–1.007) |
| `0a004375` | 21.625 G | 0.997 (0.989–1.009) |

- With the product's body in it, `MonomialTable::intern_times` is left out of line. It is called
  once a term of every matrix row, and dense MQ has the most terms a row: 1.4% more instructions.
- `intern_times` already carried `#[inline]`. Both candidates make it `#[inline(always)]`.
- `dc792392` read 1.000 on this row against Z0 in #1626, where `main` read 1.008. The cost is
  the same instructions against either; today's `main` leaves no room for it under 1.01.

## 4. The two candidates

- **`53ee1ad4`, no mask.** The product, the quotient, the `impl_mul_variants!` forwarders and
  `Signature::times` are `#[inline]`; `MonomialTable::intern_times` is `#[inline(always)]`;
  `signature::mask` is as in `main`, so it is still out of line from 13 variables and wherever a
  build's partitioning puts it.
- **`0a004375`, pinned (recommended).** The same, and `signature::mask` is `#[inline]` with
  `Engine::reject_by_syzygy` `#[inline(always)]`. The mask is then inline up to 16 variables, as
  in `dc792392`, and no longer the optimizer's choice a build.

Out-of-line call sites in the signature engine, smallest variable count
(`research/1630-noon9-placement/callsites.txt`):

| Binary | Product | Quotient | Mask |
|---|--:|--:|--:|
| `main` | 12 | 12 | 13 |
| `53ee1ad4` | 18 | 15 | 13 |
| `0a004375` | 18 | 15 | 18 |

Each arm ÷ M39's Z0 on the six rows of `research/1602-main-vs-z0/chain.py`, BabyBear, median of
the per-repetition ratios and a paired-bootstrap 95% interval, above 1 slower. Z0's seconds are
under load and are not figures.

| Row | Repetitions | Z0 (s) | `main` | all five marks | `53ee1ad4` | `0a004375` |
|---|--:|--:|--:|--:|--:|--:|
| noon-9 | 21 | 1.010 | 1.009 (0.996–1.018) | 1.004 (0.999–1.012) | 0.942 (0.929–0.956) | 0.936 (0.931–0.952) |
| noon-10 | 7 | 7.108 | 1.009 (0.967–1.013) | 0.984 (0.960–1.007) | 0.939 (0.933–0.944) | 0.944 (0.930–0.951) |
| gen-chandrasekhar-h-12 | 9 | 3.581 | 0.776 (0.740–0.790) | 0.735 (0.678–0.742) | 0.708 (0.652–0.714) | 0.711 (0.707–0.715) |
| katsura-12 | 15 | 1.698 | 0.642 (0.628–0.652) | 0.638 (0.630–0.644) | 0.623 (0.601–0.628) | 0.623 (0.604–0.627) |
| eco-12 | 15 | 1.123 | 0.696 (0.691–0.720) | 0.659 (0.648–0.701) | 0.646 (0.634–0.681) | 0.648 (0.642–0.673) |
| mq-full-11-s0 | 21 | 1.024 | 1.004 (1.001–1.014) | 1.017 (1.012–1.021) | 1.004 (0.996–1.007) | 0.997 (0.989–1.009) |

- `main` is at 0.64–0.78 of Z0 on the three rows at 12 variables before any mark: that is M39's
  band. Against `main` the candidates are 0.91–0.97 there and 0.93 on the two Noon rows.
- No row of either candidate has an interval above 1.01 in this read. That is a reason to spend
  the bench job, not its result.
- Basis digests are equal across the five arms on every row.

Off the six rows, each candidate ÷ `main` `873b783e`, read while this branch's test suite was
running on the other cores:

| Row | Variables | Repetitions | `main` (s) | `53ee1ad4` | `0a004375` |
|---|--:|--:|--:|--:|--:|
| BabyBear eco-13 | 13 | 7 | 4.547 | 0.898 (0.846–0.936) | 0.897 (0.847–0.902) |
| BabyBear katsura-13 | 13 | 5 | 6.554 | 0.944 (0.923–1.021) | 0.937 (0.866–1.000) |
| BabyBear gen-chandrasekhar-h-13 | 13 | 5 | 13.456 | 0.904 (0.869–0.952) | 0.960 (0.822–1.080) |
| 2⁶⁴ − 59 noon-9 | 9 | 11 | 1.091 | 0.966 (0.911–0.970) | 0.959 (0.925–0.988) |

- The gain holds at 13 variables and on the 64-bit Noon-9. The intervals are too wide to separate
  the two candidates at 13, where the mask is the one difference between them.

## 5. The off-arm read

Not run here. The candidate is `0a004375`; the binaries below are on the bench host with these
SHA-256 prefixes: Z0 `7131c7610cecd313`, `main` `0356baeadb6b978b`, `0a004375`
`5a50aaaaee425e65`, `53ee1ad4` `95ff34eac8873e35`.

```sh
B=/buildcache/cargo-target/zeebra-1630/bin
python3 research/1602-main-vs-z0/chain.py manifest \
  --inputs /buildcache/cargo-target/zeebra-1573/inputs --agent "$(scripts/agent/zb-claim.sh id)" \
  --job 1630-off-arm --repetitions 15 \
  --arm z0=6cf14a21fa133651f8c22427ee98c29f25cac1fd=$B/m34_matrix-z0 \
  --arm main=873b783efb4ae416a9793f3bd65f28a2979534a6=$B/m34_matrix-m2 \
  --arm pinned=0a0043756758e53d7115c01db3c4a26ee513382e=$B/m34_matrix-k2 \
  --arm no-mask=53ee1ad4f0fdb9cace1037d8a8bef62a8ed670c0=$B/m34_matrix-k1 > 1630-off-arm.json
tools/bench-job submit 1630-off-arm.json; tools/bench-reserve.sh reserve
tools/bench-job run <id>; tools/bench-reserve.sh release
```

- Six rows, four arms, 15 repetitions, one worker: 360 attempts and about 25 bench minutes. With
  the `no-mask` arm dropped, 270 attempts and about 19.
- `main` is an arm so that a row above 1.01 can be told from one `main` already has. Dense MQ-11
  is the row to watch: `main` itself is at 1.00–1.01 of Z0 there.
- Z0's stamp predates #1629, so `bench-job` notes that its `CARGO_INCREMENTAL` is not recorded.
  It was built with `0` (#1626 §1).
- The rule passes if no row's interval for `pinned` lies wholly above 1.01. If `pinned` fails a
  row and `no-mask` does not, `no-mask` is the candidate.

## Limits

- Indicative ratios, as the header says: no reservation, load averages of 8 to 27 during the
  runs, and one row a CCD run side by side. The paired ratios repeated across three runs within
  about 2%; the seconds did not.
- The profiles and the by-mark table are of variants built on `4851f729`. The candidates are the
  same marks committed on `873b783e`, and the two commits between touch no engine code.
- Not read: the F4 engine, which calls the product and the quotient too; 14 to 16 variables;
  above one worker; an incremental build of the candidates.
- The forwarders' mark is in `impl_mul_variants!`, which every field type's multiplication uses.
  `dc792392` has it too and #1626's eight rows did not move for it, but no kernel benchmark was
  run here.
