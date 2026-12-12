# Row coefficients that duplicate a basis element's, and what holds the library's peak (#1415, step 1)

**Verdict:** superseded by [the reducer-row coefficient re-count and adoption](m37-reducer-row-coefficients.md).

**Status:** M37 package D, the count before the prototype. **No-go for steps 1–3 on their own; go
if the returned basis stops being a hash map first (#1342).**
**Measured at:** `e69e49aa` (tag `measured/1415-count`): `origin/main` at `41a6f456`, after #1310
and #1341, plus two harness-only commits to `examples/sig_f4_study.rs`. Built with `--release`
(thin LTO, 16 codegen units) and `--features research-sigf4` for the sampled runs (sha256
`84ac76415825b9a1…`), `--features research-reuse` for the counts (`3e29f054ee322e6b…`).
**Modes.** Counts (entries, columns, bytes as lengths times a `size_of`) are deterministic and are
what the verdict rests on. Every resident-memory figure is **development mode**: one process
pinned to one unreserved CPU (50) of the bench host on 2026-12-01, other agents building beside
it, `VmRSS` read every 20 ms, three runs a row. No clock is reported.
**Rows.** Eco-13, Chandrasekhar-H 13 and Katsura-12 at 2⁶⁴ − 353 (`wide64`), one worker: the
inputs and the field of [`m35-gap-profile.md`](m35-gap-profile.md) §4, with the same input and
basis digests. `GradedEngine::Adaptive` routes all three to the signature engine, serial cascade.
**Evidence:** [`research/1415-row-coefficient-count/`](../../research/1415-row-coefficient-count/README.md).
**Plan:** [`MILESTONE-PRIME-FIELD-THROUGHPUT.md`](../MILESTONE-PRIME-FIELD-THROUGHPUT.md) §4 and §6.

## Summary

1. **The peak today** is 417, 1,306 and 187 MiB on Eco-13, Chandrasekhar-H 13 and Katsura-12:
   110, 117 and 130 bytes per basis term, down 19%, 43% and 32% from the M35 profile.
2. **The duplication is real.** The reducer block of the batch at the signature phase's largest
   moment is 116, 355 and 79 MiB at 16 bytes per entry, half of it coefficients copied from basis
   elements: 58, 178 and 39 MiB, which is 14%, 14% and 21% of the peak.
3. **Every batch has at most 2¹⁶ columns** on all three rows (widest 28,531), and so does final
   interreduction's matrix.
4. **Steps 1–3 cut the signature phase's largest moment by 23–37%, and the library's peak by
   23%, 8% and 10%.** On Chandrasekhar-H 13 and Katsura-12 a second moment sits just under the
   first: the end of final interreduction, where the matrix and the returned basis are both held.
   The returned polynomials are hash maps at 99–122 bytes per term (1,101 MiB on
   Chandrasekhar-H 13). The `--id-terms` arm shows that floor directly: it halves the signature
   phase on Chandrasekhar-H 13 (1,302 → 676 MiB) and leaves the peak at 1,306.
5. **D's rule** (a cut of at least 20% on two of three rows) is met on one row. With the output
   as a vector of terms as well, the count gives 23%, 25% and 35%: three of three. Neither change
   reaches the rule alone.

## 1. Method

- **Sampling** is `research/1272-m35-gap-profile/profile.py`, unchanged: the solver's `VmRSS`
  from the pid in the wrapper's child list. Final interreduction is the call's last stage, so its
  clock splits the series; what follows the call is the harness's digest and is not the library's.
- **Counts** come from #1198's per-batch census, which `sig_f4_study --tail-store` now exposes:
  each batch's columns, its target and reducer entries as built, the basis' terms after it and
  the bytes its elimination charged. No counter was added to the engine.
- **Sizes.** A row entry is `(u32, F)`: 16 bytes at an 8-byte `F`. A stored term is 72 bytes at 13
  variables and 64 at 12 (monomial, coefficient, hash). A returned polynomial is a
  `HashMap<Monomial, F>`: 8 slots per 7 of capacity, each 64 or 56 bytes and a control byte.
- **Three moments** are counted (`count.py`):
  - *signature phase*, per batch: the basis before it, the pending queue, the two pivot maps, a
    workspace and the batch's rows, first with the finished rows and then with the new elements
    stored, which is when `finish_batch` returns with the rows still held;
  - *matrix built*: the signature basis and final interreduction's matrix, before #1293's release;
  - *sweep done*: the matrix and the whole returned basis.
- **A step** reprices entries. Step 1: 12 bytes. Step 2: a reducer row keeps no values, 8 bytes.
  Step 3: a 2-byte column. All three: 2 bytes per reducer entry, 10 per target or finished entry.
  The interreduction matrix takes steps 1 and 3 only (§3).

## 2. The peak, and the moment that sets it

| Row | Basis terms | Sampled before interreduction | Sampled inside it | **Library peak** | Bytes per basis term | M35 (`28b86c21`) | grobx (#1163, quoted) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Eco-13 | 3,989,722 | 416 MiB | 416–417 MiB | **417 MiB** | 110 | 517–520 MiB | 114 MiB |
| Chandrasekhar-H 13 | 11,684,789 | 1,302 MiB | 1,305–1,306 MiB | **1,306 MiB** | 117 | 2,309 MiB | 773 MiB |
| Katsura-12 | 1,508,775 | 186–187 MiB | 187 MiB | **187 MiB** | 130 | 276 MiB | 114 MiB |

The library is at 3.7×, 1.69× and 1.64× grobx's process peak, against 4.5×, 3.0× and 2.4×. The
process high-water mark (417, 1,811, 244 MiB) is the harness's digest text on the last two rows.

Counted moments against the samples, in MiB. The `--id-terms` arm (#1240: 12 bytes per stored term)
is here because it lowers the signature phase and so shows the interreduction moment alone.

| Row | Signature phase, counted (batch) | Sampled | Matrix built, counted | Sweep done, counted | Sampled inside interreduction |
|---|---:|---:|---:|---:|---:|
| Eco-13 | 398 (18 of 27) | 416 | 306 | 214 | 416–417 |
| Chandrasekhar-H 13 | 1,319 (11 of 14) | 1,302 | 988 | 1,286 | 1,305–1,306 |
| Katsura-12 | 174 (10 of 12) | 186–187 | 116 | 164 | 187 |
| Eco-13, `--id-terms` | 204 | 228–229 | 78 | 214 | 230 |
| Chandrasekhar-H 13, `--id-terms` | 663 | 676 | 319 | 1,286 | **1,306** |
| Katsura-12, `--id-terms` | 101 | 114–116 | 42 | 164 | **175–177** |

- The count is within −7% to +1% of the sample at the signature phase in the default arm (−12%
  to −2% under `--id-terms`) and within −7% to −2% at the end of the sweep (the two bold cells,
  where that moment stands alone).
- **Chandrasekhar-H 13 has two peaks 4 MiB apart.** The signature phase reaches 1,302 MiB; the
  sweep then ends at 1,306 with the signature basis already released. `--id-terms` takes 626 MiB
  off the first and nothing off the second.
- **Katsura-12** is the same shape with 10–12 MiB between them. **Eco-13** is not: its reduced
  basis keeps 1,465 of 3,720 elements, so the end of the sweep holds half the signature phase.

What the sweep's end holds, counted:

| Row | Matrix, 16 B per entry | Returned basis, terms | Its hash maps (bytes per term) | The same terms as a vector |
|---|---:|---:|---:|---:|
| Eco-13 | 29 MiB | 1,562,082 | 182 MiB (122) | 95 MiB |
| Chandrasekhar-H 13 | 178 MiB | 10,715,470 | 1,101 MiB (108) | 654 MiB |
| Katsura-12 | 23 MiB | 1,481,345 | 140 MiB (99) | 79 MiB |

M35 priced the output at 56–64 bytes per term. It is 99–122: a map's slot count is a power of two.

## 3. Duplicated coefficients

A reducer row is built by `Terms::entries`, which copies the element's coefficients in term order
beside the column of each, so every reducer entry's 8-byte value is a copy. Counts at the batch of
the signature phase's largest moment:

| Row | Batch | Columns | Reducer rows | Reducer entries | Target entries | Reducer block | **Duplicated coefficients** | Share of the peak |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eco-13 | 18 | 20,566 | 18,325 | 7,618,530 | 323,787 | 116 MiB | **58 MiB** | 13.9% |
| Chandrasekhar-H 13 | 11 | 27,798 | 19,529 | 23,285,891 | 2,343,393 | 355 MiB | **178 MiB** | 13.6% |
| Katsura-12 | 10 | 10,779 | 8,688 | 5,173,529 | 159,933 | 79 MiB | **39 MiB** | 21.0% |

Reducer entries are 91–97% of a batch's entries. A target row as built is also a copy (1–18 MiB
of coefficients here) until it is reduced; the issue's step 2 names reducer rows and the model
follows it.

**Final interreduction.** #1310 left one row per seed. The matrix is 1,880,599, 11,684,789 and
1,492,182 entries, so 14, 89 and 11 MiB of coefficients. On Chandrasekhar-H 13 and Katsura-12 it
has no reducer multiple at all: 8,191 and 1,050 rows, one per reduced-basis element. Eco-13 has
3,676 multiples among 5,141 rows. These are a second copy only while the matrix is being built:
the other copy is the signature basis, which #1293 releases before the sweep. A row that read its
element's coefficients would keep that basis alive through the sweep, at 64–72 bytes per term in
the default layout to save 8 per entry. **Step 2 therefore does not apply there** unless
coefficients are stored apart from monomials, which is #1240's layout and not counted here.

## 4. Batches with at most 2¹⁶ columns

| Row | Batches | Widest | At most 2¹⁶ columns | Share of batches | Share of row entries | Interreduction columns |
|---|---:|---:|---:|---:|---:|---:|
| Eco-13 | 27 | 20,755 | 27 | 100% | 100% | 7,189 |
| Chandrasekhar-H 13 | 14 | 28,531 | 14 | 100% | 100% | 16,383 |
| Katsura-12 | 12 | 10,779 | 12 | 100% | 100% | 3,098 |

Step 3 applies everywhere on these rows. Chandrasekhar-H 14's widest batch is not counted here.

## 5. What each step removes

Counted MiB off the peak, and that as a share of the sampled peak. A step removes nothing once
another moment holds the peak, which is why the columns do not add.

| Row | Counted peak | Step 1 | Step 2 | Step 3 | Steps 1 and 2 | **Steps 1–3** | What then holds the peak |
|---|---:|---:|---:|---:|---:|---:|---|
| Eco-13 | 398 | 30 (7.3%) | 58 (13.9%) | 15 (3.6%) | 86 (20.6%) | **96 (23.0%)** | the last batch, at 302 |
| Chandrasekhar-H 13 | 1,319 | 77 (5.9%) | 33 (2.5%) | 49 (3.7%) | 77 (5.9%) | **99 (7.6%)** | the end of the sweep |
| Katsura-12 | 174 | 16 (8.3%) | 10 (5.3%) | 10 (5.4%) | 16 (8.3%) | **18 (9.8%)** | the end of the sweep |

By moment, with all three steps, and with the returned basis priced as a vector of terms (one
slot each, #1342's ceiling):

| Row | Signature phase | With steps 1–3 | Its cut alone | Sweep done | With steps 1 and 3 | With a vector output too | **Cut by a vector output alone** | **Cut by both** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Eco-13 | 398 | 302 | 96 (23.0%) | 214 | 203 | 117 | 0 | **96 (23.0%)** |
| Chandrasekhar-H 13 | 1,319 | 994 | 324 (24.8%) | 1,286 | 1,219 | 772 | 0 | **324 (24.8%)** |
| Katsura-12 | 174 | 104 | 70 (37.4%) | 164 | 156 | 95 | 0 | **66 (35.4%)** |

- Step 2 is the largest single step where the signature phase holds the peak: 8 of the 14 bytes
  the three take from each 16-byte reducer entry.
- A vector output alone moves no peak, since the signature phase stays where it is. The two
  changes are complements on Chandrasekhar-H 13 and Katsura-12.
- With `--id-terms` as the baseline the end of the sweep holds the peak on all three rows. Steps
  1–3 then remove 5% (the matrix only), a vector output 4%, 34% and 34%, and both 42%, 39% and 39%
  (`tables.md`).

## 6. Verdict against D's rule

**No-go as a prototype on its own.** Steps 1–3 reach 20% on Eco-13 only (23.0%; 7.6% and 9.8% on
the other two). The sample agrees without the model: `--id-terms` removes more from the
signature phase than steps 1–3 would, and the peak moves by 0 MiB on Chandrasekhar-H 13 and
10–12 MiB on Katsura-12.

**Go once the returned basis is no longer a hash map.** With #1342's output the same steps count
23.0%, 24.8% and 35.4%. The margin on Chandrasekhar-H 13 is 4.8 points, about the model's error.
So #1342 goes before #1415's memory read, or the two are read together; the plan's package D
lists them in the other order.

## 7. Not measured, and uncertain

- **Resident memory is not live bytes.** The allocator keeps freed pages, and the count's
  agreement with the sample (−7% to +1%) is the only evidence that a counted cut becomes a
  resident one. The prototype's own read decides.
- **The pending queue is priced at its longest** (23, 130 and 1 MiB) in every batch, since no
  statistic says which batch that was. The signature-phase figures are upper bounds by at most
  that.
- **Wall is not read.** A row without values reads coefficients at a 64–72-byte stride through
  the element's terms in the default layout, against 16 today. Whether that stays within the
  issue's 1.02× is the prototype's question.
- **The baseline is not A's.** #1424 fixes the memory baseline in publication mode; these are
  development-mode samples.
- **The 2¹⁶ share is these three rows'.** No 14-variable row and no other family was counted.
- **Conventional F4's `SparseRow`** (`(usize, F)`, 16 bytes even for a 4-byte `F`) is not on these
  rows' route and is not counted.

## Instrument retired

The research features this note names (`research-reuse`) left the tree in #1303. `6f22e1e7` is the
last commit that carried it; build from there to rerun a figure that needs one.
