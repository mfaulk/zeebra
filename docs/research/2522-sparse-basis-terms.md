# Basis terms kept as sparse keys on a wide ring (#2522)

**Verdict:** adopted. On rings past 32 variables, conventional F4's basis keeps its terms as sparse keys and coefficient runs (`F4Reduction::sparse_basis_terms`, on in `recommended` and `conventional`). On the Poseidon2 AIR chain at 8 workers this takes the call to 1.49, 1.60, 1.47 and 1.68 times main at heights 1 to 4, with digests unchanged. Peak memory falls by 3–11% at heights 1, 2 and 4. Height 1 drops to 176 ms, under msolve's 200 ms F4 clock from #2629's job. The narrow guards are inside the 1.02 gate (worst: Cyclic-5 at 0.989) once a regression found in the first candidate was fixed (§3). #2590's guard protocol had not merged, so the 1.02 gate applies.
**Measured at:** main `d9fdab76aff470810d9427180896659599e1291e` against candidate 1 `e182f99b6933c87ad6fe1f55a170ff9fa1d1c5aa` (tag `measured/2522-sparse-terms-1`) and candidate 2 `c4907dddc5d95688f5dde39ef65529cf25d752cd` (tag `measured/2522-sparse-terms-2`). Candidate 2 is the PR's code except for one later fix: the batch whose closure outgrows the keys now reads a spilled copy, where candidate 2 panicked. That path runs once per run at most, never on the rows measured here, and costs a narrow ring one branch per batch. Main's `src/grobner/f4` has not changed since `d9fdab76`. Candidate 2 differs from candidate 1 by `shifted_terms`, debug checks, tests and lint. `m34_matrix` was built `--release --locked -j24` from a `git archive` of each commit into an empty target directory, with `RUSTC_WRAPPER="" CARGO_INCREMENTAL=0`, under `tools/bench-job build-lock`. Binaries: main `a59135f05a4660fa…`, candidate 1 `b741d7ccac4f2536…`, candidate 2 `ca3edc87eaa31fb5…`. Z0 is v0.12.0's pinned binary (`a4b53f905b4ed8bc…`).
**Machine and mode:** the bench host (Threadripper PRO 5995WX), 2026-12-30. `tools/bench-job` dev jobs `0b39047045af` (main, candidate 1, Z0) and `014b50a0918a` (main, candidate 2), unattended, CPUs 8-23, 8 workers, beside other sessions. Arms were interleaved with the order rotated, 9 repetitions. The ratios are paired per repetition and are the result; every wall figure is a development figure.
**Records:** [`research/2522-sparse-basis-terms/`](../../research/2522-sparse-basis-terms/README.md) (`ab.jsonl.gz`, the manifest, `ab.py`, `ab_manifest.py`).
**Issues:** #2522 (M48 package W, `docs/MILESTONE-PRODUCT-RATE.md` §3), #2629 (the split that points here, `m48-w-air-small-heights.md`).

## 1. What changed

On a ring past 32 variables, the sparse closure (#1939) already holds every basis element's terms as support keys: at most eight (variable, exponent) pairs packed into 32 bytes. Before this change, the basis held each term twice, once as a key and once as a full-width `Monomial<N>`. That monomial is 1.3–4.8 kB at heights 1–4, against a mean of 2.6 nonzero exponents per term.

`F4Reduction::sparse_basis_terms` keeps only the keys and a coefficient run:

- **Setup** reads each input monomial once into keys, sorts each element on the keys under the order (lex, glex and grevlex compare on keys alone), makes it monic and drops duplicates. It no longer writes the monic `MultivariatePolynomial` copies, `MonicBasis::new`'s full-width terms, or the separate key index.
- **Extraction** forms one key per matrix column that a new row reads. It no longer writes each row's full-width terms.
- **Construction** reads coefficients from the run, and symbolic preprocessing reads the keys as before.
- **Full width** is written only for leads, for the output, for an observer that reads the basis (`BatchObserver::reads_basis`, true by default), and when a term does not fit a key. A term in more than eight variables, or with an exponent above `u16::MAX`, moves the basis to full width for the rest of the run, exactly where the sparse closure already gave up. In the batch where that happens, the full-width closure reads a spilled copy of the basis.

The basis, the pairs and every counter are identical with the option on and off. `tests/options.rs` checks this at 1 and 4 workers under grevlex and glex, on narrow, chain, wide-term and outgrowing systems. The unit tests in `tests/symbolic.rs` check setup, appends and the move to full width against `MonicBasis::new`.

Candidate 2 (sparse input in `src/poly`) was not built. #2629 puts the setup cost inside the call, and the input conversion happens outside it, so candidate 2 would shorten work the call does not time.

## 2. The A/B

The time is `call_ns`. A cell is the median, over repetitions, of main's call divided by the candidate's in the same repetition, leaving out any attempt the session verdict flagged. Job `0b39047045af` flagged 1 of 198 attempts.

| Row | main ms | candidate 1 ms | ratio | range | pairs | peak GiB, main → candidate | one digest |
|---|---:|---:|---:|---|---:|---|---|
| AIR chain height 1 | 262 | 176 | **1.487** | 1.472 to 1.502 | 9 | 2.31 → 2.23 | yes |
| AIR chain height 2 | 1,010 | 632 | **1.600** | 1.593 to 1.621 | 9 | 8.37 → 7.71 | yes |
| AIR chain height 3 | 2,046 | 1,394 | **1.469** | 1.451 to 1.492 | 9 | 14.68 → 14.68 | yes |
| AIR chain height 4 | 4,186 | 2,504 | **1.675** | 1.659 to 1.680 | 9 | 31.63 → 28.26 | yes |

Against Z0 (v0.12.0) in the same job the ratios are 1.469, 1.623, 1.406 and 1.650.

Candidate 2 changes nothing on this path: `shifted_terms` serves only the full-width closures, which a basis that stores keys never runs. Job `014b50a0918a` agrees. Its session verdict flagged 41 of 162 attempts and voided the session as a timing session, mostly on the AIR rows. Over all nine repetitions, flagged ones included, it reads 1.483, 1.589, 1.478 and 1.683.

#2629 measured height 1's call at 264 ms against msolve's 200 ms F4 clock at 8 workers, and height 2's at 1,049 ms against 1,090 ms. At 176 ms and 632 ms, both heights are now ahead of msolve's F4 clock: the M48 Successful line, on a development read taken in a different job from msolve's. The setup share #2629 named is most of the gain at height 1: 55 ms of setup and 26 ms of extraction wrote full-width terms there.

## 3. Narrow rings

| Row | main ms | candidate 1 | candidate 2 ms | candidate 2 ratio | range | pairs |
|---|---:|---:|---:|---:|---|---:|
| Katsura-7, M31 | 3.17 | 0.974 | 3.17 | 0.996 | 0.934 to 1.036 | 9 |
| Cyclic-5, M31 | 1.33 | 0.980 | 1.34 | 0.989 | 0.979 to 1.003 | 9 |
| Cyclic-7, M31 | 76.45 | **0.890** | 76.98 | 0.993 | 0.989 to 1.002 | 7 |
| Katsura-12, BabyBear | 360 | 0.997 | 357 | 1.014 | 1.005 to 1.024 | 7 |
| dense MQ-20 (planted, seed 20), M31 | 6,822 | 0.997 | 6,827 | 0.999 | 0.989 to 1.025 | 9 |

Candidate 1 lost 11% on Cyclic-7 (0.883 to 0.895 over 8 pairs), on a ring that never stores keys. Its `shifted_terms` took two optional iterators, chained and flattened, so that one function could shift both forms. Every full-width symbolic closure reads that iterator once per term. Candidate 2 puts back the bare map. A basis that stores keys never reaches those closures, because F4 spills it to full width first. That restores Cyclic-7 to 0.993. Every guard in candidate 2 is at or above 0.989, inside the 1.02 gate, and every digest matches main's.

## 4. Budget

Job `0b39047045af` used 0.52 P620 child-wall hours and `014b50a0918a` used 0.37. With #2629's 0.22, package W has used 1.11 of its 8 hours.
