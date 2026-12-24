# M38 N: symbolic preprocessing at 31 bits, and packed monomial keys (#1569)

**Verdict:** rejected. Packed symbolic keys missed the pinned adoption bar. `SignatureTuning::packed_keys` was removed in M45 (#2277, [`m45-a-baseline.md`](m45-a-baseline.md) §3); `507cd063` is a commit on `main` that still carries it.

**Status:** done, 2026-12-04. **Rejected on the bench host: the switch stays off.** The pinned
read has the call 1.03–1.08× faster on the nine scored rows at 2³¹ − 1, but no family has every
row at 1.05×, and the plan's §6 needs two (§7). Nothing is slower: the 64-bit rows gain
1.02–1.04×, and every digest and work counter is unchanged. §1–§6 are the laptop stage of
2026-12-03, a direction; §7 is the bench host's read and the decision.
**Measured at:** `8d5f10b9` (tag `measured/1569-packed-keys-bench-host`) on the bench host (§7): one `m34_matrix` binary built from a `git archive`
of that commit with `--release --features research-sigf4`
(`profile=release; opt-level=3; lto=thin; codegen-units=16`, `-C target-cpu=x86-64-v3`; sha256
prefix `134a7e779587cbb7`), both arms from it. **Mode:** `tools/bench-job` in **publication mode**
under the exclusive reservation, CPUs 8–23, Threadripper PRO 5995WX, 2026-12-04, one worker, 9
repetitions, arm order rotated. Two sessions: `69b943e3a44d` is **void** (240 of 396 attempts
flagged, 239 by the clock rule); `8f8344e3a02b`, the re-run, is the session read (13 of 306
flagged). Every §7 figure is from the re-run's unflagged attempts unless it says otherwise.
**Measured at, on the laptop (§1–§4):** `a70aa22a` (§1, the stage clocks and the profile; the profile binary adds only
[`profile-patch.py`](../../research/1569-m38-n-symbolic/profile-patch.py), which marks three
functions `#[inline(never)]`) and `1dd2b9e8` (§4, the direction read; binary sha256 prefix
`b25d81747348554d`). Both builds are `m34_matrix` with `--release --features research-sigf4` and
`CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16` (the shipped profile is
fat LTO), rustc 1.95.0, on an Apple M4 Pro laptop (aarch64, 14 cores). One worker, unpinned, one
process at a time, while other agents' builds held the one-minute load average at 5–16. Peak RSS
is not recorded (macOS).
**Data:** [`research/1569-m38-n-symbolic/`](../../research/1569-m38-n-symbolic/README.md).
**Plan:** [`MILESTONE-SPARSE-LANE.md`](../MILESTONE-SPARSE-LANE.md) §2c, §3 (B3), §6 (N's go rule).
**Inputs:** [`m38-31bit-counts.md`](m38-31bit-counts.md) (package A's counts, PR #1577),
[`m37-lane-conversion-count.md`](m37-lane-conversion-count.md) §3,
[`m33-grobx-attribution.md`](m33-grobx-attribution.md) §5.

## Outcome

| Question | Answer |
|---|---|
| Where does the symbolic stage's time go at 2³¹ − 1? | **Interning: 81–91% of the stage** on all four kernel rows. The table probe (`find_or_insert`) alone is 48–56%, the monomial product 10–16%, the rest of the per-term loop 17–18%. The reducer search, the column sort and the handle remap are 1–6% each (§2) |
| The change | `SigF4Options::packed_keys`, off by default: the monomial table keys each monomial by its exponents packed into a `u128`, with a spare bit a variable. A product's key is two keys added; a slot holds the whole key, so a hit needs no monomial product and no exponent compare (§3) |
| Exact? | Ids, batch-local ids and columns are the hashed table's, so every batch, work counter and basis digest is unchanged, checked by tests on the kernel rows' small siblings and on all nine rows read here (§4). Only `signature_metadata_bytes`, which counts the table's bytes, differs |
| Laptop direction | Symbolic stage **0.67–0.80×** on the kernel rows; the call **0.954–0.968×** at 2³¹ − 1 (1.03–1.05×), 0.974–0.978× at 2⁶⁴ − 59, Noon-9 1.000× (§4) |
| Go rule | Not decidable here: it needs #1568's seconds against grobx. On this laptop the stage is 10.8–13.3% of the call on Eco, Katsura and Chandrasekhar-H, so the 10% half of the rule passes here on two families (§1) |
| Prior for adoption | Borderline. The stage would have to be about 20% of the call on the bench host for this cut alone to reach 1.05× on two families (§5) |
| Go rule, on the bench host | **Passed**, by #1568's attribution: the stage is 9.7–19.5% of the call and 2.4–4.1× grobx's on Chandrasekhar-H, Katsura and Eco ([`m38-stage-attribution.md`](m38-stage-attribution.md) §7) |
| **Pinned read** | The stage **0.65–0.81×** and the call **0.930–0.973×** (1.028–1.076×) on the nine scored rows at 2³¹ − 1; Noon 0.986–0.991×; 2⁶⁴ − 59 0.961–0.979×, Noon-9 0.995× (§7) |
| **Adoption** (1.05× on two families, no 64-bit row past 1.02×, digests unchanged) | **Reject.** The guard held and the digests are unchanged, but the gain clause is missed: by family the rows read 1.044–1.057× (Chandrasekhar-H), 1.036–1.045× (Katsura), 1.028–1.043× (Eco), 1.031–1.076× (dense MQ). The switch stays off and the code stays (§7) |

## 1. The stage on the kernel rows

Stage clocks from one `--stages` run of each row at `a70aa22a`, shares of the engine's total:

| Row | Call | Bookkeeping | Symbolic | Elimination | Interreduction |
|---|--:|--:|--:|--:|--:|
| Eco-13 | 4,328 ms | 17.3% | **10.8%** | 66.2% | 5.2% |
| Katsura-12 | 1,106 ms | 2.7% | **13.3%** | 79.9% | 3.4% |
| Chandrasekhar-H 12 | 2,329 ms | 35.1% | **11.7%** | 48.9% | 3.6% |
| dense MQ-12 | 4,674 ms | 1.0% | **8.0%** | 67.2% | 23.5% |

On this laptop the stage is a smaller share than the 15–20% #1414 measured on x86-64 at `942bd421`
(m37 §3), which predates #1407, #1434 and #1415. The bench host's share is #1568's to take.

## 2. Profile

macOS `sample` at 1 ms over one run of each row, the profile binary (§ header), self samples inside
`Engine::symbolic` ([`profile.txt`](../../research/1569-m38-n-symbolic/profile.txt), by
[`subtree.py`](../../research/1569-m38-n-symbolic/subtree.py)):

| Row | Stage, of the call | `find_or_insert` | per-term loop (`View::intern_times`) | `Monomial` product | Interning together | Lead-index walk | Column sort (`MonomialOrder::cmp`) | Handle remap |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| Eco-13 | 10.0% | 48.3% | 16.7% | 16.3% | **81.3%** | 5.7% | 4.2% | 4.2% |
| Katsura-12 | 13.2% | 55.9% | 17.3% | 10.2% | **83.4%** | 3.1% | 3.1% | 5.5% |
| Chandrasekhar-H 12 | 11.6% | 52.7% | 17.7% | 13.9% | **84.3%** | 3.0% | 3.0% | 4.2% |
| dense MQ-12 | 7.7% | 56.2% | 18.4% | 15.9% | **90.5%** | 1.2% | 1.6% | 4.7% |

Under id-backed terms (#1240), a reducer row's term is a run-wide id. Interning it costs three
dependent reads of the table: the source id's 72-byte entry (its monomial and hash), then a home
slot, then the found id's entry, whose monomial is compared exponent by exponent and which holds
the batch stamp and the first-occurrence id. Between them sit a 13-lane monomial product, an
out-of-line call, and the hash add. No other part of the stage is above 6% on any row, so a change
to this stage that does not change interning cannot move the call by more than about 0.6%.

What the profile and A's counts leave as candidates:

- **Fewer lookups**, as grobx does: it takes 21–69% of its matrix rows from the previous round's
  matrix (A §4). Zeebra already has this mechanism as #1075's flat buffer (`AdjacentMode::Flat`,
  `research-adjacent`), an opt-in bench-host candidate whose gated form was rejected on
  2026-12-03. It is not rebuilt here.
- **Cheaper lookups.** #1410 tried prefetching the probe (no gain at `88551677`) and scoped a
  narrower entry. This note takes a third route, which removes work from every lookup instead of
  hiding its latency: the packed key below.

## 3. The change: packed monomial keys

`SigF4Options::packed_keys` (`src/grobner/sigf4/table.rs`; `m34_matrix --packed-keys` on the `sig`
arm). Off by default. Not wired to the dispatcher's signature route.

- **Key.** A monomial's exponents packed into a `u128`, `128 / N` bits a variable (at most 32), the
  top bit of each field spare. The packing is injective, so equal keys are equal monomials.
- **Additive.** While every field is below its spare bit, a product's key is the sum of its
  factors' keys, and the sum's spare bits are set exactly when a field would reach it. A symbolic
  lookup is therefore: read the source id's key (16 bytes, a compact array), add the row's
  multiplier key, test the spare bits, probe. A slot holds the whole key and the id (24 bytes), so
  a hit reads no entry and compares no exponents; the monomial product is computed only on a miss.
- **Batch marks.** Each id's batch stamp and first-occurrence id move from the 72-byte entry to a
  compact `u64` beside the keys.
- **Exactness.** Ids are still assigned in insertion order and the entries still hold each
  monomial and its additive hash, so ids, batch-local ids and the column order are those of the
  hashed table, and so is everything downstream.
- **Fallback.** The first monomial or multiplier that does not pack (an exponent at or above
  2^(bits − 1): 256 at 13 variables, 8,192 at 9) rebuilds the hashed index from the entries and
  drops the packed one for the rest of the run. A run with fewer than four bits a variable (more
  than 32 variables) never packs.
- **Home slot.** Each half of the key is multiplied by its own odd constant before the halves are
  XORed. The first build XORed the halves unmixed, and on Noon-9 (9 variables, 14-bit fields) that
  overlaid one variable's field on another's: its symbolic stage ran at 1.21× and the call at
  1.088× (`runs-unmixed-home.jsonl.gz`). Mixed, Noon-9 reads 0.997× and 1.000× (§4).

Files: `table.rs` (the packed index, the fallback, unit tests), `engine.rs` (the switch reaches the
table; `View::intern_times` takes the packed path once a row), `mod.rs` (the option, a test-only
statistic), `tests.rs`, `examples/m34_matrix.rs`. It shares `table.rs` with #1410 and nothing with
#1570's bookkeeping beyond the option struct.

## 4. Tests and the direction read

**Tests.** `table::tests::test_packed_keys_answer_as_the_hashed_table` drives a packed and a hashed
table through the same random interning, products and batch-local lookups, once staying packed
and once falling back part way, and requires the same ids, batch-local ids, columns, monomials and
hashes. `tests::test_packed_keys_keep_the_batches_counters_and_basis` runs Eco-8, Katsura-7, dense
quadratics in six variables and Noon-5 with the switch off and on and requires the same queued
pairs, the same batches term for term, twenty work counters and the same basis: at a 31-bit (on
and off the lane, Mersenne-31 and BabyBear) and a 64-bit prime, at one worker, design 2 and the
claim cascade, under full terms, and with three bits a variable, where every run falls back part
way. A debug build also asserts, on every packed hit, that the found monomial is the product.

**Direction read.** One binary at `1dd2b9e8`, off and on back to back for each row in a fresh
process, the order alternating by repetition, five repetitions, one worker, `--stages`. Ratios are
on ÷ off, paired by repetition. The digest and every non-time counter `m34_matrix` reports were
identical between the arms on every run.

| Row | Call off | Call on | Call on ÷ off, median [range] | Symbolic off | Symbolic on | Symbolic on ÷ off |
|---|--:|--:|---|--:|--:|---|
| Eco-13 / 2³¹ − 1 | 4,584 ms | 4,175 ms | **0.968** [0.899, 0.989] | 527 ms | 384 ms | 0.737 [0.723, 0.739] |
| Katsura-12 / 2³¹ − 1 | 1,121 ms | 1,078 ms | **0.954** [0.919, 0.993] | 172 ms | 129 ms | 0.761 [0.708, 0.766] |
| Chandrasekhar-H 12 / 2³¹ − 1 | 2,342 ms | 2,296 ms | **0.957** [0.945, 0.985] | 311 ms | 239 ms | 0.761 [0.745, 0.775] |
| dense MQ-12 / 2³¹ − 1 | 4,737 ms | 4,589 ms | **0.962** [0.961, 0.971] | 454 ms | 302 ms | 0.669 [0.661, 0.673] |
| Noon-9 / 2³¹ − 1 | 601 ms | 606 ms | 1.000 [0.992, 1.010] | 274 ms | 277 ms | 0.997 [0.989, 1.018] |
| Chandrasekhar-H 11 / 2³¹ − 1 | 488 ms | 466 ms | 0.967 [0.956, 0.974] | 82 ms | 66 ms | 0.800 [0.798, 0.809] |
| Katsura-12 / BabyBear | 1,094 ms | 1,060 ms | 0.969 [0.966, 0.980] | 171 ms | 131 ms | 0.764 [0.754, 0.771] |
| Katsura-12 / 2⁶⁴ − 59 | 1,634 ms | 1,590 ms | 0.978 [0.966, 0.982] | 170 ms | 130 ms | 0.760 [0.754, 0.766] |
| Eco-12 / 2⁶⁴ − 59 | 949 ms | 923 ms | 0.974 [0.973, 0.986] | 111 ms | 89 ms | 0.797 [0.795, 0.883] |

Medians in ms. Read as a direction: the laptop was shared, unpinned and at load 5–13, and M37's
128-bit lane read in opposite directions on the laptop and the bench host.

- **The stage falls to 0.67–0.80× wherever the table packs and lookups hit.** Dense MQ gains most:
  its interning was the largest share of its stage (90.5%).
- **The call's gain is about the stage's** on Katsura-12 (43 ms against 43 ms) and dense MQ-12
  (148 against 152), and smaller on Chandrasekhar-H 12 (46 against 72). Eco-13's call median
  falls 409 ms against 143 ms of stage, with its call ratio spread over 0.899–0.989: read it as
  noise at this load. The final interreduction's closure also interns through the table and
  `View::intern_times`, so part of any call gain outside the stage clock may be real.
- **Noon-9 does not move**, although symbolic preprocessing is 46% of its call. Why it gains
  nothing is not established here; it no longer loses since the home slot is mixed (§3).
- **No 64-bit row slows on the laptop**: 0.974–0.978×.

## 5. What the bench host runs

**Go rule (§6 of the plan), per #1568.** From #1568's attribution at 2³¹ − 1: the symbolic stage at
10% or more of the call on two families and at least twice grobx's seconds for the same stage. If
it misses, this change is recorded and not read. If it passes, N's stages are taken in order of
seconds over grobx's, three at most.

**Prior.** With the stage at a share `s` of the call and cut to `r`, the call goes to
`1 − s(1 − r)`. With `r` = 0.67–0.76 as here, `s` = 15% gives 1.04–1.05× and `s` = 20% gives
1.05–1.07×. Reaching 1.05× on two families needs the stage at about 20% of the call, or the bench
host's lookups to gain more than the laptop's. They may: #1410 measured these tables at 1.0–1.9 MiB,
which the M4 Pro's L2 holds and a Zen 3 core's 512 KB L2 does not, so the 72-byte entries this
change stops reading on a hit cost more there.

**Pinned read**, under a reservation (`docs/guide/benchmarking.md`), one binary, switch off against
on, 2³¹ − 1 development rows and the 64-bit guard rows:

```sh
git checkout 1dd2b9e8   # or the PR head
export CARGO_TARGET_DIR=/buildcache/cargo-target/zeebra-1569 RUSTC_WRAPPER=""
cargo build --release --features research-sigf4 --example m34_matrix --example m33_qualify
python3 research/1333-m36-panel/catalog.py --panel-dir research/1424-m37-panel build \
  --qualify "$CARGO_TARGET_DIR"/release/examples/m33_qualify --out catalog.json
git diff --exit-code research/1424-m37-panel/catalog-digests.json
tools/bench-reserve.sh reserve
tools/bench-reserve.sh run 1569 8 research/1569-m38-n-symbolic/direction.sh \
  "$CARGO_TARGET_DIR"/release/examples/m34_matrix catalog.json runs.jsonl 9 \
  eco-12@m31 eco-13@m31 katsura-12@m31 katsura-13@m31 \
  gen-chandrasekhar-h-11@m31 gen-chandrasekhar-h-12@m31 gen-chandrasekhar-h-13@m31 \
  mq-full-11-s0@m31 mq-full-12-s0@m31 noon-9@m31 \
  eco-12@w59 eco-13@w59 katsura-12@w59 gen-chandrasekhar-h-12@w59 mq-full-11-s0@w59 noon-9@w59
tools/bench-reserve.sh release
python3 research/1569-m38-n-symbolic/summarize.py runs.jsonl
```

Adoption (plan §6): at least 1.05× (on ÷ off at most 0.952) on two families at 2³¹ − 1, no 64-bit
row slower than 1.02×, digests unchanged, which `summarize.py` checks with every work counter. A
64-bit miss is re-read from the same binary before it counts (#1488). The read uses the `sig` arm;
on these rows the dispatcher takes the signature route (A §1). Adopting the switch as a default
would also mean passing it through `dispatch::signature_options`.

## 6. Limits

- One machine, shared and unpinned; the profile is one run a row.
- The `sig` arm only; the dispatcher's route does not see the switch.
- Interacting with #1075's flat buffer (which skips about half the lookups) is untested; the two
  should compose, since the buffer serves ids and this change makes the remaining lookups cheaper.
- The table's memory grows by a 16-byte key, an 8-byte mark and 48 bytes of slots an id while it
  is packed; the 72-byte entries stay. `signature_metadata_bytes` reports it. Eco-13's memory
  (#1542) is not measured here.

## 7. Bench host: the pinned read and the decision

**Go rule.** Passed before this read, by #1568: at Z0 (`a70aa22a`, `measured/1568-z0`) the
symbolic stage is 9.7–19.5% of the call at 2³¹ − 1 and 2.4–4.1× grobx's seconds for the same
stage on every read row of Chandrasekhar-H, Katsura and Eco
([`m38-stage-attribution.md`](m38-stage-attribution.md) §7).

**The read.** One binary at `8d5f10b9` (header), `--engine sig --stages` against the same with
`--packed-keys`, on #1568's eleven development rows at 2³¹ − 1 and, in the session read, six
guard rows at 2⁶⁴ − 59. Times are the in-process call. A ratio is the median of per-repetition
on ÷ off with a paired percentile bootstrap, over the repetitions where neither attempt was
flagged. Every table is in
[`bench-host-tables.md`](../../research/1569-m38-n-symbolic/bench-host-tables.md).

| Row | Pairs | Call off (s) | Call on (s) | Call on ÷ off [95%] | off ÷ on | Symbolic on ÷ off [95%] | Symbolic, of the call off |
|---|--:|--:|--:|---|--:|---|--:|
| Chandrasekhar-H 11 / 2³¹ − 1 | 8 | 0.670 | 0.637 | **0.946** [0.940, 0.961] | 1.057× | 0.756 [0.744, 0.767] | 20.9% |
| Chandrasekhar-H 12 / 2³¹ − 1 | 8 | 3.216 | 3.076 | **0.958** [0.938, 0.969] | 1.044× | 0.758 [0.741, 0.764] | 17.8% |
| Chandrasekhar-H 13 / 2³¹ − 1 | 7 | 16.267 | 15.416 | **0.948** [0.943, 0.950] | 1.054× | 0.719 [0.717, 0.721] | 15.9% |
| Katsura-12 / 2³¹ − 1 | 8 | 1.544 | 1.493 | **0.966** [0.957, 0.971] | 1.036× | 0.767 [0.730, 0.778] | 17.8% |
| Katsura-13 / 2³¹ − 1 | 8 | 12.002 | 11.486 | **0.957** [0.956, 0.960] | 1.045× | 0.707 [0.703, 0.716] | 13.4% |
| Eco-12 / 2³¹ − 1 | 8 | 0.991 | 0.960 | **0.973** [0.964, 0.975] | 1.028× | 0.814 [0.788, 0.830] | 17.1% |
| Eco-13 / 2³¹ − 1 | 8 | 6.134 | 5.907 | **0.959** [0.952, 0.962] | 1.043× | 0.703 [0.700, 0.721] | 14.4% |
| dense MQ-11 / 2³¹ − 1 | 9 | 0.919 | 0.857 | **0.930** [0.921, 0.943] | 1.076× | 0.654 [0.641, 0.689] | 18.9% |
| dense MQ-12 / 2³¹ − 1 | 9 | 6.424 | 6.213 | **0.970** [0.965, 0.974] | 1.031× | 0.760 [0.740, 0.782] | 12.1% |
| Noon-9 / 2³¹ − 1 | 9 | 0.918 | 0.905 | 0.986 [0.971, 0.990] | 1.014× | 0.974 [0.957, 0.979] | 47.1% |
| Noon-10 / 2³¹ − 1 | 9 | 6.596 | 6.535 | 0.991 [0.987, 0.994] | 1.009× | 0.984 [0.981, 0.989] | 47.2% |
| Chandrasekhar-H 12 / 2⁶⁴ − 59 | 9 | 3.993 | 3.849 | 0.961 [0.958, 0.968] | 1.040× | 0.747 [0.737, 0.761] | 14.5% |
| Katsura-12 / 2⁶⁴ − 59 | 9 | 2.473 | 2.414 | 0.974 [0.958, 0.980] | 1.027× | 0.775 [0.729, 0.804] | 10.8% |
| Eco-12 / 2⁶⁴ − 59 | 9 | 1.327 | 1.293 | 0.975 [0.970, 0.982] | 1.026× | 0.800 [0.764, 0.830] | 12.9% |
| Eco-13 / 2⁶⁴ − 59 | 9 | 8.700 | 8.440 | 0.971 [0.968, 0.979] | 1.030× | 0.699 [0.685, 0.703] | 10.2% |
| dense MQ-11 / 2⁶⁴ − 59 | 9 | 2.789 | 2.726 | 0.979 [0.971, 0.981] | 1.021× | 0.675 [0.661, 0.686] | 6.2% |
| Noon-9 / 2⁶⁴ − 59 | 9 | 0.929 | 0.922 | 0.995 [0.982, 0.998] | 1.005× | 0.980 [0.961, 0.989] | 46.7% |

The basis digest and every work counter (all the harness reports but the clocks and
`signature_metadata_bytes`, the table's own bytes) are identical between the arms on all 351
completed pairs of the two sessions.

**The rule** (plan §6): at least 1.05× on two families at 2³¹ − 1, no 64-bit row slower than
1.02×, digests unchanged. A family is read as every read row of it, as #1568 read the go rule
(its §9); `bench-host.py` fixed that reading before the first session ran.

| Family at 2³¹ − 1 | Rows, off ÷ on [95%] | Geometric mean | Every row ≥ 1.05× |
|---|---|--:|---|
| Chandrasekhar-H | 1.057 [1.041, 1.064], 1.044 [1.032, 1.066], 1.054 [1.053, 1.061] | 1.052× | no |
| Katsura | 1.036 [1.030, 1.045], 1.045 [1.042, 1.046] | 1.040× | no |
| Eco | 1.028 [1.026, 1.037], 1.043 [1.040, 1.050] | 1.035× | no |
| dense MQ | 1.076 [1.060, 1.085], 1.031 [1.027, 1.037] | 1.053× | no |
| Noon (not counted) | 1.014 [1.010, 1.030], 1.009 [1.006, 1.013] | 1.012× | no |

- **Gain clause: missed.** No family has every row at 1.05×. Katsura, Eco and dense MQ each
  have a row whose upper bound is at or below 1.05×, so more repetitions would not change it;
  only Chandrasekhar-H 12's interval reaches past 1.05×. The read is conclusive, and the stage's
  corrective iteration was not spent.
- **64-bit guard: held.** No row is slower; the six rows read 0.961–0.995×.
- **Digests and counters: unchanged.**
- **Decision: reject.** `SigF4Options::packed_keys` stays off by default and is not wired to
  the dispatcher; the code and its tests stay. Toward the plan's *Remainder* tier this stage
  adopts nothing.

**The reading of "family" decides it, and only just.** By each family's geometric mean,
Chandrasekhar-H (1.052×) and dense MQ (1.053×) pass, by 0.002–0.003. With "any row of the
family" the same two pass. On the plan's four kernel rows alone (Eco-13, Katsura-12,
Chandrasekhar-H 12, dense MQ-12: 1.043×, 1.036×, 1.044×, 1.031×) none passes. The change is a
gain of 3–8% on every scored row with no row slower at either field, against a bar set at 5%.
It remains available as an opt-in, and it should compose with a change that removes lookups
(§6).

**Against the prior (§5).** The stage is cut to 0.65–0.81×, as on the laptop (0.67–0.80×), and
it is 12–21% of the call here against 8–13% there, so the call gains more than the laptop's
1.03–1.05×. It reaches 1.05× where the stage is near 20% of the call (Chandrasekhar-H 11, dense
MQ-11) and on Chandrasekhar-H 13, and not on the other large rows, where the stage is 12–14%.
Noon gains 1%: its stage is 47% of the call and is cut by only 2–3%, so its time is not in the
lookups this change shortens.

**The void session.** The first session, `69b943e3a44d`, read all eleven rows at both fields.
It is void under the 20% rule: 239 of its 396 attempts are flagged by the clock rule and one
by rest load. The median clock was 4.17–4.28 GHz in repetitions 0–3 and 3.83 GHz in
repetitions 6–8, a 10% drift across the session; inside a pair the two arms' clocks agree
(the median on ÷ off clock ratio is 0.988–1.006 by row). The job also waited about three minutes on the publication load
rule, at a one-minute load of 27.7. It was re-run once, from the same binary. With its flagged
attempts timed, for comparison only, the void session gives the same picture: 1.022–1.080× on
the scored rows at 2³¹ − 1, no family with every row at 1.05×, and 0.955–0.992× on all eleven
rows at 2⁶⁴ − 59.

**The re-run's guard set is six rows, not eleven.** To keep the re-run inside the stage's bench
hours it reads the six 64-bit rows §5 named, one or two a family and Noon-9. Chandrasekhar-H 11
and 13, Katsura-13, dense MQ-12 and Noon-10 at 2⁶⁴ − 59 were read only in the void session
(0.955×, 0.962×, 0.974×, 0.992× and 0.986× with flagged attempts timed). The void session's
unflagged attempts leave Katsura-12 at 2⁶⁴ − 59 one pair, at 1.022; its nine pairs there read
0.972 and the re-run, from the same binary, 0.974 [0.958, 0.980], so it is not a miss (#1488).

## 8. Bench-host budget

Two sessions, 75 minutes (void) and 40 minutes: 1.9 bench hours of the 2.5 the stage was given.
That is the initial experiment and its one re-run after a void session; no corrective iteration.
Two `--release` builds of `m34_matrix`, about 8 minutes each, outside the sessions: the first,
from a worktree, picked up a second linker flag from a parent directory's cargo configuration
and was not measured.
