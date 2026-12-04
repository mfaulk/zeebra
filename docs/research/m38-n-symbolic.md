# M38 N, laptop stage: symbolic preprocessing at 31 bits, and packed monomial keys (#1569)

**Status:** laptop stage done, 2026-12-03. A direction, not a result: the go-rule check and the
pinned read are the bench host's (§6).
**Measured at:** `a70aa22a` (§1, the stage clocks and the profile; the profile binary adds only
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
