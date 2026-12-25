# M43 R, laptop stage: the frontier's routes are behind switches, and a linear generator separates the AIR chain from Poseidon2 at one worker (#1878, #1895, #1850, #1858)

**Verdict:** adopted in part ([`m43-r-adoption.md`](m43-r-adoption.md)): `sparse_cubic_linear` is on; of its bilinear rules `bilinear_conventional` is on since M45 and `sparse_bilinear_conventional` stays opt-in ([`m45-s-dispatch.md`](m45-s-dispatch.md)). When written: every rule the frontier needs is merged. `sparse_cubic` became the default from one worker during this stage (#1906), at a 1.8-2.1 times loss on Poseidon2 at KoalaBear at one worker. A new switch, `SignatureTuning::sparse_cubic_linear`, off by default, removes that loss (1.01-1.06 of the faster forced route) and keeps the AIR chain on conventional F4 (1.01-1.04). No off-by-default switch moves a panel or guard row. `bilinear_conventional` is within 1.04 on all 16 Kipnis-Shamir cells at 1 and 8 workers. `sparse_bilinear_conventional` is within 1.10 on 11 of 12 cells at eight workers and 7 of 12 at one, so as fitted it does not meet M42's regret rule at one worker. The pinned read at 1, 8, 16 and 32 workers against Z0 is the bench host's.

**Status:** laptop stage of M43 package R, 2026-12-12. Development reads. This change flips no default.

**Measured at:** two commits, both `--release --locked --features research-sigf4`, `CARGO_INCREMENTAL=0`. §4 and §5 at `1a72874b` (on `main` `d048561f`, before #1906 merged; tag `measured/1878-frontier-routes`), where `sparse_cubic` was off and its floor was two workers. §3's census and §2's confirmation at `c3ba4448` (on `main` `275b159c`, after it; tag `measured/1878-frontier-routes-head`). Threadripper PRO 5995WX, `taskset` on CPUs 40-47, 48-55 and 56-63, no reservation, other sessions building (load average 25-33). Records and commands: [`research/1878-frontier-routes/`](../../research/1878-frontier-routes/README.md).

**The gate** is M42's regret rule ([`MILESTONE-SOLVING-AT-SCALE.md`](../MILESTONE-SOLVING-AT-SCALE.md) §6), which M43 §6 applies to every panel row and every frontier row a rule fires on: the dispatcher's call within 1.10 of the fastest forced route at each worker count.

## 1. What exists

| Switch (`SignatureTuning`) | From | Default | Condition (`DispatchFeatures`) | Reason reported |
|---|---|---|---|---|
| `sparse_cubic` | #1881, #1906 | on | every nonlinear generator of degree ≥ 3, under 1% of a dense input's terms, from one worker | `SparseCubic` |
| `sparse_cubic_linear` | this stage | off | narrows `sparse_cubic`: below two workers the input must also have a linear generator | `SparseCubic` |
| `bilinear_conventional` | #1857 | off | bilinear, and a generator holds under 2/3 of the variables on average | `Bilinear` |
| `sparse_bilinear_conventional` | #1866 | off | bilinear, the degree-two parts hold under 9/10 of the variables on average, at least 5/4 generators a variable | `SparseBilinear` |

Each sends the input to conventional F4 with the caller's options, so the basis is the forced route's. With several set the order is the table's. "No rule reaches degree 3" (#1878) is M42's `sparse_high_degree`, which starts at degree 5; `sparse_cubic` is the rule that reaches 3.

## 2. The clause that separates the two sparse cubic families

At one worker the signature engine wins Poseidon2 at KoalaBear and does not finish the coupled AIR chain ([`1855-grobx-air-chain.md`](1855-grobx-air-chain.md) §4). #1906 found no feature that separates them and took the bounded loss. One does:

| Row | Variables | Generators | Linear generators | Share of a dense input's terms |
|---|--:|--:|--:|--:|
| `poseidon2-air-chain-1@babybear` | 314 | 314 | 32 | 0.0088% |
| `poseidon2-air-chain-2@babybear` | 612 | 612 | 48 | 0.0012% |
| the 11 Poseidon2 rows at KoalaBear | 18-21 | 18-21 | 0 | 0.69-0.87% |

`DispatchFeatures::linear_generators` is new. With `sparse_cubic_linear` set, `sparse_cubic` below `SIGNATURE_SPARSE_CUBIC_LINEAR_WORKERS` (2) takes only an input that has one. The count was chosen over the density because density falls with the variable count on any family. Both chain rows were looked at before the clause was written, so neither is held out for it.

At `c3ba4448`, wall seconds, medians of three interleaved repetitions; in brackets the arm over the faster forced route:

| Row | Workers | F4 forced | Signature forced | Default | With `sparse_cubic_linear` |
|---|--:|--:|--:|--:|--:|
| `poseidon2-rf2-rp0-s0@koalabear` | 1 | 0.0131 | 0.0063 | 0.0133 (2.11) | 0.0066 (1.05) |
| `poseidon2-rf2-rp2-s0@koalabear` | 1 | 1.62 | 0.876 | 1.61 (1.83) | 0.887 (1.01) |
| `poseidon2-rf2-rp2-s1@koalabear` | 1 | 1.63 | 0.890 | 1.61 (1.81) | 0.883 (0.99) |
| `poseidon2-rf2-rp3-s0@koalabear` | 1 | 32.7 | 18.3 | 33.7 (1.84) | 19.4 (1.06) |
| `poseidon2-air-chain-1@babybear` | 1 | 2.05 | not run | 2.11 (1.03) | 2.13 (1.04) |
| `poseidon2-air-chain-2@babybear` | 1 | 14.9 | not run | 14.8 (0.99) | 15.2 (1.02) |

At eight workers the switch changes no route and both arms read 0.99-1.04 of forced F4 on five of the six rows. On `rf2-rp0-s0`, an 11 ms call, forced F4 and both dispatcher arms read 1.22-1.23 of the signature engine, which is the default's regret there and not the switch's. Every cell returned one basis.

## 3. Which rows a switch moves

`m34_matrix --route-only` (new) reports the dispatcher's decision without solving. Over the 484 cached catalog rows at 1 and 8 workers (`routes-head.tsv`; 14 are shapes the harness does not build):

| Switch | Rows moved from the default | Which |
|---|--:|---|
| `sparse_cubic_linear` | 11 at one worker, none at eight | the Poseidon2 rows at KoalaBear, back to the signature engine; both AIR chain rows stay on `SparseCubic` |
| `bilinear_conventional` | 1 | `gen-phosphorylation-7@p31` (24 variables, share 0.22), outside the family it was fitted to |
| `sparse_bilinear_conventional` | 0 | its family has no catalog row |

- **The default's `sparse_cubic` takes 13 rows** at both counts: those 11 and the two chain rows.
- **No panel or guard row moves.** M42's seven panel rows, the two M43 adds (bilinear 8×8 at BabyBear, MinRank d=3 q=9) and M40's 24 guard rows are in the census and keep their route and team under every switch. A library test holds the same over the guard families the library generates.
- **The Kipnis-Shamir rows are not cached**; `tools/minrank_corpus.py catalog` writes them, and three checked through `m34_matrix` take `Bilinear` under the switch.
- `routes.tsv` is the same census at `1a72874b`. #1906's own census read the route from a one-second attempt, which left 45 of its 484 rows without one, `bilinear-4x12-s1@babybear` among them.

## 4. Forced routes at small rungs, the bilinear rules

At `1a72874b`. Call seconds, medians of three interleaved repetitions (one on the 7×7 rows). "Shipped" is the dispatcher without the switch. Every completed arm of a cell returned one basis: no difference among 1,277 completed attempts in the two record files. All cells: [`tables.md`](../../research/1878-frontier-routes/tables.md).

| Family | Rows | Workers | Shipped: within 1.10, worst | With its switch: within 1.10, worst |
|---|--:|--:|---|---|
| Kipnis-Shamir, overdetermined (`bilinear_conventional`) | 8 | 1 | 0 of 8, 377 | 8 of 8, 1.03 |
| | | 8 | 0 of 8, 216 | 8 of 8, 1.04 |
| Sparse overdetermined bilinear (`sparse_bilinear_conventional`) | 12 | 1 | 4 of 12, 272; one did not finish in 60 s | 7 of 12, 4.03 |
| | 9 | 2 | 1 of 9, 16.6 | 8 of 9, 1.78 |
| | 9 | 4 | 1 of 9, 21.0 | 8 of 9, 1.38 |
| | 12 | 8 | 1 of 12, 352 | 11 of 12, 10.1 |

`tables.md` also holds the sparse cubic rows at `1a72874b`, where the arms `cubic`, `linear` and `both` are that commit's switches (`sparse_cubic` off by default with a floor of two workers, and a `sparse_cubic_linear` that added a route). Its `both` arm takes the routes §2's switch takes now, and reads within 1.08 of the faster forced route on the AIR chain and within 1.06 on Poseidon2 at one worker.

## 5. Where a rule loses or misses

- **`sparse_bilinear_conventional` at one worker.** It fires and loses on four cells: 3.35 on `bilinear-6x6-s1-m15-d200`, 1.59 on `4x8-s3-m15-d100`, 1.54 on `6x6-s1-m15-d100` and 1.14 on `6x6-s1-m18-d100`, all under 1.1 s and three of them at 1.25 generators a variable. From two workers only the first is left (1.78, 1.38, and 1.09 at eight). A floor of two workers would give back the one-worker rows it wins by 8-272, so none was added.
- **Its largest miss is a row it does not fire on.** `bilinear-7x7-s3-m17-d150` has 1.21 generators a variable, under the 5/4 threshold: conventional F4 takes 7.6 s and 2.0 s where the signature route takes 31.8 s and 20.5 s (4.2 and 10.2). The threshold is too high for this row and too low for `6x6-s1-m15-d200`; the equation ratio alone does not separate them.
- **A fallback on the shipped route.** `bilinear-7x7-s3-m21-d150` at eight workers crosses the signature engine's live-byte limit after 50 s and finishes on conventional F4 (352); at one worker it does not finish in 60 s. With the switch it takes 0.14 s and 0.34 s.
- **`bilinear_conventional` on `gen-phosphorylation-7@p31`**: 1.49 and 1.44, on a call of 7-10 ms. It is the only cached row outside the family the switch moves.
- **`sparse_cubic` at eight workers on `poseidon2-rf2-rp0-s0`**: 1.16 at `1a72874b` and 1.23 at `c3ba4448`, on a call under 20 ms.
- **Both bilinear switches fire on six of the eight Kipnis-Shamir rows**; `bilinear_conventional` is tested first, so #1850's rows keep its reason.
- **Rows no switch moves**: square Kipnis-Shamir, the sparse squares and the full-support family keep the signature route. The shipped route is over 1.10 on three of those cells at eight workers (1.56, 1.23, 1.12), all under 0.2 s.

## 6. #1906

#1906 merged as `5910ae79` while this stage ran: `sparse_cubic` on, floor lowered to one worker, the one-worker loss on Poseidon2 at KoalaBear accepted by the owner. It is mechanically sound: the tests, the guide, the fragment and `m34_matrix --variable-count-rules` agree with the code. Against M43 R's gate it leaves three things open:

- **The 11 Poseidon2 rows at one worker are outside the regret rule** (1.81-2.11 here, 1.81-1.87 in its own table). `sparse_cubic_linear: true` in `SignatureTuning::default()` is the one-line change that brings them inside, and §2 reads it.
- **Its read is not R's adoption read.** The comparison arm clears all four row-sized rules and is not a forced route, it predates Z0, 32 workers are unread, and the AIR cells are single attempts.
- **The default moved before Z0.** Package A's baseline now measures a dispatcher with the rule on, so the 13 rows are frontier rows the rule fires on in the Z0 read.

## 7. What the bench host owes

Against package A's Z0, at 1, 8, 16 and 32 workers, three pairs a cell, through `tools/bench-job`:

1. The panel with the three off-by-default switches beside the dispatcher and each forced route. No panel row changes route, so this confirms the census and the guards.
2. The 13 rows `sparse_cubic` fires on, with and without `--sparse-cubic-linear`, beside both forced routes.
3. Kipnis-Shamir rows from `tools/minrank_corpus.py catalog` at 14 to 26 variables, and `gen-phosphorylation-7@p31`, with `--bilinear-conventional`.
4. The sparse overdetermined family through #1858's instrument, with rows over a second in the band of 1.17 to 1.5 generators a variable, which is where the rule is undecided.

## 8. What this does not say

- Nothing at 16 or 32 workers, and nothing pinned. The signature arm on the AIR chain was stopped at 60 s at `1a72874b`; M42 read it to 4 hours.
- That a linear generator is why conventional F4 wins the AIR chain. The feature separates the two families read and no input was built to test it. Substituting the linear generators away leaves 48 of them and quadratics on chain 1, which no sparse cubic rule takes.
- Anything about a sparse quartic, Noon from 23 variables or Feistel-MiMC from 14 rounds, which [`1878-poseidon2-koalabear-dispatch.md`](1878-poseidon2-koalabear-dispatch.md) §7 says `sparse_cubic` would also move. Among the cached rows it takes only §3's 13.
- The equality corpus runs `sparse_cubic_linear` in its rules arm; the two bilinear switches are not in that arm.
