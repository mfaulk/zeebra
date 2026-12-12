# M4GB/M5GB reference comparison on dense overdetermined MQ (#1030)

**Verdict:** rejected. The held-out read and mechanism attribution did not support a Zeebra M4GB build.

**Status:** decided, **reject** (§8). On the held-out cells (m/n = 1.8, GF(31) and GF(65521),
bench host, pinned), M4GB is 16.0× and 5.8× faster than Zeebra's best qualified configuration,
well past the 1.5× gate. But pinned grobx is faster than M4GB on every cell, at 0.59× and 0.19×
M4GB's wall. The hypothesis needs M4GB to beat both, so it is disproved. Every M4GB and grobx
basis agrees with Zeebra's coefficient for coefficient. The macOS development figures (§5) stand
as development only. `manschga/M5GB`, run locally under an owner exception, cannot run this
cohort at all: it is a GF(2) implementation (§3.2). The authors' own Mathic-based M5GB is public
too; it is evaluated in [`m5gb-paper-reference.md`](m5gb-paper-reference.md) (#1165).
**Attribution (§10, 2026-12-05):** nothing in M4GB's organization is left to adopt. At
(16, 29) the GF(31) gap is mostly Zeebra's arithmetic (an opt-in lane, 2.9–3.5×) and a round
that runs after the basis is complete (31% of the products, #1538). At GF(65521) M4GB now
leads by 1.24× on the laptop.

**Measured at:** `52268421` (planted rows, tag `measured/1030-m4gb-dev-planted`) and `4d1ec9b7`
(unplanted rows, tag `measured/1030-m4gb-dev-unplanted`),
`examples/m4gb_comparison.rs` in release, macOS arm64 (14 cores), unpinned, no RSS figure, one
worker, 2026-11-24. **§8 (the decision):** `41a36e93` (tag `measured/1030-m4gb-held-out`), AMD
Threadripper PRO 5995WX, Linux x86_64, rustc 1.99.1, CCDs 1–2 reserved, each child on CPU 8, with
peak RSS. **§9 (counters):** `6c07b4e8` (tag `measured/1030-m4gb-counters`), same host, unpinned.
**§10 (attribution):** `832e3f43` (tag `measured/1030-lane-attribution`), macOS arm64,
unpinned, thin LTO, one worker, 2026-12-05.
Evidence: [`research/1030-m4gb-reference/`](../../research/1030-m4gb-reference/README.md).

Parent: #1028 (candidate A). Census this reconciles with: #1031. Gated prototype: #1032.
Pre-declared cohort and rule: [#1030 comment](https://github.com/mfaulk/zeebra/issues/1030#issuecomment-7145421369).

## 1. Contract

Both engines compute the complete reduced Gröbner basis in grevlex over a prime field, from the same
input text in the same variable order. M4GB's basis is verified against Zeebra's, monic and
coefficient for coefficient (`src/grobner/external/m4gb.rs`). Verification is timed separately and
is not in M4GB's figure. Zeebra's figure includes its final interreduction. M4GB's figure includes
writing its basis, because the basis is its output.

## 2. Four mechanisms, kept distinct

1. **Caching a row as constructed.** This is Zeebra's `ReducerCache` (`src/grobner/f4/symbolic.rs`).
   It caches shifted terms, not reduced rows.
2. **F4 `Simplify` (Faugère 1999).** It replaces a reducer `t·f` with a multiple of a row already
   reduced in an earlier matrix. #809 deferred it, and #1031 measured that a never-evicting store of
   tail-reduced multiples avoids at most 2.4% of Zeebra's elimination products on these rows.
3. **M4GB's reduction organization.** M4GB keeps only tail-reduced polynomials: every term except
   the leading one is irreducible. It stores tail-reduced multiples of basis elements and reduces
   over dense coefficient vectors indexed by the irreducible monomials. Critical pairs are taken in
   batches of at most 512 (`MAXSELECTION` at the pin). The paper's claim is that this processes fewer
   pairs than F4 and flattens the degree-of-regularity staircase, not that it reuses F4's rows.
4. **M5GB's signature-aware reductors** (Hauke et al., arXiv:2208.00844). M4GB's tail-reduced store
   under F5-style signature criteria, which target the zero rows #809 named as the dominant cost.

## 3. The references

### 3.1 M4GB

- **Source and licence.** `cr-marcstevens/m4gb` at `01860a52dacb111d6e1533bc7547b2dc8f034073`. It
  is GPL-3.0-or-later (`COPYRIGHT.txt`, `src/config.hpp:9-12`, `LICENSE.txt` verbatim). It runs as
  a subprocess only; see the table in
  [`external-provenance-policy.md`](external-provenance-policy.md).
- **Build.** `tools/external/provision-m4gb.sh "<n…>" "<p…>"`. Upstream uses autotools, and neither
  host has them. Its only generated header, `lib/config.h`, defines nothing the sources read, so the
  provisioner compiles `src/m4gb.cpp` directly at `-O3`, with `-march=x86-64-v3` on x86_64 (never
  upstream's `-march=native`). Each binary carries a `.build` sidecar naming the revision,
  compiler and flags, and the adapter refuses any other revision.
- **Shape.** `MAXVARS` and `FIELDSIZE` are compile-time constants, so there is one binary per
  `(n, p)`.
- **Capability.** Grevlex only. The prime field keeps log tables of `2p` entries, so the adapter
  admits odd primes up to 65,521. **GF(2³¹−1) and every 64-bit prime are out of reach.** GF(2) is
  refused because upstream adds the field equations, which changes the ideal.
- **Threads.** The default is every hardware thread. The adapter always passes `--nrthreads`.
  Upstream marks its threading "NOT FULLY IMPLEMENTED".
- **Unit ideal.** M4GB detects `I = (1)` by throwing `contradiction: I=(1)` and exiting 1. The
  adapter reads that as the basis `{1}` and verifies it. On two small hand-made unit ideals in two
  and three variables, the pinned revision instead stopped making progress at `lcmdegree=3` and never
  exited. The log stopped growing, so this is a livelock, not slow progress. None of the dense
  unplanted rows did this (§5.2). A wall stop on an inconsistent row should still be read as this
  defect.
- **First exec.** On macOS the first exec of a new binary costs about 0.12 s, against 0.00 s on
  later execs. `m4gb-cohort.py` execs each binary once before measuring.

### 3.2 M5GB

**Correction (#1165).** This section first said that `manschga/M5GB` was the only public
implementation and that the paper's Mathic-based code "is not public". That was wrong. The paper
names its repository, `extgit.iaik.tugraz.at/krypto/m5gb`, which now redirects to
`extgit.isec.tugraz.at/krypto/m5gb` (HEAD `16ef968d` through both hostnames on 2026-11-25 and
2026-11-27). It is built, licence-classified and checked in
[`m5gb-paper-reference.md`](m5gb-paper-reference.md). The findings below are about
`manschga/M5GB` only, and they stand.

The implementation examined here is `manschga/M5GB` at `2d063f74`. It has **no licence grant**:
no licence file, and no header in any of its 12 files. It is also a standalone program, not the
Mathic-based proof of concept the paper describes.

**Owner exception (2026-11-25).** The owner allowed it to be built and run locally, with nothing
vendored or committed. It was fetched to a scratch directory, read in full, and driven by a
throwaway `main` that builds the input polynomials directly (upstream `main` hardcodes n = 20,
p = 2 and an input file that is not in the repository, and its parser reads one character per
coefficient). Each run was checked against a planted dense quadratic system with m = 2n, whose
reduced basis is {x_i − a_i}.

| Build | GF(2) | GF(31) |
|---|---|---|
| upstream, unmodified | correct basis (n = 6 and n = 12) | segmentation fault (n = 6 and n = 8) |
| field equations removed (local patch) | segmentation fault | terminates with a wrong basis: at n = 8, 21 polynomials of degree 2–3, none vanishing at the planted point |

The reasons are structural, so neither is a driver defect:

- **Field equations are built in.** `Initialize` always appends x_i^p − x_i, and the rest of the
  code assumes they are the first n generators. Monomials are indexed through a dense table of every
  term up to a fixed degree, so x^31 at n = 16 needs about 1.5 × 10¹² entries. The GF(31) crash is that.
- **Arithmetic is written for p = 2.** The source says so (`case p=2 should work`, `need to check
  for monomials with p != 2`). Coefficients are 32-bit `int` multiplied as `(a*b) % p`, which
  overflows for p > 46 341, so GF(65521) could not be correct either. Inverses are found by linear
  search over F_p.

So this code is a Boolean-ring (Fukuoka Type IV style) solver, and the #1030 cohort (GF(31),
GF(65521)) is outside what it can compute. **M5GB is not an arm of this comparison**, and that
needs no further licence decision. The paper's Mathic-based code is the route to an M5GB data point;
it is public, and #1165 evaluates it separately. No timing is reported here, because no run was on a
cohort cell.

## 4. Cohort

Rows come from `corpus::dense_mq_shaped`: #945's dense family, generalized to any `m` and a
per-monomial keep rate. At `m = 2n` and full density it is #945's row exactly, digests pinned.
Rows that differ only in `m` share their first generators.

- **Development (this note):**
  - fields GF(31) and GF(32003);
  - `m/n` ∈ {1.5, 2, 3};
  - density 1000 and 500 per mille;
  - seeds 1 and 2;
  - n ∈ {12, 14, 16}, except n = 16 at `m/n` = 1.5;
  - three repetitions, engine order alternating.
- **n = 16 at `m/n` = 1.5 is absent** because Zeebra needs 41.1 M live entries there, over its
  32 M default budget, so M4GB's basis could not be verified.
- **Held out until the decision:** `m/n` = 1.8 and GF(65521). M4GB covers only 16-bit primes, so
  holding out a field *width* would leave one development field. `m4gb-cohort.py` refuses both.

## 5. Development results

### 5.1 Planted

**Correctness.** Each cell's value is the median process wall over three repetitions. The table
gives the median over that shape's four cells (2 seeds × 2 densities), with the range. All 192 M4GB
runs verified. Zeebra is the shipping `F4Options::default()` at one worker, timed in-process. M4GB
is timed as a process, including startup and file I/O, which favours Zeebra.

| p | n | m (m/n) | Zeebra s | M4GB s | M4GB speedup (range) | faster arm ≥ 0.3 s |
|---|---|---|---|---|---|---|
| 31 | 12 | 18 (1.5) | 0.833 | 0.087 | 9.6x (8.5–9.7) | no |
| 31 | 12 | 24 (2.0) | 0.096 | 0.025 | 3.8x (2.7–3.8) | no |
| 31 | 12 | 36 (3.0) | 0.008 | 0.013 | 0.6x (0.3–0.7) | no |
| 31 | 14 | 21 (1.5) | 9.968 | 0.392 | 25.3x (24.8–26.3) | **yes** |
| 31 | 14 | 28 (2.0) | 0.501 | 0.068 | 7.3x (6.3–8.9) | no |
| 31 | 14 | 42 (3.0) | 0.036 | 0.024 | 1.5x (1.4–1.7) | no |
| 31 | 16 | 32 (2.0) | 14.637 | 0.506 | 28.7x (28.2–29.1) | **yes** |
| 31 | 16 | 48 (3.0) | 0.867 | 0.060 | 14.5x (13.9–17.5) | no |
| 32003 | 12 | 18 (1.5) | 0.903 | 0.212 | 4.3x (4.0–4.3) | no |
| 32003 | 12 | 24 (2.0) | 0.103 | 0.049 | 2.1x (1.7–2.1) | no |
| 32003 | 12 | 36 (3.0) | 0.009 | 0.025 | 0.3x (0.3–0.4) | no |
| 32003 | 14 | 21 (1.5) | 10.709 | 1.035 | 10.3x (9.8–10.6) | **yes** |
| 32003 | 14 | 28 (2.0) | 0.521 | 0.153 | 3.4x (3.3–3.8) | no |
| 32003 | 14 | 42 (3.0) | 0.036 | 0.030 | 1.2x (1.0–1.5) | no |
| 32003 | 16 | 32 (2.0) | 15.437 | 1.302 | 11.9x (11.7–12.0) | **yes** |
| 32003 | 16 | 48 (3.0) | 0.918 | 0.098 | 9.3x (9.3–9.5) | no |

What the table shows:

- **Above the floor, M4GB is 10–29× faster** on all four shapes, at both fields, at both densities.
  The margin is about 2.4× larger at GF(31) than at GF(32003), and the difference is M4GB's: its
  time rises about 2.6× from GF(31) to GF(32003) while Zeebra's barely moves. One candidate cause,
  not isolated here, is that upstream uses table arithmetic at small fields (multiply tables for
  `p ≤ 256`, add-multiply tables for `p ≤ 64`).
- **The margin grows with n and shrinks as `m/n` grows.** At `m/n` = 3, rows are 8–36 ms for
  Zeebra and M4GB's startup floor decides them. That is why the 0.3–0.6× entries at n = 12 are not
  a loss of the algorithm. At n = 16 and `m/n` = 3, M4GB is still 9–15× ahead, below the floor.
- **Density 500 behaves like density 1000.** At half density these quadratics are still dense in
  the sense that matters.

### 5.2 Unplanted

There is one repetition per cell, at n = 12, seed 1, full density, with a 20 s cap. Every unplanted
row is the unit ideal.

| p | m (m/n) | Zeebra s | M4GB s | M4GB speedup | M4GB status |
|---|---|---|---|---|---|
| 31 | 18 (1.5) | 0.805 | 0.087 | 9.2x | verified `{1}` |
| 31 | 24 (2.0) | 0.095 | 0.025 | 3.8x | verified `{1}` |
| 31 | 36 (3.0) | 0.008 | 0.013 | 0.6x | verified `{1}` |
| 32003 | 18 (1.5) | 0.871 | 0.200 | 4.4x | verified `{1}` |
| 32003 | 24 (2.0) | 0.100 | 0.050 | 2.0x | verified `{1}` |
| 32003 | 36 (3.0) | 0.008 | 0.024 | 0.3x | verified `{1}` |

All six rows were reported as `contradiction: I=(1)` and verified. No row stopped at the cap. The
margins match the planted rows of the same shape, all below the floor, so the unplanted cohort needs
n ≥ 14 on the bench host like the planted one.

## 6. Reconciliation with #809 and #1031

**#809's defer stands for `Simplify` inside conventional F4.** Nothing here measures that mechanism.
#1031 measured on Zeebra's own computation that a store of tail-reduced multiples saves at most 2.4%
of elimination products on dense overdetermined rows, and at most 1.4% once storing is charged. So
**the 10–29× above is not a reuse saving inside Zeebra's F4.** It has to come from what differs:

- M4GB's organization (mechanism 3): fewer pairs processed, and dense vectors over irreducible
  monomials, against F4's sparse Macaulay rows;
- Zeebra's own dense small-prime cost (#945). PR #1095's opt-in lane kernel gives about 3×
  complete-task on GF(31), but on the signature engine only.

Which share is which is the open question. A 3× from #945 would leave about 10× at GF(31) and 4× at
GF(32003) on these shapes, and both are still above the 1.5× gate. A route recommendation for #1032
waits until the gap is attributed. That needs the comparison against Zeebra's best qualified
configuration, and M4GB's per-iteration counters: basis size, pairs, and matrix rows and columns,
which its log prints at `--loglevel 3`. §9 has M4GB's side: its work is fixed by the shape, and
field width changes only its per-coefficient cost.

## 7. What is open

1. **The pinned re-run of the development cells.** It was not done: the held-out run took 3.1 h of
   reserved CCDs at 3 repetitions, and another gate was waiting for them. The decision does not
   depend on it.
2. ~~**#945's lane** as a Zeebra arm~~: done on the laptop in §10, as `zeebra-adaptive-lane`. It
   is reachable through `F4Options` now (`F4Lanes::small_prime_lane`, under `Adaptive`). It
   cannot change the decision, which fails against grobx.
3. ~~Counters from M4GB's log~~: done in §9. Zeebra's side is counted in
   [`irreducible-tail-store.md`](irreducible-tail-store.md) (#1198): the irreducible widths equal
   M4GB's. Zeebra's per-degree rows, products and zero rows on the same shapes are in §10.

M5GB: `manschga/M5GB` was run under an owner exception and found unable to compute over GF(31) or
GF(65521) (§3.2). The paper's Mathic-based code is the route to an M5GB arm. It is public, contrary
to what this note first said, and #1165 evaluates it
([`m5gb-paper-reference.md`](m5gb-paper-reference.md)). M4GB's rejection (§8) does not depend on
it.

## 8. Deciding run (bench host)

The arms, placement and decision procedure were posted on #1030 before any held-out cell was read
([comment](https://github.com/mfaulk/zeebra/issues/1030#issuecomment-7150169799)). The cut from 5
repetitions to 3 was posted before the medians were read
([comment](https://github.com/mfaulk/zeebra/issues/1030#issuecomment-7150986750)). That comment
also discloses a smoke row at m/n = 1.8 on seed 9, outside the cohort.

- **Arms.** `zeebra` is `F4Options::default()`. `zeebra-adaptive` is `GradedEngine::Adaptive`,
  `f4_signature`'s pre-solve dispatch. `m4gb` is `01860a52`, built `-march=x86-64-v3`.
  `grobx` is the pinned driver `8005a2a1` in raw mode, built x86-64-v3 with fat LTO. Every M4GB
  and grobx basis is re-solved by Zeebra outside the timed region and compared coefficient for
  coefficient.
- **"Zeebra" is the faster Zeebra arm per cell.** That was `zeebra-adaptive` in all 32 cells,
  2.2–3.5× faster than the shipping default at n = 16.
- **Cells.** m/n = 1.8, n ∈ {14, 16}, GF(31) and GF(65521), densities 1000 and 500, seeds 1 and 2,
  planted and unplanted. Three repetitions, with engines rotated one place per repetition, each
  child `taskset` to CPU 8 on reserved CCDs 1–2.
- **The floor removes n = 14.** grobx takes 0.08–0.10 s there, under the 0.3 s floor on the faster
  arm. The decision therefore rests on the 4 n = 16 cells per field.
- **Every row answered and verified.** No M4GB row stopped at the cap, unplanted included.

Medians over the counted (n = 16) planted cells, with every cell's value in the range:

| field | best Zeebra s | M4GB s | grobx s | M4GB vs best Zeebra | M4GB vs grobx | peak RSS MiB: Zeebra adaptive / M4GB / grobx |
|---|---|---|---|---|---|---|
| GF(31) | 18.4–18.9 | 1.16–1.18 | 0.68–0.69 | **16.0×** (15.7–16.2) | **0.59×** (0.58–0.59) | 148–159 / 16–17 / 32–42 |
| GF(65521) | 20.8–20.9 | 3.59–3.68 | 0.67 | **5.8×** (5.7–5.8) | **0.19×** (0.18–0.19) | 152–164 / 23 / 33–42 |

Unplanted, reported and not decided: M4GB is 11.0× and 4.1× faster than the best Zeebra arm, and
grobx is again faster than M4GB (0.48× and 0.16× of M4GB's wall). The full table is in
[`bench-host/tables.md`](../../research/1030-m4gb-reference/bench-host/tables.md).

**Decision: reject.** The pre-declared rule needs M4GB to be at least 1.5× faster than both
comparators on both held-out fields. Against Zeebra it is, by 5.8–16×. Against grobx it is slower
on every cell, by 1.7× at GF(31) and 5.3× at GF(65521). The gap to grobx also *widens* with the
field width, as the Mac development cells suggested between GF(31) and GF(32003). This is
consistent with M4GB's log-table field arithmetic.

**For #1032:** **none** as a separate M4GB backend. The reference that Zeebra trails on this family
is grobx, which M33-G1 already attributes (symbolic preprocessing, bookkeeping and interreduction,
`docs/research/m33-grobx-attribution.md`). M4GB's 5.8–16× over Zeebra is real and is not a reuse
saving (§6, #1031). It is evidence for that attribution, not for M4GB's organization: grobx is an
F4 and beats M4GB without it.

## 9. M4GB's iteration counters

**Measured at:** `6c07b4e8` (tag `measured/1030-m4gb-counters`), `examples/m4gb_comparison.rs` in
release, AMD Threadripper PRO 5995WX, Linux x86_64, unpinned, load average 2–4, one worker, one
repetition, 2026-11-25. The counters are exact. The phase times are compared only as ratios within
a shape, so their absolute values are not evidence. Evidence:
[`counters/`](../../research/1030-m4gb-reference/counters/), 128 runs: the 32 held-out cells of §8
and 96 development cells (n ∈ {14, 16} × m/n ∈ {1.5, 2, 3} × GF(31), GF(32003) × density
1000/500 × seeds 1/2 × planted and unplanted).

At `--loglevel 3` M4GB logs, after each update, matrix and selection phase: the basis size, the
pending pairs, the entries in its store of tail-reduced multiples, and the dense tail width (the
monomials no basis element reduces). `M4gbCounters` folds those into peaks per run. The log has no
lookup, hit or reuse-distance counter; getting one would mean patching upstream.

**The counters depend only on the shape.** Across all 128 runs, every counter is identical across
the field (GF(31), GF(32003), GF(65521)), density 1000/500 and seed 1/2 for the same (n, m,
planted). Planted rows, with unplanted differences in the notes below:

| n | m | rounds | max lcm degree | peak basis | peak pairs | peak store | peak dense width | selection share of phase time |
|---|---|---|---|---|---|---|---|---|
| 14 | 21 | 4 | 5 | 331 | 2 671 | 10 374 | 1 254 | 96–99% |
| 14 | 25 | 4 | 5 | 479 | 4 702 | 11 213 | 720 | 84–94% |
| 14 | 28 | 2 | 4 | 140 | 1 057 | 2 513 | 547 | 95–98% |
| 14 | 42 | 1 | 3 | 42 | 216 | 414 | 266 | 94–98% |
| 16 | 24 | 12 | 6 | 1 585 | 18 812 | 72 492 | 2 929 | 96–98% |
| 16 | 29 | 5 | 5 | 655 | 7 386 | 19 197 | 1 321 | 91–97% |
| 16 | 32 | 5 | 5 | 807 | 9 385 | 19 884 | 1 080 | 82–92% |
| 16 | 48 | 2 | 4 | 315 | 3 438 | 4 644 | 420 | 65–82% |

- **The held-out shapes are (14, 25) and (16, 29).** In the share column the low end is GF(31) and
  the high end the wider field.
- **Unplanted rows** match their planted shape up to the last round, then throw `I=(1)`. That is
  one round fewer, with the store at its pre-spike size (2 700 at (14, 25), 4 031 at (16, 29)) and
  no phase totals logged.
- **(16, 24) is unverified.** M4GB finished in about 13 s, but Zeebra's verification stopped at
  its 32 M live-nonzero cap (41 M needed). §5 left this cell out for the same reason.

**Field width multiplies selection time, not work.** Update time is flat across fields (52 ms at
(14, 25) on both GF(31) and GF(65521); 95–103 ms at (16, 29)). Matrix time is under 1 ms
throughout. Selection, which builds and reduces the store's multiples, is 2.1–2.6× slower at
GF(32003) than at GF(31), and 3.0–3.4× slower at GF(65521), with identical counters. So the drop
in M4GB's margin between the held-out fields in §8 is per-coefficient cost: against grobx it falls
from 0.59× to 0.19× (a factor of 3.1), and against Zeebra from 16× to 5.8× (a factor of 2.8),
matching the 3.4× selection slowdown at n = 16. It is consistent with the log tables of 2p entries
(§3.1) leaving L1 at wide p, but that mechanism was not measured.

**What the counters bound for §6.** At the deciding shape (16, 29), M4GB's whole run is 5 rounds,
at most 7 386 pending pairs, and a store of at most 19 197 multiples over at most 1 321 dense
columns. 91–97% of its time is selection. The comparison §6 still needs is Zeebra's own per-degree
matrix rows, columns and zero rows on the same shapes, against these figures. Without it the 16× of
§8 cannot be split between M4GB's organization and Zeebra's small-prime arithmetic (#945).

## 10. Attribution on the laptop (2026-12-05)

This section answers the three attribution items of the 2026-11-27 review on #1030. **Measured
at:** `832e3f43` (tag `measured/1030-lane-attribution`), macOS arm64, unpinned, `--release` with
thin LTO, one worker. These are development figures. Tables:
[`lane/tables.md`](../../research/1030-m4gb-reference/lane/tables.md). Evidence and commands:
[`lane/`](../../research/1030-m4gb-reference/lane/README.md).

**Verdict: nothing in M4GB's organization is left to adopt.** On the held-out shape (16, 29), two
things explain most of the GF(31) gap, and neither is M4GB's organization:
- Zeebra's own arithmetic: an opt-in lane gives 2.9–3.5×.
- A round that Zeebra runs after its basis is complete: 31% of its products.

At GF(65521) M4GB leads by 1.24×, and that round alone would cover the lead (estimate below).
**For #1032: none**, as §8 found for the competitive question.

### 10.1 The lane arm (item 2)

`examples/m4gb_comparison` has a fourth Zeebra arm, `zeebra-adaptive-lane`. It is `Adaptive` with
`F4Lanes::small_prime_lane`, which reduces each signature batch in `u32` lanes at primes up to
46,337. The 8 held-out planted cells at n = 16 ran 3 times each, arms rotated:

| field | Adaptive ÷ M4GB | Adaptive + small lane ÷ M4GB | Adaptive ÷ lane | M4GB s | Adaptive s |
|---|--:|--:|--:|--:|--:|
| GF(31), 4 cells | 9.11–9.31 | 2.58–3.19 | 2.92–3.53 | 0.71–0.73 | 6.62–6.65 |
| GF(65521), 4 cells | 1.23–1.24 | 1.24 | 0.99–1.00 | 2.42–2.44 | 3.00–3.02 |

- **At GF(31) `Adaptive` runs no lane.** The small lane is off at every preset, because #1123's
  rule failed on Noon-8. So Zeebra is 2.2× slower at GF(31) than at GF(65521) on the same work.
  With the lane it is 2.6–3.2× behind M4GB, not 9×. Putting this lane on by default is already
  on #1354's inventory ("largest unused gain here").
- **At GF(65521) the lane arm is an A/A control** (0.99–1.00), because 65,521 is above the small
  lane's bound. That prime takes the 31-bit lane, which has been on by default under a reuse rule
  since #1273. That is after §8's run, which is the main reason this field moved from 5.8× to 1.24×.
  This is a different machine and commit from §8, so the figures are not a re-read of §8.
- Every run completed, every basis has the 16 elements of the planted point, and every M4GB basis
  was verified against Zeebra's.

### 10.2 Zeebra's work by round (item 1)

`sig_f4_study` (`research-sigf4-usage`, `research-sigf4-split`) at GF(31), beside §9's counters
for M4GB:

| (16, 29) | Zeebra (signature engine) | M4GB (§9) |
|---|---|---|
| rounds | 5, degrees 2–6 | 5, lcm degree at most 5 |
| peak columns | 5,162; 1,321 of them irreducible (#1198) | dense width 1,321 |
| pairs | 7,958 targets reduced | at most 7,386 pending |
| reducer multiples | 7,591 distinct | store of at most 19,197 |
| products | 10.23 G, 76.0% on zero rows | not counted |

| degree | targets | elements added | products | share |
|--:|--:|--:|--:|--:|
| 4 | 507 | 507 | 334 M | 3.3% |
| 5 | 2,870 | 1,151 | 6,727 M | 65.8% |
| 6 | 4,434 | **0** | 3,159 M | **30.9%** |

- **The leads are complete after degree 5**, the degree where M4GB stops: sixteen pairwise coprime
  leads. Zeebra then runs a sixth round of 4,434 targets that adds nothing and costs 30.9% of all
  products. At (14, 25) the same round costs 8.2%.
- That round is #1538's tail. The check that would stop the engine there, reducing the inputs by
  the final leads, costs 26,393 products. #1538's census did not include (16, 29).
- Within degree 5, 1,719 of 2,870 targets reduce to zero, so zero rows outside the tail remain.
- **Estimate, not a measurement:** suppose the tail's products cost what the call's do on average.
  Take elimination as 71–96% of the call: those are the lane and no-lane shares in #1198's records
  at this shape. Then removing the tail puts the lane arm at about 2× M4GB at GF(31), and
  `Adaptive` at about 0.9–1.0× at GF(65521).

What stays unattributed is about 2× at GF(31), and only there. §9 shows that M4GB's selection
costs 3.0–3.4× more at GF(65521) than at GF(31) for identical work. So GF(31) is where its
log-table arithmetic is cheapest. A gap that vanishes at the wider field does not point to an
organizational advantage. Without M4GB product counts it cannot be split further.

### 10.3 Memory (item 3)

Zeebra's peak RSS on the laptop (`/usr/bin/time -l`, one run each, density 1000, seed 1) is
87–91 MiB at GF(31) and 103–113 MiB at GF(65521), with and without the lane. §8 recorded M4GB at
16–23 MiB and Zeebra at 148–164 MiB on the bench host at `41a36e93`, a different machine and
allocator. #1198 §4 found the memory in the signature basis, which at the time stored its terms
uncompressed (89 of 150 MiB at (16, 29)). #1240 has since stored those terms as monomial-table
ids. The remaining 4–7× against M4GB is not attributed further here. It is a footprint question
for the signature basis, not for M4GB's store.

### 10.4 What is left

- **Adoption:** no. The two levers are already filed, and neither is M4GB's organization: the
  small lane's default (#1354, after #1123) and the post-completion stop (#1538).
- **Bench host:** the pinned development re-run (§7 item 1), and a pinned read of §10.1 if
  wanted. The decision depends on neither.

## Instrument retired

The research features this note names (`research-sigf4-split`, `research-sigf4-usage`) left the tree
in #1303. `6f22e1e7` is the last commit that carried them; build from there to rerun a figure that
needs one.
