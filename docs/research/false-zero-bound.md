# Randomized zero tests in a signature engine: error bounds and the failure model (#1309)

**Verdict:** reference. Error bounds and fault-injection evidence for randomized zero tests.

**Status:** theorems with proofs, one fault-injection experiment, a prior-art pass. No engine change
beyond a research-only injection hook. Every count in §6 is deterministic (fixed seeds), and there
are no timings.
**Measured at:** `2f135014` (tag `measured/1309-false-zero`; `examples/false_zero_study.rs`, macOS
arm64, release profile with `lto=thin`, `codegen-units=16`).
**Inputs:** [`signature-zero-tests.md`](signature-zero-tests.md) (#1287) for the test and grobx's
schedule; PR #1317 (#1296, open) for the run-test census and the output check's cost.
**Related:** #1184 (conventional F4's Monte Carlo contract), #1288, #1296, #1319, #955.

## 1. Results

1. **Per-test bound (§3, Theorem 1).** A run test reduces `s` combinations of a group `g` of
   rows that share one admissible pivot set `P`. It errs only when some row of `g` is outside
   `span(P)`. The probability is at most `p^{−s}` with uniform multipliers and `(p − 1)^{−s}` with
   nonzero ones. The multipliers must be uniform and independent of `(g, P)`. Nothing else about
   them is required: they need not be independent of other tests' multipliers.
2. **Only failing tests can err (§4, Lemma 2).** A test whose group lies in `span(P)` passes for
   every draw. Up to the first error, the probabilistic run is the exact run, so the tests that can
   err are exactly the tests the exact run would see *fail*. A failed test is observable.
3. **Whole-call bound with no cap (§4, Theorem 3).** Give the `j`-th test after `j − 1` failures
   the strength `s_j` with `(p − 1)^{−s_j} ≤ δ / (j(j + 1))`. Then `Pr[any false zero] ≤ δ` for
   every input, with no cap on the number of tests and nothing reported after the run. At
   `p ≈ 2^31` and `δ = 2^{−31}` this is `s = 2` up to about the 46,000th failure. A fixed cap `C`
   on *failed* tests at fixed `s` also gives `C·(p − 1)^{−s}`. A cap on *all* tests is looser than
   either and is not needed.
4. **After a false zero (§5).** The run still terminates (Theorem 4, from Gao–Volny–Wang's
   termination proof). The output is in the ideal, so its leading ideal is contained in the true
   one. It is wrong exactly when the two differ (Proposition 5). The output **can be a Gröbner
   basis of a smaller ideal**. A false zero at a generator's own row always gives the reduced basis
   of the other generators (Proposition 6). That happened in 84 of the 230 wrong outputs in §6.
5. **Detection (§7).** An S-pair-only check, Groebner.jl's `isgroebner` shape, **accepts every
   basis of a smaller ideal**, for every draw. In §6 it rejected none of those 84 wrong outputs. One
   random combination of the generators, reduced by the output, closes that gap. With both parts,
   a wrong output passes with probability at most `1/p` per combination, whatever happened during
   the run (Theorem 7). Then `Pr[wrong output returned] ≤ min(δ, p^{−s'})`. A known Hilbert series
   or solution count is a complete, deterministic detector (Corollary 8). In §6 the certificate
   and the two-part check each rejected all 230 wrong outputs, and no check rejected a correct one.
6. **Small fields (§8).** Multipliers from `GF(p^k)` are exactly `k` independent `GF(p)`
   combinations, so they bring neither a better bound nor a saving. What helps at `p = 2` and
   `p = 3` is bit-packing `k` combinations into one word per column, as in grobx's GF(2) sketches.
   A dual sketch kept in the annihilator of `span(P)` is sound, by the same union bound.
7. **Parallel schedules (§9).** The bound holds under any schedule that meets two conditions. A
   test may use only pivots admissible for every row of its group. Each test's multipliers must
   be a function of the seed and the test's identity, and never of timing or of the order in which
   tests finish. A shared random stream consumed in completion order breaks the proof.
8. **Threat model (§10).** The bound holds for every input when the seed is drawn after the input
   is fixed. With a fixed or published seed it holds only for inputs chosen independently of the
   seed. A chosen-after-seed input can defeat the test.
9. **Recommendation (§12).** This is publishable as a short note, and novelty is not the weak
   point. Theorems 3 and 7 and Proposition 6 are clean, and no prior work states them. It needs the
   M36 mode (#1296's census defers it) or a second engine to show the bound matters in practice.

## 2. Setting

The signature engine is `src/grobner/sigf4/engine.rs`. A batch is an F4-RB matrix (Eder–Faugère
§13). It has reducer rows, each with a signature and a distinct lead column, and target rows
`t_1 < … < t_m` in signature order. The serial pass reduces `t_i` by:

- the reducers with signature strictly below `t_i` (`ReducerBlock::admits`);
- the final rows of earlier targets that ended as elements.

A final row is *zero* (its signature joins the syzygy store), *singular* (the reducer at its lead
has signature exactly `t_i`, and it is discarded), or an *element*.

A **run** is a maximal stretch of targets that no reducer signature separates
(`signature-zero-tests.md` §5.1). Inside a run every target has the same admissible reducers `A`.
A **group** `g = (r_a, …, r_b)` is a stretch of one run, and `P = A ∪ {finals of elements t_i, i < a}`.
A **test** of `g` with strength `s` draws `λ^{(1)}, …, λ^{(s)} ∈ F^{|g|}`, reduces each
`c^{(l)} = Σ_i λ^{(l)}_i r_i` by `P`, and settles every row of `g` as zero if all `s` residues are
zero. Otherwise the rows are reduced one by one, exactly.

## 3. One test

**Lemma 0 (reduction is a projection).** Let `P` be a set of rows with distinct lead columns, and
let `ρ(v)` be the result of fully reducing `v` by `P`, eliminating every pivot column. Then `ρ` is
the linear projection along `span(P)` onto the vectors that are zero at every pivot column. In
particular, `ρ(v) = 0 ⇔ v ∈ span(P)`, whatever order the reduction takes.

*Proof.* `ρ(v)` lies in `v + span(P)` and is zero at every pivot column. Such a vector is unique.
Suppose two of them differ by `w = Σ β_j p_j ≠ 0`. Take the `j` with the leftmost lead column
among those with `β_j ≠ 0`. Every other `p_k` with `β_k ≠ 0` has its lead to the right of `p_j`'s,
so `w` is nonzero at `p_j`'s lead, which is a pivot column. Uniqueness makes `ρ` linear, and its
kernel is `span(P)`. ∎

**Lemma 1 (what the exact pass does with a group).** The exact serial pass settles every row of
`g` as zero if and only if `r_i ∈ span(P)` for every `i`.

*Proof.* If every `r_i ∈ span(P)`, induct along the group: `r_a, …, r_{i−1}` added no pivots, so
`r_i` is reduced by `P` alone and `ρ(r_i) = 0` by Lemma 0. Conversely, let `r_{i*}` be the first row
outside `span(P)`. The rows before it added no pivots, so `r_{i*}` reduces by `P` alone to
`ρ(r_{i*}) ≠ 0`. It ends singular or an element, not zero. ∎

**Theorem 1 (per-test bound).** Suppose `λ^{(1)}, …, λ^{(s)}` are independent of `(g, P)`, and
independent and uniform on `F^{|g|}` among themselves. If some row of `g` lies outside `span(P)`,
the test passes with probability at most `p^{−s}`. If the `λ` are uniform on `(F^*)^{|g|}`, the
bound is `(p − 1)^{−s}`. If every row lies in `span(P)`, the test passes for every draw.

*Proof.* By Lemma 0, `ρ(c^{(l)}) = Σ_i λ^{(l)}_i ρ(r_i)`. If all `ρ(r_i) = 0` this is zero for every
draw. Otherwise some column `q` and row `i_0` have `ρ(r_{i_0})_q ≠ 0`. Then
`ℓ(λ) = Σ_i λ_i ρ(r_i)_q` is a nonzero linear form. Fix every coordinate except `λ_{i_0}`.
Exactly one value of `λ_{i_0}` makes `ℓ` zero. That event has probability `1/p` under uniform
`F`, and at most `1/(p − 1)` under uniform `F^*`, since the bad value may be 0. The `s` draws are
independent, which gives the powers. ∎

Two remarks on the hypothesis:

- **The multipliers must not depend on `g` or `P`.** If they could, a draw orthogonal to
  `ρ(g)` would be allowed. Everything below arranges that `(g, P)` is fixed before the draw is
  made, or is a function only of things independent of it.
- **Combinations mix signatures harmlessly.** The test answers a conjunction of per-row questions
  ("is each `r_i` in `span(P)`"), and by Lemma 1 that conjunction is exactly the exact pass's
  verdict. No combination is ever used as a pivot or stored.

## 4. The whole call

Fix the input, the field, the test policy (trigger, group sizes, the strengths `s_j`), and the
engine's options. The **exact schedule** is the sequence of tests the run makes when every test
returns the exact verdict of Lemma 1. Call a test of the exact schedule **bad** if its group is not
inside `span(P)`. In the exact schedule a bad test fails.

**Lemma 2 (until the first error the run is the exact run).** Up to the moment of its first false
pass, the probabilistic run makes the tests of the exact schedule, in order, on the same `(g, P)`.
Its outcomes are the exact ones, so its pass/fail history and its rows are deterministic functions
of the input.

*Proof.* Induct on tests. A good test passes for every draw (Theorem 1), as in the exact schedule. A
bad test either fails, as in the exact schedule, or passes falsely, which is the first error. The
policy sees only outcomes, so its next decision is the exact schedule's. Between tests the engine
is deterministic. ∎

**Theorem 3 (whole-call bound, failure-indexed strengths).** Let the policy give a test strength
`s_j` when `j − 1` tests have failed so far, with `Σ_{j ≥ 1} (p − 1)^{−s_j} ≤ δ`. Draw each test's
multipliers uniformly from `(F^*)^{|g|}`, independently of the input. Then for every input,
`Pr[the run settles any row falsely] ≤ δ`.

*Proof.* By Lemma 2, the `j`-th bad test of the exact schedule, `B_j`, is a fixed `(g_j, P_j)`, and
the run reaches it only through `j − 1` failures. It then uses strength `s_j`. The first error, if
any, is a false pass at some `B_j`. So `Pr[error] ≤ Σ_j Pr[B_j passes] ≤ Σ_j (p − 1)^{−s_j} ≤ δ`.
Each term is Theorem 1 applied to a fixed `(g_j, P_j)`. ∎

Consequences:

- **Choice of `s_j`.** Take `(p − 1)^{−s_j} ≤ δ / (j(j + 1))`, whose sum telescopes to `δ`. Then
  `s_j = ⌈log_{p−1}(j(j + 1)/δ)⌉`, which grows like `2 log j / log p`.

  | Field | `δ` | `s` for failures 1 … J |
  |---|---|---|
  | `p ≈ 2^31` | `2^{−31}` | 2 up to `J ≈ 46,000`, then 3 up to about `2^31` |
  | `p ≈ 2^64` | `2^{−31}` | 1 up to `J ≈ 92,000` |
  | `p ≈ 2^64` | `2^{−64}` | 2 up to `J ≈ 2^32` |
  | 32003 | `2^{−31}` | 3 up to `J ≈ 124`, then 4 up to about 22,000 |

  `s` is the least integer with `(p − 1)^s ≥ J(J + 1)/δ`, so it is fixed while `J ≤ √((p − 1)^s δ)`.

- **A fixed cap.** At fixed `s`, stop testing after `C` failures (and reduce exactly from then on).
  The bad tests that can err are `B_1, …, B_C`, so `Pr ≤ C (p − 1)^{−s}`. #1184's `max_blocks`
  caps *all* tests. That is also sound, but it spends the cap on tests that cannot err.
- **What not to do.** Reporting the observed number of tests `T` afterwards and claiming
  `T·(p − 1)^{−s}` is not a bound. On the error event, `T` is a quantity of a run that has already
  diverged, and the statement conditions on its own outcome (`grobx-randomization.md`, *Failure
  model*).
- **The contract.** Use Theorem 3. It states `δ` before the run, needs no cap that could silently
  disable the mode on large inputs, and charges only for failures, which are the expensive event
  anyway. Report the seed and the failure count beside the result, as diagnostics, not as the bound.

## 5. What a false zero does

Zeebra's engine records a zero row's signature as a syzygy and rejects every later pair whose
signature it divides (`signature-zero-tests.md` §5.2). A false zero therefore loses one row and
adds one wrong syzygy entry, which can prune many later pairs.

**Theorem 4 (termination).** A run with any number of false syzygy entries terminates.

*Proof.* This follows Gao–Volny–Wang, Thm 3.1 (Math. Comp. 85 (2016); read in full). List the
elements in insertion order with their (signature, lead) pairs. If an earlier pair divided a later
one, the later element was either regular top-reducible by the earlier, which the engine's rows
exclude, or was produced from a pair covered by the earlier element, which the rewrite criterion
discards. Neither argument uses the syzygy store's correctness. A wrong entry only discards more
pairs. So the pairs form a sequence in which none divides a later one, and Dickson's lemma on
`F[x, y_1, …, y_m]` makes it finite. ∎

That is the theorem for GVW-type engines. For Zeebra's engine it holds to the extent that its
rewrite criterion (`ratio_rank`, `by_ratio`) discards every covered pair, which is its design
(Roune–Stillman §3.4). Empirically every one of the 1,020 injected runs in §6 finished, under a
basis cap of 20 times the exact run's element count.

**Proposition 5 (output).** Let `G` be the output after any false zeros, and `G*` the true reduced
basis.

- (a) `G ⊂ I`. Every row is a combination of monomial multiples of inputs and of earlier elements,
  and interreduction only subtracts multiples of elements.
- (b) `LT(G) ⊆ LT(I)`, from (a).
- (c) `G = G*` if and only if `⟨LT(G)⟩ = LT(I)`. If the lead ideals agree, (a) makes `G` a Gröbner
  basis of `I`, and since `G` is reduced and monic, uniqueness gives `G = G*`. The converse is
  immediate.
- (d) `⟨G⟩ ⊆ I` always, so the output never describes a *larger* ideal. Its variety is never
  smaller than the true one: a wrong output loses solutions to nothing but can add spurious
  ones.

**Proposition 6 (a false zero at a generator's own row).** Suppose the false zero falls on input
`f_i`'s own row, signature `lt(f_i) e_i`. Then the output is the reduced basis of
`⟨f_j : j ≠ i⟩`, provided the injection is the only error and the run does not hand off to
conventional F4 (#1140, graded-lex only), which repairs it.

*Argument.* Every signature in component `i` is `t·lt(f_i) e_i` (Schreyer-shifted, as the engine
seeds them), so the false entry divides all of them and every pair in component `i` is rejected.
Nothing earlier lives in component `i`: its own row is its first. No Koszul or pair signature
involving `f_i` is ever created, because `f_i` never becomes an element. What remains is the run on
the other generators with their order unchanged. This is checked directly in §6 (the
`equals_basis_without_input` column), not proved line by line against the engine.

So "a Gröbner basis of a smaller ideal" is a typical failure, not a corner case. Any test whose
group can contain an input row puts a whole generator at risk.

## 6. The fault-injection experiment

`SigF4Options::false_zero = Some(k)` (research-only) settles the `k`-th nonzero row of the serial
pass as zero, at the point where the exact pass classifies it. It is dropped before any later
target of its batch could pivot on it, which is what a false pass of a run test does. For each
system, `examples/false_zero_study.rs` injects every `k` in turn, one false zero per run, and
checks:

- whether the output equals F4's reduced basis;
- whether it lies in the ideal (normal form by `G*`);
- whether its leads cover `LT(I)`;
- whether it generates `I` (`f4(G) = G*`);
- whether it is a basis of its own ideal (its leads cover `f4(G)`'s);
- which of three checks reject it: the exact certificate (`certify_f4_output`); one random
  combination of `G`'s S-polynomials reduced by `G`; and that combination plus one random
  combination of the generators.

The engine is one worker, with no lanes. Records are in `research/1309-false-zero/`, and the
tables come from `summarize.py`.

Classes of wrong output: **smaller** is a Gröbner basis of an ideal strictly inside `I`;
**partial** generates `I` but is not a Gröbner basis of it; **neither** is both short and not a
basis.

| System | Order | Rows injected | Wrong | at input rows | smaller | partial | neither | S-pair check rejects | + generators rejects | Certificate rejects |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| katsura-4 | grevlex | 9 | 8 | 4 | 5 | 3 | 0 | 3 | 8 | 8 |
| cyclic-4 | grevlex | 7 | 7 | 4 | 4 | 3 | 0 | 3 | 7 | 7 |
| katsura-5 | grevlex | 16 | 7 | 5 | 6 | 1 | 0 | 1 | 7 | 7 |
| katsura-6 | grevlex | 25 | 7 | 6 | 7 | 0 | 0 | 0 | 7 | 7 |
| katsura-7 | grevlex | 46 | 8 | 7 | 8 | 0 | 0 | 0 | 8 | 8 |
| katsura-6/goldilocks | grevlex | 25 | 7 | 6 | 7 | 0 | 0 | 0 | 7 | 7 |
| cyclic-5 | grevlex | 44 | 27 | 5 | 5 | 22 | 0 | 22 | 27 | 27 |
| cyclic-6 | grevlex | 188 | 17 | 6 | 8 | 9 | 0 | 9 | 17 | 17 |
| eco-6 | grevlex | 37 | 13 | 6 | 6 | 7 | 0 | 7 | 13 | 13 |
| eco-7 | grevlex | 66 | 20 | 7 | 7 | 13 | 0 | 13 | 20 | 20 |
| noon-5 | grevlex | 82 | 76 | 5 | 5 | 71 | 0 | 71 | 76 | 76 |
| reimer-4 | grevlex | 63 | 18 | 4 | 4 | 14 | 0 | 14 | 18 | 18 |
| mq-square-6 | grevlex | 39 | 6 | 6 | 6 | 0 | 0 | 0 | 6 | 6 |
| mq-over-6x12 | grevlex | 40 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| katsura-6 | grlex | 165 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| cyclic-5 | grlex | 83 | 3 | 2 | 2 | 1 | 0 | 1 | 3 | 3 |
| eco-7 | grlex | 85 | 6 | 4 | 4 | 2 | 0 | 2 | 6 | 6 |
| **all** | | **1020** | **230** | **77** | **84** | **146** | **0** | **146** | **230** | **230** |

All systems are over GF(32003) except the Goldilocks row. `mq-square-6` is 6 dense quadratics in 6
variables. `mq-over-6x12` is 12 in 6, an inconsistent system (`G* = {1}`).

What the data say:

- **No run failed to finish, and every output was in the ideal** (Theorem 4, Proposition 5(a)).
- **Wrong ⇔ leads incomplete ⇔ certificate rejects**, on all 1,020 runs (Proposition 5(c)).
- **An input row's false zero gives a basis of a smaller ideal every time it changes the output.**
  77 of the 101 input-row injections changed it, all 77 into the *smaller* class. All 89 that did
  not hand off equal the reduced basis of the other generators (Proposition 6); 12 of those 89
  are unchanged because the generator is redundant (the inconsistent MQ row's 12). The other 12
  input-row runs are grlex runs that handed off and returned `G*`.
- **Seven non-input rows also gave a smaller-ideal basis.** Five are a degree-2 row of Katsura's
  last component, one per Katsura row; two are in Cyclic-6. So input rows are not the
  only way to lose a generator.
- **The S-pair-only check rejected exactly the *partial* class, 146 of 146, and none of the 84
  *smaller* outputs.** A Gröbner basis of a smaller ideal passes every S-pair check for every draw
  (Theorem 7). Adding one generator combination rejected all 230.
- **No check rejected a correct output.**
- **Graded-lex handoff repairs a false zero.** 248 faulty runs handed off (#1140), and every one
  returned `G*`. The handoff is conventional F4 on the elements plus the generators, so it is exact
  for any elements in `I` (`lead_ideal.rs`, module doc). The nine wrong grlex outputs are all runs
  where the fault suppressed the handoff.
- **Overdetermined rows absorb a false zero.** All 40 injections on `mq-over-6x12` left the output
  exact. That row is inconsistent: once some element is a constant, nothing is lost.
- **The field made no difference.** Katsura-6 gives identical counts over GF(32003) and Goldilocks.

What it does not show: one false zero per run, one worker, systems up to 188 nonzero rows. Two
false zeros could interact. The parallel cascade (`parallel_cascade`) refuses the injection.

## 7. Detection

**Theorem 7 (two-part output check).** Let `G` be reduced and monic with `G ⊂ I`. Draw, independently
of `G`:

- one uniform combination `S = Σ μ_{fg} S(f, g)` over `G`'s non-coprime S-pairs;
- one uniform combination `Φ = Σ ν_i f_i` of the generators.

Reduce `S` in matrix form: one F4 symbolic preprocessing of all the S-pair rows against `G`, then
the residue of the combined row. Reduce `Φ` by `G`. Accept if both residues are zero. If `G ≠ G*`,
the check accepts with probability at most `1/p`.

*Proof.* There are two cases, by Proposition 5.

- *`G` is not a Gröbner basis of `⟨G⟩`.* Some S-pair has a nonzero F4 residue against its
  reducers (Buchberger's criterion in F4 form). The matrix residue is linear by Lemma 0, so
  Theorem 1 with `s = 1` gives `1/p`.
- *`G` is a Gröbner basis of `J = ⟨G⟩ ⊊ I`.* Every S-pair residue is zero, so the first part
  accepts always. Normal form modulo a Gröbner basis is linear, and its kernel is `J`. Some `f_i`
  is not in `J`, so `NF(Φ) = Σ ν_i NF(f_i)` is a nonzero linear form in `ν`, which vanishes with
  probability `1/p`. ∎

The check's draws come after the run, and they depend on nothing the run did. So for any run:

`Pr[wrong output accepted] ≤ Pr[false zero] · max_G Pr[check accepts G | G wrong] ≤ min(δ, p^{−s'})`

where `s'` repeats the check. The guarantee to state is that one, not `δ` alone. Theorem 3 then
governs only how often the mode has to rerun exactly. The polynomial-division form used in §6 is
not linear on a non-basis, so it carries no bound in the first case. It rejected every wrong output
in §6 anyway.

**Cost.** Neither part is free. PR #1317 measured the S-pair part at 1.3–22% of the elimination
products (open, unmerged), and the certificate costs 1.23–1.78× the run
([`randomized-zero-acceptance.md`](randomized-zero-acceptance.md)). The generator part is one
normal form of one polynomial of input degree.

**Corollary 8 (complete deterministic detectors).** If the Hilbert series of `I` is known in
advance, comparing it with that of `⟨LT(G)⟩` detects every wrong output and never rejects a right
one, by Proposition 5(b–c): a strictly smaller lead ideal has a strictly larger Hilbert function in
some degree. For a zero-dimensional `I` of known degree `D` (a regular sequence's Bézout number, or
#1080's counts), `|standard monomials of LT(G)| = D` is the same test. Under such inputs the mode
becomes Las Vegas: it is never wrong, only sometimes slower.

## 8. Small fields

- **Extension-field multipliers buy nothing.** A combination with `λ ∈ GF(p^k)`, written in an
  `F_p` basis of `GF(p^k)`, is `k` combinations over `F_p` with independent uniform coefficient
  vectors. So it has exactly the bound and the work of `s = k` (`p^{−k}`).
- **Packing does help.** At `p = 2`, 64 combinations fit in one `u64` per column, and one packed
  reduction does all 64 with word XORs: about the cost of one dense row reduction, for `2^{−64}`.
  The test pays when a group's rows cost more than one dense combined row. #1317's census measures
  that row's fill.
- **A dual sketch is sound.** grobx's GF(2) plain run keeps random words `ψ` with `ψ(p) = 0` for
  every pivot `p`, and rules a row zero when `ψ(r) = 0`. For a signature engine, `ψ` must lie in
  the annihilator of the *admissible* `span(P)`, so it is re-projected as the run's admissible set
  grows. Projecting a uniform `ψ_0` onto `Ann(P)` along a complement is a surjective linear map, so
  `ψ` is uniform on `Ann(P)`. Then for `r ∉ span(P)`, `Pr[ψ(r) = 0] = p^{−k}` for `k`-word sketches.
- **Sketches can be shared.** Reusing one `ψ_0` across tests is fine, because Theorem 3 needs only
  each test's marginal. The failure-indexed allocation then needs fresh width per failure, so with
  a fixed width use the cap form: `C` sketched nonzero rows at `k = 128` give `C·2^{−128}`.

## 9. Parallel schedules

Theorem 3's proof uses two facts: each test's `(g, P)` is fixed before its draw, and the draw is
uniform and independent of it. A parallel schedule keeps the bound if:

1. **Admissibility.** `P` contains only pivots admissible for *every* row of the group: reducers of
   signature below the group's least, and finals of targets below it. A subset of the admissible
   pivots (some not yet published) is sound, and only loses passes. A pivot from a target at or
   above the group's signatures is not a signature-safe operation, and a pass that used one is not
   a syzygy, whatever the probability.
2. **Draws keyed by identity.** Each test's multipliers are a function of `(seed, batch, the
   group's signature range)`: a counter-mode generator such as ChaCha with that nonce. They must
   never be drawn from a shared stream in completion order. Otherwise timing decides which draw
   meets which group, while timing also decides `P`, and the independence the proof needs is gone.

With both, the run's tests up to the first error are a function of the input and the timing only,
each test's draw is uniform given them, and the union bound goes through for every interleaving.
#1317's speculative schedule (test every long run in Phase A) satisfies (1) if Phase A reduces only
against the reducer block, which is admissible for every target of a run.

## 10. Threat model

The probability is over the seed, so the bound holds **for every input fixed before the seed is
drawn**. Three regimes:

- **Fresh entropy per call** (OS random): the bound holds for all inputs, including adversarial
  ones, provided the adversary does not see the seed before choosing the input. This should be the
  mode's default.
- **Fixed, recorded seed** (reproducibility): the bound holds for inputs chosen independently of
  the seed. It does not hold for an input crafted against that seed. Finding such an input is a
  search over systems whose exact runs put a group's residues in the kernel of known
  multipliers. That is feasible in principle, and we know of no one who has done it.
- **Pseudorandom draws:** the statements hold for a truly random seed expanded by a secure PRG,
  up to that PRG's distinguishing advantage.

The bound always assumes that the field arithmetic and the exact parts of the engine are correct.
It covers only the zero test.

## 11. Prior art

How each source was read: **T** full text, **S** secondary sources only.

| Source | What it bears on | Read |
|---|---|---|
| Gao–Volny–Wang, *A new framework for computing Gröbner bases*, Math. Comp. 85 (2016) (ePrint 2010/641; the author's copy `gvw_R130704.pdf`) | Thm 2.4: a strong Gröbner basis ⇔ every J-pair covered. The syzygy criterion (Cor. 2.5) is the special case of covering by `(T, 0)`, so a false `H` entry breaks the hypothesis `G ⊂ M`. Thm 3.1's termination proof never uses `H`'s correctness, which is Theorem 4 here. No randomization anywhere | T |
| Arnold, *Modular algorithms for computing Gröbner bases*, JSC 35 (2003) | Tests primes before lifting and verifies with Hilbert functions, for homogeneous ideals only. The same detector as Corollary 8, used for unlucky primes, not for zero tests | S (abstract; Idrees–Pfister–Steidel arXiv:1005.5663 and Hofstadler–Levandovskyy arXiv:2502.11606 restate it) |
| Traverso, Gröbner trace algorithms (1988) | Trace and learn on one prime, replay on others. Its failure mode (an unlucky trace) is detected the same way, by comparing leads | S |
| Noro–Yokoyama, modular RUR | Probabilistic modular reconstruction checked afterwards. No in-run zero test | S |
| Eder–Hofmann | Signature algorithms over rings. No randomized zero test found | S |

None of these, nor anything #1287 read (`signature-zero-tests.md` §4), states a randomized zero
test for a signature engine, a bound for one, or what happens after a false syzygy. The closest
are the modular methods' Hilbert-function checks. Those detect the failure Corollary 8 detects,
for a different cause.

## 12. Recommendation to the owner

**Worth a short write-up (arXiv, about 8 pages).** No prior work states these:

- the conjunction argument and the failure-indexed whole-call bound (Theorems 1 and 3);
- the failure model, including Proposition 6 (a false zero at a generator's own row silently
  deletes that generator);
- the two-part check, which closes a gap that the standard randomized check (Groebner.jl's) leaves
  open (Theorem 7, with §6's 84 of 84).

What it needs beyond this issue:

1. **A practical case.** #1296's census defers the signature mode: the run test skips 58–67% on
   Katsura but under 25% elsewhere (#1317). A note is stronger with a measured engine, either
   Zeebra's after #1319 lengthens its runs or a reproduction of grobx's.
2. **Proposition 6 proved against the engine.** Here it is argued, and confirmed on 89 runs.
3. **Two false zeros, and the parallel schedule.** Repeat the injection with pairs of rows, and
   with the cascade, once it accepts the hook.
4. **The matrix-form S-pair check, measured.** §6 used polynomial division.

**For M36's contract**, whatever the write-up:

- the mode takes `δ` and allocates `s_j` by failures (Theorem 3), with no cap;
- it always runs the two-part output check, and states `min(δ, p^{−s'})`;
- where the Hilbert series or the degree is known, it runs that check and becomes Las Vegas;
- the seed comes from OS entropy, recorded and overridable;
- multi-worker tests draw by test identity.

This changes #1184's contract only in replacing a cap on all tests by failure-indexed strengths.
