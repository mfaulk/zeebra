# Resource-aware solving: the memory-labeling rule, the planner's knowledge boundary, and why grevlex-first

**Verdict:** adopted. The findings the planner and solver doc comments cite, kept here when the M21
milestone document moved out (#2534); the milestone's experiment-infrastructure half and its
acceptance criteria live in the repository that owns the models, which holds the complete original.

**Measured at:** publication bound `2b8aa354`…`43ff9fa4` — the commits that published these figures,
recovered from git rather than recorded at the time ([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)).

## 1.2 Estimated bytes are not measured bytes, by a factor of four

Measured, not asserted. katsura-7 under lex at `F4Options::default()`:

| | |
|---|---:|
| `max_live_nonzeros` crossed at | 20,003,295 entries |
| which `max_live_bytes` accounts as | 320 MB |
| process peak RSS | **1,303 MB** |
| time spent before the refusal | **28.6 s** |

A 4.1x gap, and it is not a defect in the accounting — `MILESTONE-LARGE-PRIME-FIELDS.md` §5.2 lists
what the entry budget deliberately omits (the monomial-to-column map, the basis's term vectors, the
backend's dense buffer, allocator overhead). Every memory figure must be labelled with which of
four things it is:

1. **mathematical dimensions** — `max_live_nonzeros`, `quotient_dimension`,
2. **representation entries and cells** — what the entry budgets count,
3. **estimated allocated bytes** — `F4Statistics::peak_live_bytes`, `FglmMemory`,
4. **measured process RSS** — `util::peak_resident_bytes`.

A configured budget is a cooperative limit on (2) stated in (3). It is not a guarantee about (4).
Two figures to keep apart within (3): the count in the *error* is the live count at the crossing,
while `max_live_nonzeros` is the peak of the last elimination that *finished* — lower by
construction, because the batch that crossed the budget never completed, so its peak was never
recorded. Neither is wrong; they answer different questions, and a report that quoted one as the
other would overstate or understate by a batch.

## 3.1 Preconditions, and when each is knowable

| precondition | needed by | knowable before a Gröbner basis? |
|---|---|---|
| `I` is zero-dimensional | both routes | **no** |
| `D = dim_F R/I` | FGLM's span budget | **no** |
| the staircase's shape | FGLM's operator cost | **no** |
| `n`, `m`, degrees, sparsity | nothing, today | yes |

The second column is the whole difficulty. Zero-dimensionality is decided by `classify_ideal` from
a basis's leading monomials, and `D` by enumerating standard monomials — both *after* F4. Before
F4, a planner knows only the input's shape, and **the number of equations against the number of
variables is not a proof of dimension**: cyclic-4 is 4 equations in 4 variables and is
positive-dimensional (§4 of the moved original, measured). Structural analysis is therefore
diagnostics, never a dimension claim, and the planner is written as two phases with the knowledge
boundary between them explicit.

## 4.3 The policy conclusion the baseline forces

The two routes crisscross exactly as the plan expects: katsura-7 is solvable **only** by
conversion, planted-12 **only** directly. But the baseline says something the plan does not:

> **Failure is not symmetrically priced.** katsura-7's direct attempt burns **28.3 seconds** and
> 1.3 GB before refusing. planted-12's conversion attempt refuses after **36 ms**. A fallback
> policy that tries direct first and converts on failure costs 28.3 s on katsura-7; one that
> converts first and falls back to direct costs 37 ms on planted-12 and 47 ms on katsura-7.
> **Grevlex-first is better by 600x in the worst case on this corpus.**

And the reason is structural rather than incidental, which is what makes it worth building a policy
on. FGLM's binding budget — the span's `2D² + D(D+1)/2` dense cells — is computed from `D` and
checked **before anything is allocated**, so a refusal costs one quotient-basis enumeration. F4's
binding budget is discovered *during* elimination, after every row operation, so a refusal costs
the whole elimination up to the crossing. One route can say "no" cheaply by construction and the
other cannot.

Note what this contradicts. `SolveStrategy::DirectLexF4` was the `#[default]`, and its doc comment
said it is "the conservative choice". On this corpus and under automatic fallback it is the
*expensive* choice, because the conservative question is not "which route usually wins" but "which
route's failure is affordable". The ordering could invert on a system whose grevlex basis is itself
out of reach.

Three smaller results, recorded so they are not rediscovered:

- Conversion is faster than direct on **every** katsura and cyclic row here (3.5x on katsura-6,
  17x on cyclic-6) and slower on **every** planted row. The planted family's quotient dimension is
  `4^(n/2)`, so FGLM's cost is exponential in `n` where its lex basis stays trivial.
- cyclic-4 is refused as positive-dimensional by both routes at 0.1 ms, from the first basis
  computed. The cheap case is genuinely cheap, and no planner needs a heuristic for it.
- The `no-F-point` and `inconsistent` rows cost nothing and reach the right mathematical answer by
  both routes — except that the solver cannot report which of the two it reached (§1.1 of the moved
  original).
