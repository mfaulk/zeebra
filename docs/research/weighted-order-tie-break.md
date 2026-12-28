# Weighted monomial orders: the graded-lex order with a last-variable tie-break, and what adopting it cost

**Verdict:** adopted for weighted monomial order support

**Measured at:** publication bound `2b8aa354`…`43ff9fa4` — the commits that published these figures,
recovered from git rather than recorded at the time ([§10](external-comparison-protocol.md#10-the-commit-and-what-a-publication-bound-is)).

**This note is what stayed of `griffin-freelunch.md` when it moved out (#2534).** The complete
original — the published-witness reproduction, the FreeLunch criterion and the measured fixture —
lives in the repository that owns the models; zeebra's history preserves it at the commit the
removal PR names. What the order code cites is kept here: the order itself, and the corrections
§10 of the original made to its own cost estimate.

## The order

Definition 2 of the FreeLunch paper, with the weight vector of Construction 1. For a weight vector
`w = (w_0, …, w_{n−1})`:

```
x^A ≺ x^B  ⟺  Σ w_i A_i < Σ w_i B_i
              or  (Σ w_i A_i = Σ w_i B_i  and  ∃k: A_j = B_j ∀ j > k, and A_k < B_k)
```

So it is a **weighted graded lexicographic order whose tie-break reads the variables from the
*last* index down**, with `x_0 ≺ x_1 ≺ … ≺ x_{n−1}`. Two components, both of which Zeebra lacked:

1. **Non-unit integer weights** in the grading. The weight vector is derived, not assumed — for the
   motivating family the weights are powers of a base (e.g. `(1, 7, 49)`), which no relabelling of
   variables reaches under any of the three unweighted orders: the weighted degree is a genuinely
   different grading from total degree.
2. **The reversed variable order** in the tie-break. This *is* reachable for free: reversing the
   exponent indices in the problem encoding turns this tie-break into Zeebra's
   `GradedLexicographic` tie-break. It is a labelling convention, not a capability.

Note what the order is **not**. It is not grevlex (grevlex favours the *smaller* exponent on the
right-most variable; this order favours the larger). It is not a block or elimination order. It is
not a general matrix order — a single weight row plus a lex tie-break suffices, which is the
cheapest point in the weighted-order design space.

## What #306 landed, and the one thing the cost estimate got wrong

The capability was priced at "a day of mechanical refactoring plus a day of test repair, dominated
by the signature change" — 678 mentions of `MonomialOrder` and 134 functions taking one by value.
**Neither route was necessary.** `MonomialOrder::Weighted(&'static WeightedOrder)` keeps the type
`Copy`, non-generic, and two words wide, so every one of those 134 signatures accepts a weighted
order **unchanged**. The weight vector's arity cannot be checked by the type system, so `cmp`
asserts it at run time — and the assertion stays in release builds: a weight vector zipped short
against an exponent vector is a consistent order on a *different* ring, which is wrong without
being obviously wrong.

What changed outside `src/poly/multivariate/monomial_order.rs` was five `match` arms the compiler
demanded, all in `src/grobner/external/`, plus one guard per adapter. **Weighted orders are refused
by every external comparand**, because a weighted instance has no verified textual contract:
`order_tag` is deliberately non-injective for weighted orders and `order_from_tag` refuses the tag
back, which is what makes a weighted instance unconstructible from a textual contract (#625).

**#624 verified Singular's, so the convention is pinned rather than assumed.** Measured on
monomials whose weighted degrees tie, where only the tie-break can decide:

| Zeebra `WeightedTieBreak` | Singular | measured on |
|---|---|---|
| `Lexicographic` | `Wp(w)` | `x z^2` vs `y^3` at unit weights → `x z^2`, as `Dp` |
| `ReverseLexicographic` | `wp(w)` | the same pair → `y^3`, as `dp` |
| `LastVariableFirst` | `Wp(w` reversed`)` on the **reversed labelling** | `x^49` vs `z` at `(1,7,49)` → `z`, where `Wp(1,7,49)` gives `x^49` |

`tools/weighted_reference_bases.sing` pins all three and `grobner::weighted_reference_bases` is the
differential test, on two systems chosen so that every pair of tie-breaks differs on one of them.
Swapping any two labels fails it.

**Why the tie-break is the whole correctness surface.** The motivating construction sets
`wt(x_i) = wt(LM(q_i))/α` **exactly**, so in every modelling equation `p_i = x_i^α − q_i` the pure
power and the tail have the *same* weighted degree: the grading decides nothing there; the
tie-break decides everything. Choosing grevlex's tie-break by mistake does not fail — it returns a
different leading ideal from the same polynomials. The committed fixture systems assert, under the
derived weight vector, the leading monomials, the pairwise-coprime criterion and the quotient
dimension `D_I` (441 and 9261), with the dimension read through a fourth independent route
(`QuotientBasis::new(generators, weighted_order)`) beside the closed form, the symbolic build and
Singular's `vdim`; substituting grevlex's tie-break fails four of those tests, including both
`D_I` checks — which is the only reason to trust the tie-break at all.

**The second half of the capability was mostly already there.** `MultivariatePolynomial::normal_form(divisors, order)`
has always reduced against a caller-supplied divisor set under a caller-supplied order, and once
the order is weighted it is already the reduce-against-this-basis operation. What was genuinely
missing was the **contract**, not the loop: `normal_form_modulo` states it — given a Gröbner basis
under `order`, the result is *the* normal form, independent of the basis permutation, zero exactly
on ideal members, linear in the dividend — and refuses the two preconditions that can be checked
cheaply (an all-zero basis, and a weighted order whose arity is not the ring's). Alongside it,
`grobner::leading_monomials_are_pairwise_coprime` turns the one-line argument into a function:
pairwise coprime leading monomials make Buchberger's first criterion dispose of every S-pair, so
the set is a Gröbner basis with **no reduction performed** — `O(k²N)`, and the answer to "no way to
assert that input generators already form a Gröbner basis".
