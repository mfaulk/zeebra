//! Division and normal forms for sparse multivariate polynomials.

use std::cmp::Ordering;

use crate::{poly::MonomialOrder, FiniteField, Monomial};

use super::{heap_division, sparse_multivariate_polynomial::SparseMultiPoly};

impl<const N: usize, F: FiniteField> SparseMultiPoly<N, F> {
    /// Divides `self` by `divisor` and returns the quotient and remainder.
    pub fn div_rem(&self, divisor: &Self, order: MonomialOrder) -> (Self, Self) {
        assert!(!divisor.is_zero(), "cannot divide by the zero polynomial");

        // `working` holds what is left to reduce; `remainder` collects the terms that cannot be.
        let mut working = self.clone();
        let mut quotient = SparseMultiPoly::zero();
        let mut remainder = SparseMultiPoly::zero();
        let divisor_lead = divisor.leading_term(order);

        while !working.is_zero() {
            let lead_term = working.leading_term(order);
            match lead_term.checked_div(&divisor_lead) {
                Some(q) => {
                    let q: SparseMultiPoly<N, F> = q.into();
                    working -= &q * divisor;
                    quotient += q;
                }
                None => {
                    // An irreducible leading term does not end the division: lower terms may
                    // still be divisible. Set it aside and carry on, so that no monomial of the
                    // remainder is divisible by the divisor's leading term.
                    let lead: SparseMultiPoly<N, F> = lead_term.into();
                    working -= lead.clone();
                    remainder += lead;
                }
            }
        }

        (quotient, remainder)
    }

    /// Divides `self` by each of the `divisors` and returns the quotients and remainder.
    ///
    /// # Arguments
    /// * `divisors` - Nonzero divisors f_0, f_1, ..., f_{k-1}.
    /// * `order` - The monomial order.
    ///
    /// # Returns
    ///  f = q_0 * f_0 + q_1 * f_1 + ... + q_{k-1} * f_{k-1} + r, such that no monomial in r
    /// is divisible by the leading term of any divisor. The result is not necessarily unique,
    /// and may depend on the order of the divisors.
    /// Reduce `self` to normal form modulo `divisors`, discarding the quotients.
    ///
    /// Returns the remainder `multi_div_rem` would produce: no monomial of it is divisible by
    /// the leading term of any divisor. As with `multi_div_rem` the result depends on the order
    /// of the divisors, since the first whose leading term divides is the one applied.
    ///
    /// This is the operation Gröbner basis computation spends its time in, so it avoids the
    /// costs `multi_div_rem` pays for the quotients it does not need:
    ///
    /// - Terms are held in a vector sorted by `order`, so the leading term is the last element
    ///   and extracting it is constant time rather than a scan of the whole polynomial.
    /// - Each divisor's leading term and tail are computed once, not once per reduction step.
    /// - Reduction subtracts the divisor's tail by merging two sorted sequences, which is linear
    ///   and allocation-free given a reused buffer, rather than building a polynomial and
    ///   rebuilding a hash map.
    /// - The remainder is appended to, rather than accumulated with `+=`, which rebuilt its map
    ///   on every term.
    ///
    /// Sortedness survives the merge because monomial orders are multiplicative: multiplying a
    /// sorted sequence of terms by a monomial preserves their order.
    pub fn normal_form(&self, divisors: &[Self], order: MonomialOrder) -> Self {
        let mut counts = NormalFormCounts::default();
        let mut repeats = CrossCallRepeats::default();
        self.normal_form_counting::<false>(divisors, order, &mut counts, &mut repeats)
    }

    /// [`normal_form`](Self::normal_form), also returning what it cost in operations.
    ///
    /// Same code, same result — the counting is a const-generic parameter, so the uncounted path
    /// compiles the increments away and the counted path cannot drift from it.
    ///
    /// # Why this exists
    ///
    /// `docs/research/groebner-jl-gap.md` §4 attributes final interreduction's 13 871x against
    /// Groebner.jl to intermediate expression swell and then says the attribution is **inferred,
    /// not measured**: nothing counted terms popped or divisor tests. These counters settle it.
    /// `terms_popped` far exceeding the remainder's term count is swell; `terms_popped` close to
    /// it with `divisor_tests` large is scan cost. They point at different fixes.
    pub fn normal_form_counted(
        &self,
        divisors: &[Self],
        order: MonomialOrder,
    ) -> (Self, NormalFormCounts) {
        let mut counts = NormalFormCounts::default();
        let mut repeats = CrossCallRepeats::default();
        let remainder =
            self.normal_form_counting::<true>(divisors, order, &mut counts, &mut repeats);
        (remainder, counts)
    }

    /// [`normal_form_counted`](Self::normal_form_counted) accumulating into a caller's counters,
    /// so that a *sequence* of reductions can be described by one record.
    ///
    /// The `CrossCallRepeats` tracker is the reason this exists: it is the only counter here
    /// that cannot be summed after the fact, because what it measures is a relation **between**
    /// calls. #569 asks how much of the final interreduction's work recurs across basis elements,
    /// and that question is unanswerable from per-call counts however they are folded together.
    pub fn normal_form_counted_into(
        &self,
        divisors: &[Self],
        order: MonomialOrder,
        counts: &mut NormalFormCounts,
        repeats: &mut CrossCallRepeats<N>,
    ) -> Self {
        self.normal_form_counting::<true>(divisors, order, counts, repeats)
    }

    fn normal_form_counting<const COUNT: bool>(
        &self,
        divisors: &[Self],
        order: MonomialOrder,
        counts: &mut NormalFormCounts,
        repeats: &mut CrossCallRepeats<N>,
    ) -> Self {
        // A zero divisor can never reduce anything, so drop them here rather than testing in the
        // inner loop. `multi_div_rem` reaches the same conclusion by failing to divide.
        let reducers: Vec<Reducer<N, F>> = divisors
            .iter()
            .filter(|d| !d.is_zero())
            .map(|d| Reducer::new(d, order))
            .collect();
        self.reduce_by::<COUNT>(&reducers, order, counts, repeats)
    }

    /// The merge route's reduction loop, against reducers already built.
    pub(super) fn reduce_by<const COUNT: bool>(
        &self,
        reducers: &[Reducer<N, F>],
        order: MonomialOrder,
        counts: &mut NormalFormCounts,
        repeats: &mut CrossCallRepeats<N>,
    ) -> Self {
        if reducers.is_empty() {
            return self.clone();
        }

        let mut working = sorted_terms(self, order);
        let mut remainder: Vec<(Monomial<N>, F)> = Vec::new();
        let mut scratch: Vec<(Monomial<N>, F)> = Vec::new();

        if COUNT {
            counts.calls += 1;
            counts.reducers += reducers.len();
            counts.dividend_terms += working.len();
            repeats.begin_call();
        }

        // One fingerprint per reducer, taken once a call rather than once a step. A reducer's
        // tail is fixed for the whole call — the reducer set is rebuilt from the divisors on
        // entry — so this is the cheapest place the identity of the tail can be captured, and
        // `CrossCallRepeats` needs it to tell a repeated pair from a *reusable* one.
        let tail_fingerprints: Vec<u64> = if COUNT {
            reducers.iter().map(|r| tail_fingerprint(&r.tail)).collect()
        } else {
            Vec::new()
        };

        while let Some((lead_monomial, lead_coefficient)) = working.pop() {
            if COUNT {
                counts.terms_popped += 1;
                counts.max_working_terms = counts.max_working_terms.max(working.len() + 1);
            }
            // The counter increments inside the scan, because a scan that stops early tested
            // fewer reducers than the basis holds and the mean scan length is the thing worth
            // knowing. `COUNT` is a const generic, so the uncounted path compiles this to the
            // bare `find_map` — which it has to, since this closure runs once per reducer per
            // term popped and is the innermost loop in the stage.
            let tests_before_scan = if COUNT { counts.divisor_tests } else { 0 };
            let applicable = reducers.iter().find_map(|reducer| {
                if COUNT {
                    counts.divisor_tests += 1;
                }
                lead_monomial
                    .checked_div(&reducer.lead_monomial)
                    .map(|quotient| (reducer, quotient))
            });

            match applicable {
                Some((reducer, quotient_monomial)) => {
                    // The quotient term times the divisor's leading term is exactly the term just
                    // popped, so only the divisor's tail still has to be subtracted.
                    let quotient_coefficient = match reducer.lead_inverse {
                        Some(inverse) => lead_coefficient * inverse,
                        None => lead_coefficient,
                    };
                    if COUNT {
                        counts.reduction_steps += 1;
                        counts.tail_terms_merged += reducer.tail.len();
                        counts.terms_rewritten += working.len();
                        // The scan stops at the reducer it applies, so the tests it performed
                        // name that reducer's index. Derived rather than carried, because the
                        // alternative is an `enumerate` inside the closure that runs once per
                        // reducer per term popped — the innermost loop in the stage.
                        let index = counts.divisor_tests - tests_before_scan - 1;
                        repeats.record_step(
                            quotient_monomial,
                            reducer.lead_monomial,
                            tail_fingerprints[index],
                        );
                    }
                    subtract_shifted::<N, F, COUNT>(
                        &mut working,
                        &mut scratch,
                        &reducer.tail,
                        &quotient_monomial,
                        quotient_coefficient,
                        order,
                        counts,
                    );
                }
                None => remainder.push((lead_monomial, lead_coefficient)),
            }
        }

        if COUNT {
            counts.remainder_terms += remainder.len();
        }

        Self::new(&remainder)
    }

    /// The normal form of `self` modulo the ideal generated by a **caller-supplied** basis.
    ///
    /// # Why this exists next to [`normal_form`](Self::normal_form)
    ///
    /// `normal_form` reduces against any divisor set and makes no promise about the answer beyond
    /// its own documentation: the first divisor whose leading term divides is the one applied, so
    /// the remainder is in general a function of the order the divisors arrive in. That is the
    /// right contract for Buchberger, which reduces against a set it is in the middle of building.
    ///
    /// It is not the contract a caller wants when it brings a Gröbner basis of its own —
    /// FreeLunch's `sysGen` and `matGen` reduce against the input system, which is a Gröbner basis
    /// under a weighted order by Buchberger's first criterion and is never computed by a Gröbner
    /// engine at all (`docs/research/griffin-freelunch.md` §1.4, §4.2). This entry point states
    /// that contract and checks the two preconditions that can be checked cheaply.
    ///
    /// # Guarantee
    ///
    /// If `basis` is a Gröbner basis of `I` under `order` — see
    /// `leading_monomials_are_pairwise_coprime`
    /// for a sufficient certificate that costs no reduction — then the result is *the* normal form
    /// of `self` modulo `I`: independent of the order the basis is given in, zero exactly when
    /// `self ∈ I`, and `F`-linear in `self`. If `basis` is not a Gröbner basis the result is still
    /// a valid remainder, but none of those three hold; that precondition is the caller's, because
    /// deciding it in general is the Gröbner basis computation this entry point exists to avoid.
    ///
    /// # Errors
    /// [`NormalFormError::NoDivisors`] if no element of `basis` is nonzero, and
    /// [`NormalFormError::OrderArity`] if `order` is weighted with an arity other than `N`.
    pub fn normal_form_modulo(
        &self,
        basis: &[Self],
        order: MonomialOrder,
    ) -> Result<Self, NormalFormError> {
        if let Some(weights) = order.arity() {
            if weights != N {
                return Err(NormalFormError::OrderArity {
                    weights,
                    variables: N,
                });
            }
        }
        // Refused rather than treated as the identity. `normal_form` returns the dividend
        // unchanged here, which is the correct remainder modulo the zero ideal and the wrong
        // answer to give a caller whose basis failed to arrive.
        if basis.iter().all(Self::is_zero) {
            return Err(NormalFormError::NoDivisors);
        }
        Ok(self.normal_form(basis, order))
    }

    /// [`normal_form`](Self::normal_form) by the chosen [`DivisionRoute`].
    ///
    /// Every route returns the same remainder, bit for bit: the reduction applies the first divisor
    /// whose leading term divides the current leading term, whichever structure holds the terms
    /// still to be reduced.
    pub fn normal_form_with(
        &self,
        divisors: &[Self],
        order: MonomialOrder,
        route: DivisionRoute,
    ) -> Self {
        match route {
            DivisionRoute::Merge => self.normal_form(divisors, order),
            DivisionRoute::Heap => heap_division::normal_form(self, divisors, order),
        }
    }

    /// [`multi_div_rem`](Self::multi_div_rem) by the chosen [`DivisionRoute`], with the same
    /// quotients and remainder from every route.
    ///
    /// # Panics
    /// As `multi_div_rem`: if `divisors` is empty or every divisor is zero.
    pub fn multi_div_rem_with(
        &self,
        divisors: &[Self],
        order: MonomialOrder,
        route: DivisionRoute,
    ) -> (Vec<Self>, Self) {
        match route {
            DivisionRoute::Merge => self.multi_div_rem(divisors, order),
            DivisionRoute::Heap => heap_division::multi_div_rem(self, divisors, order),
        }
    }

    pub fn multi_div_rem(&self, divisors: &[Self], order: MonomialOrder) -> (Vec<Self>, Self) {
        assert!(!divisors.is_empty());
        assert!(divisors.iter().any(|d| !d.is_zero()));

        // Working copy of self.
        let mut p = self.clone();

        // Remainder
        let mut r = SparseMultiPoly::zero();

        // Quotients q_0, q_1, ..., q_{k-1}
        let mut quotients = vec![SparseMultiPoly::zero(); divisors.len()];

        while !p.is_zero() {
            // True if the leading term of p is divisible by the leading term of some divisor[i].
            let mut divisor_found = false;
            for (i, divisor) in divisors.iter().enumerate() {
                // x = lt(p) / lt(divisor_i)
                if let Some(x) = p
                    .leading_term(order)
                    .checked_div(&divisor.leading_term(order))
                {
                    quotients[i] += SparseMultiPoly::from(&x);
                    p -= &x.into() * divisor;
                    divisor_found = true;
                    break;
                }
            }
            if !divisor_found {
                r += SparseMultiPoly::from(p.leading_term(order));
                p -= SparseMultiPoly::from(p.leading_term(order));
            }
        }

        (quotients, r)
    }
}

/// How [`normal_form_with`](SparseMultiPoly::normal_form_with) and
/// [`multi_div_rem_with`](SparseMultiPoly::multi_div_rem_with) hold the terms still to be reduced.
///
/// The routes differ in cost and never in result. `Merge` is the default and what the normal
/// forms of this crate use; `Heap` exists so the two can be A/B'd on the same input, and
/// `docs/research/interreduction-cost.md` §3j records what that measured.
/// [`exact_div`](SparseMultiPoly::exact_div) is the one caller on `Heap`
/// (`docs/research/2450-heap-exact-division.md`).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum DivisionRoute {
    /// A sorted working polynomial, rewritten by a windowed merge on every reduction step.
    #[default]
    Merge,
    /// Monagan and Pearce's heap division (J. Symbolic Comput. 46 (2011) 807–822): the working
    /// polynomial is never materialized. A heap holds the next unmerged term of each
    /// `quotient term * divisor tail` product, so a step costs `O(log k)` comparisons in the
    /// number `k` of live products rather than a pass over the working polynomial.
    Heap,
}

/// Why [`normal_form_modulo`](SparseMultiPoly::normal_form_modulo) refused to reduce.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NormalFormError {
    /// Every element of the basis is zero, or there are none, so there is nothing to reduce by.
    NoDivisors,

    /// A weighted order's weight vector has a different arity than the polynomial ring.
    ///
    /// Reported here because the alternative is a panic from
    /// [`MonomialOrder::cmp`](crate::MonomialOrder::cmp) partway through a reduction, which says
    /// what went wrong but not which of the separately assembled halves — the order or the
    /// system — is the one that is wrong.
    OrderArity { weights: usize, variables: usize },
}

impl std::fmt::Display for NormalFormError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoDivisors => write!(f, "the basis has no nonzero element to reduce by"),
            Self::OrderArity { weights, variables } => write!(
                f,
                "the order has {} weights but the ring has {} variables",
                weights, variables
            ),
        }
    }
}

impl std::error::Error for NormalFormError {}

/// What a [`normal_form`](SparseMultiPoly::normal_form) reduction cost, in operations.
///
/// Durations say a reduction was slow. These say *why*, and the two candidate answers need
/// different fixes:
///
/// - **Swell.** `terms_popped` far exceeding `remainder_terms` means the working polynomial grew
///   through intermediates the answer does not contain. The fix is not a faster inner loop; it is
///   not building the intermediates, which is what a matrix formulation does.
/// - **Scan cost.** `terms_popped` close to `remainder_terms` with `divisor_tests` large means the
///   reducer search dominates. The fix is an index over leading monomials.
/// - **Rewrite cost.** `terms_rewritten` far exceeding `tail_terms_merged` means `subtract_shifted`
///   is copying terms no divisor tail touches, which is what windowing the merge removes.
///
/// Accumulates across calls, so one value can describe a whole interreduction.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct NormalFormCounts {
    /// Reductions performed, i.e. calls that got past the empty-divisor-set shortcut.
    pub calls: usize,
    /// Nonzero divisors seen, summed over calls. Divided by `calls`, the mean basis size reduced
    /// against.
    pub reducers: usize,
    /// Terms in the dividends, summed over calls — the input size, for comparison with
    /// `terms_popped`.
    pub dividend_terms: usize,
    /// Terms taken off the working polynomial. **The swell measure**: every term the reduction
    /// ever had to look at, including ones created by substituting divisor tails.
    pub terms_popped: usize,
    /// `Monomial::checked_div` calls in the reducer search. With a linear scan this is on the
    /// order of `terms_popped` times `reducers / calls`.
    pub divisor_tests: usize,
    /// Terms popped that a divisor applied to, as opposed to being set aside as irreducible.
    pub reduction_steps: usize,
    /// Divisor-tail terms merged in, summed over reduction steps — the work a reduction step
    /// genuinely owes.
    pub tail_terms_merged: usize,
    /// Terms of the working polynomial that `subtract_shifted` rewrote, summed over reduction
    /// steps. Against `tail_terms_merged` this is the ratio #440 is about: the merge is linear in
    /// the whole dividend whether or not the tail touches it.
    pub terms_rewritten: usize,
    /// Of [`Self::terms_rewritten`], the ones below the merge window — copied wholesale by
    /// `subtract_shifted`'s prefix `extend_from_slice`, with no comparison and no monomial
    /// multiply. Large means the shifted tail clusters near the working polynomial's top.
    pub terms_below_window: usize,
    /// Of [`Self::terms_rewritten`], the ones inside the span the shifted tail straddles — one
    /// monomial multiply and one `MonomialOrder::cmp` each, and the expensive region.
    ///
    /// **This is the counter #440 stage 1 was missing.** `docs/research/interreduction-cost.md`
    /// §3.0a inferred from an end-to-end per-term cost that this region dominates, and §3b.2
    /// recorded that the inference was not a measurement. These three fields measure it.
    pub terms_in_merge_span: usize,
    /// Of [`Self::terms_rewritten`], the ones above the span — copied wholesale by the trailing
    /// `extend_from_slice` once the tail is exhausted.
    pub terms_above_window: usize,
    /// `Monomial` products computed inside `subtract_shifted`, summed over reduction steps: one
    /// per merge-loop iteration, one for the window boundary, one per unmerged tail term.
    pub merge_monomial_multiplies: usize,
    /// `MonomialOrder::cmp` calls inside `subtract_shifted`, summed over reduction steps —
    /// the merge loop's plus the window's binary search.
    pub merge_comparisons: usize,
    /// The largest working polynomial seen, in terms. Swell's peak rather than its total.
    pub max_working_terms: usize,
    /// Terms in the remainders, summed over calls — the answer size.
    pub remainder_terms: usize,
}

impl NormalFormCounts {
    /// Fold another reduction's counts into these.
    pub fn add(&mut self, other: &Self) {
        self.calls += other.calls;
        self.reducers += other.reducers;
        self.dividend_terms += other.dividend_terms;
        self.terms_popped += other.terms_popped;
        self.divisor_tests += other.divisor_tests;
        self.reduction_steps += other.reduction_steps;
        self.tail_terms_merged += other.tail_terms_merged;
        self.terms_rewritten += other.terms_rewritten;
        self.terms_below_window += other.terms_below_window;
        self.terms_in_merge_span += other.terms_in_merge_span;
        self.terms_above_window += other.terms_above_window;
        self.merge_monomial_multiplies += other.merge_monomial_multiplies;
        self.merge_comparisons += other.merge_comparisons;
        self.max_working_terms = self.max_working_terms.max(other.max_working_terms);
        self.remainder_terms += other.remainder_terms;
    }

    /// Terms popped per term of the answer.
    ///
    /// The swell factor. One means every term looked at survived; a hundred means the reduction
    /// built and destroyed ninety-nine terms for every one it kept.
    pub fn swell_factor(&self) -> f64 {
        if self.remainder_terms == 0 {
            0.0
        } else {
            self.terms_popped as f64 / self.remainder_terms as f64
        }
    }

    /// Divisor tests per term popped — the mean length of the reducer scan.
    pub fn divisor_tests_per_term(&self) -> f64 {
        if self.terms_popped == 0 {
            0.0
        } else {
            self.divisor_tests as f64 / self.terms_popped as f64
        }
    }

    /// Terms rewritten per divisor-tail term merged.
    ///
    /// One would mean the merge touched only what the tail reached. Large means
    /// `subtract_shifted` is paying for the whole working polynomial on every step, which is the
    /// cost #440's windowed merge removes.
    pub fn rewrite_amplification(&self) -> f64 {
        if self.tail_terms_merged == 0 {
            0.0
        } else {
            self.terms_rewritten as f64 / self.tail_terms_merged as f64
        }
    }

    /// The fraction of rewritten terms the merge window could not avoid comparing.
    ///
    /// The number that decides #440 stage 3. Near zero would mean the rewrite is memcpy and a heap
    /// buys only bandwidth; near one means the shifted tail genuinely straddles the working
    /// polynomial, no merge boundary removes the work, and only a structure that never materializes
    /// the working polynomial can.
    pub fn merge_span_share(&self) -> f64 {
        if self.terms_rewritten == 0 {
            0.0
        } else {
            self.terms_in_merge_span as f64 / self.terms_rewritten as f64
        }
    }

    /// The fraction of rewritten terms the merge window copied without comparing — the prefix
    /// below the smallest shifted tail term, which is exactly what stage 2's window recovered.
    pub fn below_window_share(&self) -> f64 {
        if self.terms_rewritten == 0 {
            0.0
        } else {
            self.terms_below_window as f64 / self.terms_rewritten as f64
        }
    }

    /// The fraction of rewritten terms copied above the span, once the shifted tail is exhausted.
    pub fn above_window_share(&self) -> f64 {
        if self.terms_rewritten == 0 {
            0.0
        } else {
            self.terms_above_window as f64 / self.terms_rewritten as f64
        }
    }
}

/// A 64-bit identity for a reducer's tail, so that two reduction steps against the same leading
/// monomial can be told apart when the polynomial behind it has been rewritten in between.
///
/// Hashed rather than compared because the tracker holds one sighting per `(quotient, reducer)`
/// pair and keeping the tail itself would hold the whole basis's monomial support per pair. Two
/// distinct tails colliding would overstate reuse; over the ~500 000 steps `mq-random-10`'s
/// interreduction takes, the birthday bound on that is below 1e-8, and a collision can only
/// happen inside one pair's bucket.
fn tail_fingerprint<const N: usize, F: FiniteField>(tail: &[(Monomial<N>, F)]) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    tail.hash(&mut hasher);
    hasher.finish()
}

/// How much of a *sequence* of reductions is work some earlier reduction in the sequence already
/// did.
///
/// # What a repeat is, and why two counters
///
/// A reduction step is determined by the term it cancels and the divisor it cancels it with: the
/// step subtracts `quotient_monomial * reducer`, and the only part of that a later step could
/// reuse is the shifted tail `quotient_monomial * reducer.tail`. So the identity of a step's
/// reusable half is the pair **(quotient monomial, reducer leading monomial)**, and
/// [`repeated_steps`](Self::repeated_steps) counts the steps whose pair a previous step already
/// took.
///
/// That is necessary and not sufficient. The final interreduction rewrites each basis element
/// **in place** as it goes (`reduce_grobner_basis`), so the reducer behind a given leading
/// monomial is a different polynomial before and after its own turn, and a pair recurring says
/// nothing on its own about whether the work behind it recurred.
/// [`repeated_steps_with_the_same_tail`](Self::repeated_steps_with_the_same_tail) is the counter
/// that answers #569: it is the steps a cache could actually have served.
///
/// # Why this is not a field of [`NormalFormCounts`]
///
/// Every counter there is per-call and summed, which is exactly why #569 could not be answered
/// from them: 247 reductions against overlapping divisor sets sum identically to 247 unrelated
/// ones. This tracker is a relation between calls, so it has to be threaded through them rather
/// than folded afterwards — and it is not `Copy`, which `NormalFormCounts` is and several of its
/// holders rely on.
///
/// Populated only on the counted path, behind the same `COUNT` const generic as the rest, so the
/// shipping path neither builds the map nor fingerprints a tail.
#[derive(Clone, Debug, Default)]
pub struct CrossCallRepeats<const N: usize> {
    /// The call index and tail fingerprint of the first step to take each pair.
    first_seen: std::collections::HashMap<(Monomial<N>, Monomial<N>), (usize, u64)>,
    calls: usize,
    steps: usize,
    repeated: usize,
    repeated_same_tail: usize,
    repeated_within_call: usize,
}

impl<const N: usize> CrossCallRepeats<N> {
    /// Open a new reduction, so that a repeat can be attributed within or across calls.
    pub fn begin_call(&mut self) {
        self.calls += 1;
    }

    /// Record one reduction step: the quotient monomial, the reducer's leading monomial, and
    /// `tail_fingerprint` of the tail that step merged.
    pub fn record_step(&mut self, quotient: Monomial<N>, reducer_lead: Monomial<N>, tail: u64) {
        self.steps += 1;
        let call = self.calls;
        match self.first_seen.entry((quotient, reducer_lead)) {
            std::collections::hash_map::Entry::Vacant(slot) => {
                slot.insert((call, tail));
            }
            std::collections::hash_map::Entry::Occupied(slot) => {
                let (first_call, first_tail) = *slot.get();
                self.repeated += 1;
                if first_tail == tail {
                    self.repeated_same_tail += 1;
                }
                if first_call == call {
                    self.repeated_within_call += 1;
                }
            }
        }
    }

    /// Reductions opened.
    pub fn calls(&self) -> usize {
        self.calls
    }

    /// Reduction steps seen, across every call — the denominator of both rates below, and equal
    /// to [`NormalFormCounts::reduction_steps`] over the same sequence.
    pub fn steps(&self) -> usize {
        self.steps
    }

    /// Distinct `(quotient monomial, reducer leading monomial)` pairs — the size a cache keyed on
    /// the pair would have to reach.
    pub fn distinct_pairs(&self) -> usize {
        self.first_seen.len()
    }

    /// Steps whose pair an earlier step already took.
    pub fn repeated_steps(&self) -> usize {
        self.repeated
    }

    /// Of [`repeated_steps`](Self::repeated_steps), the ones whose reducer tail was byte-identical
    /// to the first sighting's — **the steps a cache across calls could have served**.
    pub fn repeated_steps_with_the_same_tail(&self) -> usize {
        self.repeated_same_tail
    }

    /// Of [`repeated_steps`](Self::repeated_steps), the ones inside a single call.
    ///
    /// Expected to be zero: within one reduction the popped monomials strictly descend, and a
    /// pair determines the monomial it cancels. Reported rather than assumed, so that "every
    /// repeat is a repeat across calls" is a reading of the data instead of an argument about it.
    pub fn repeated_steps_within_one_call(&self) -> usize {
        self.repeated_within_call
    }

    /// [`repeated_steps`](Self::repeated_steps) as a fraction of [`steps`](Self::steps).
    pub fn repeat_rate(&self) -> f64 {
        if self.steps == 0 {
            0.0
        } else {
            self.repeated as f64 / self.steps as f64
        }
    }

    /// [`repeated_steps_with_the_same_tail`](Self::repeated_steps_with_the_same_tail) as a
    /// fraction of [`steps`](Self::steps) — **#569's repeat rate**, and the upper bound on the
    /// share of reduction steps any cache across elements could remove.
    pub fn reusable_rate(&self) -> f64 {
        if self.steps == 0 {
            0.0
        } else {
            self.repeated_same_tail as f64 / self.steps as f64
        }
    }
}

/// A divisor with its leading term and tail precomputed, so reduction does not recompute them.
pub(super) struct Reducer<const N: usize, F: FiniteField> {
    pub(super) lead_monomial: Monomial<N>,
    /// The inverse of the leading coefficient, or `None` when this reducer is monic.
    ///
    /// Reduction divides the popped coefficient by this one on every step. Division is
    /// multiplication by an inverse, and an inverse is a modular exponentiation of about log2(q)
    /// multiplications, so computing it per step cost more than the term arithmetic it enabled.
    /// Inverting once here turns the inner loop into a single multiply.
    ///
    /// `None` is not merely an optimization of the common case: Buchberger scales every generator
    /// and every new basis element monic, so it is the only case that arises there, and it skips
    /// the multiply entirely.
    pub(super) lead_inverse: Option<F>,
    /// Every term below the leading one, sorted ascending by the order.
    pub(super) tail: Vec<(Monomial<N>, F)>,
}

impl<const N: usize, F: FiniteField> Reducer<N, F> {
    pub(super) fn new(divisor: &SparseMultiPoly<N, F>, order: MonomialOrder) -> Self {
        let (lead_coefficient, lead_monomial): (F, Monomial<N>) =
            divisor.leading_term(order).into();
        let mut tail: Vec<(Monomial<N>, F)> = divisor
            .terms()
            .iter()
            .filter(|(monomial, _)| **monomial != lead_monomial)
            .map(|(monomial, coefficient)| (*monomial, *coefficient))
            .collect();
        crate::sorting::sort_terms_descending(&mut tail, order);
        tail.reverse();
        let lead_inverse = if lead_coefficient == F::ONE {
            None
        } else {
            Some(lead_coefficient.inverse())
        };
        Self {
            lead_monomial,
            lead_inverse,
            tail,
        }
    }
}

/// A divisor set prepared once for many reductions against it.
///
/// [`SparseMultiPoly::normal_form`] rebuilds every divisor's sorted tail on each call, which is a
/// sort of the whole divisor set per reduction. Certifying a basis reduces tens of thousands of
/// S-polynomials against the same basis, and on Eco-12's 743 elements that rebuild, not the
/// reduction, was most of each call (#887). The remainder is the one `normal_form` returns from the
/// same divisors in the same order, bit for bit, on either route.
pub(crate) struct PreparedDivisors<const N: usize, F: FiniteField> {
    reducers: Vec<Reducer<N, F>>,
    order: MonomialOrder,
}

impl<const N: usize, F: FiniteField> PreparedDivisors<N, F> {
    pub(crate) fn new(divisors: &[SparseMultiPoly<N, F>], order: MonomialOrder) -> Self {
        Self {
            reducers: divisors
                .iter()
                .filter(|d| !d.is_zero())
                .map(|d| Reducer::new(d, order))
                .collect(),
            order,
        }
    }

    /// The normal form of `p` by `route`, equal to `p.normal_form_with(divisors, order, route)`.
    pub(crate) fn normal_form(
        &self,
        p: &SparseMultiPoly<N, F>,
        route: DivisionRoute,
    ) -> SparseMultiPoly<N, F> {
        match route {
            DivisionRoute::Merge => p.reduce_by::<false>(
                &self.reducers,
                self.order,
                &mut NormalFormCounts::default(),
                &mut CrossCallRepeats::default(),
            ),
            DivisionRoute::Heap => heap_division::normal_form_by(p, &self.reducers, self.order),
        }
    }
}

/// The terms of `p`, sorted ascending by `order`, so the leading term is last.
pub(super) fn sorted_terms<const N: usize, F: FiniteField>(
    p: &SparseMultiPoly<N, F>,
    order: MonomialOrder,
) -> Vec<(Monomial<N>, F)> {
    let mut terms: Vec<(Monomial<N>, F)> = p
        .terms()
        .iter()
        .map(|(monomial, coefficient)| (*monomial, *coefficient))
        .collect();
    crate::sorting::sort_terms_descending(&mut terms, order);
    terms.reverse();
    terms
}

/// `working -= coefficient * monomial * tail`, for sequences sorted ascending by `order`.
///
/// Both inputs are sorted and the shifted tail stays sorted, because monomial orders are
/// multiplicative. So this is a merge: linear in the two lengths, and writing sequentially into a
/// reused buffer rather than allocating.
///
/// `COUNT` fills the merge-region counters in `counts`; it is a const generic so the uncounted path
/// compiles the increments away and cannot drift from the code they describe.
fn subtract_shifted<const N: usize, F: FiniteField, const COUNT: bool>(
    working: &mut Vec<(Monomial<N>, F)>,
    scratch: &mut Vec<(Monomial<N>, F)>,
    tail: &[(Monomial<N>, F)],
    monomial: &Monomial<N>,
    coefficient: F,
    order: MonomialOrder,
    counts: &mut NormalFormCounts,
) {
    scratch.clear();
    scratch.reserve(working.len() + tail.len());

    // The window: everything below the smallest shifted tail term is copied wholesale instead of
    // being compared against it.
    //
    // # Why this is safe, and total rather than probabilistic
    //
    // Monomial orders are multiplicative, so `q * tail[0]` is the smallest term the shifted tail
    // has — `tail` is sorted ascending and multiplying by `q` preserves that. No tail term can
    // therefore land at or below any `working` term strictly below it, so no term in the prefix can
    // merge or cancel against the tail. The merge loop would have pushed each of them unchanged;
    // copying them is what it would have done, term for term. The cancellation branch only fires on
    // `Ordering::Equal`, which cannot occur in the prefix.
    //
    // # Why it is worth doing, measured rather than assumed
    //
    // `docs/research/interreduction-cost.md` §3 measured this merge rewriting **1 174 314 651**
    // terms over 534 135 reduction steps on `mq-random-10` — a mean working polynomial of 2 199
    // terms against a mean divisor tail of 34.3, an amplification of **64.2x**. §3.0a then measured
    // the per-term cost at **30.2 ns**, which at 48 bytes a term is 1.59 GB/s and so an order of
    // magnitude under this machine's streaming bandwidth: the cost is not the copying, it is the
    // monomial multiply and `MonomialOrder::cmp` this prefix pays per element. Those are exactly
    // what the window removes.
    //
    // The downside is bounded at one `partition_point` — `O(log W)` — per step, in the case where
    // the tail straddles all of `working` and the prefix is empty.
    let start = if tail.is_empty() {
        0
    } else {
        let shifted_min = &tail[0].0 * monomial;
        let start = working.partition_point(|term| {
            if COUNT {
                counts.merge_comparisons += 1;
            }
            order.cmp(&term.0, &shifted_min) == Ordering::Less
        });
        if COUNT {
            counts.merge_monomial_multiplies += 1;
            counts.terms_below_window += start;
        }
        scratch.extend_from_slice(&working[..start]);
        start
    };

    // The shifted tail term is computed once per `j`, in the outer loop, rather than once per
    // iteration of the merge. `Ordering::Less` leaves `j` alone and is the overwhelmingly common
    // branch — `docs/research/interreduction-cost.md` §3c measured the span the tail straddles at
    // two orders of magnitude more working terms than tail terms — so recomputing the product
    // inside the match repeated the same ten-`u32` multiply across the whole span.
    let mut i = start;
    let mut j = 0;
    while i < working.len() && j < tail.len() {
        if COUNT {
            counts.merge_monomial_multiplies += 1;
        }
        let shifted = &tail[j].0 * monomial;
        loop {
            if COUNT {
                counts.merge_comparisons += 1;
            }
            match order.cmp(&working[i].0, &shifted) {
                Ordering::Less => {
                    scratch.push(working[i]);
                    i += 1;
                    if i == working.len() {
                        break;
                    }
                }
                Ordering::Greater => {
                    scratch.push((shifted, F::zero() - coefficient * tail[j].1));
                    j += 1;
                    break;
                }
                Ordering::Equal => {
                    let merged = working[i].1 - coefficient * tail[j].1;
                    // Terms that cancel are dropped, keeping the representation canonical.
                    if !merged.is_zero() {
                        scratch.push((working[i].0, merged));
                    }
                    i += 1;
                    j += 1;
                    break;
                }
            }
        }
    }
    if COUNT {
        counts.terms_in_merge_span += i - start;
        counts.terms_above_window += working.len() - i;
        counts.merge_monomial_multiplies += tail.len() - j;
    }
    scratch.extend_from_slice(&working[i..]);
    for (tail_monomial, tail_coefficient) in &tail[j..] {
        scratch.push((
            tail_monomial * monomial,
            F::zero() - coefficient * *tail_coefficient,
        ));
    }

    std::mem::swap(working, scratch);
}
