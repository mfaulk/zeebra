//! Critical pairs, and the queue that decides which to process next.
//!
//! Shared by [`super::buchberger`], which takes one pair at a time, and [`super::f4`](mod@super::f4), which takes
//! a whole batch. Both want the same thing from the queue: the lowest-degree pairs first, and a
//! total order on ties so that the computation is reproducible.
//!
//! Pairs are selected in order of the total degree of their lcm — the normal strategy — which
//! keeps the intermediate polynomials as small as possible for as long as possible.
//!
//! Everything here works on **leading monomials** rather than on polynomials. A pair is determined
//! by the two leading monomials and the two indices, and nothing about pair handling needs a
//! coefficient. The practical reason is cost: `MultivariatePolynomial::leading_monomial` is a scan
//! of the whole term map, and generating the pairs of a newly appended basis element asks for one
//! per existing element. The structural reason is that the criteria which discard pairs — see
//! [`PairCriteria`] — are statements about the leading-term ideal, so they need the whole basis's
//! leading monomials at once and nothing else.

use std::{
    borrow::Borrow,
    cmp::Reverse,
    collections::{BinaryHeap, HashMap, HashSet},
};

use crate::{poly::MonomialOrder, FiniteField, Monomial, MultivariatePolynomial};

/// The leading monomials of a basis, under the order being computed.
pub fn leading_monomials<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
) -> Vec<Monomial<N>> {
    basis.iter().map(|p| p.leading_monomial(order)).collect()
}

/// A critical pair of basis elements, keyed for selection.
///
/// Ordered by the total degree of the lcm first, then by the lcm and the two indices so that the
/// order is total and the computation reproducible. The lcm comparison uses `Monomial`'s derived
/// ordering rather than the monomial order under computation: a tiebreaker only has to be
/// deterministic, not meaningful.
///
/// The two multipliers are carried as well, for [`PairSchedule`]. They are **appended** to the
/// declaration rather than inserted, because `Ord` is derived: a field before `right` would change
/// the baseline's tiebreak, whereas one after it can never be reached, since `(left, right)`
/// already identifies the pair.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CriticalPair<const N: usize> {
    /// The total degree of `lcm`, which is what selection ranks by.
    pub degree: u64,

    /// `lcm(LM(left), LM(right))`, the monomial at which the two leading terms cancel.
    pub lcm: Monomial<N>,

    /// Index into the basis of the first element. Always less than `right`.
    pub left: usize,

    /// Index into the basis of the second element.
    pub right: usize,

    /// The larger of the two multipliers `lcm / LM(g_left)` and `lcm / LM(g_right)`, by degree.
    ///
    /// "Larger" is by *degree*, which is a total order on the two and needs no monomial order to
    /// establish. Which of the two monomials this is does not depend on the order; how the pair
    /// then ranks against another pair's multiplier can, and
    /// [`PairSchedule::SmallMultiplierMonomial`] is the schedule that uses that.
    ///
    /// The monomials are stored rather than only their degrees because the published ordering
    /// compares the monomials, and they cannot be recovered from the pair: that would need the two
    /// leading monomials, which a pair deliberately does not carry.
    pub larger_multiplier: Monomial<N>,

    /// The smaller of the two multipliers, by degree.
    pub smaller_multiplier: Monomial<N>,
}

impl<const N: usize> CriticalPair<N> {
    /// The pair of the basis elements at `left` and `right`.
    ///
    /// # Panics
    /// If the two indices are equal: a polynomial's S-polynomial with itself is zero, so such a
    /// pair is not a critical pair.
    pub fn new<F: FiniteField>(
        basis: &[MultivariatePolynomial<N, F>],
        left: usize,
        right: usize,
        order: MonomialOrder,
    ) -> Self {
        Self::from_leads(&leading_monomials(basis, order), left, right)
    }

    /// The pair of the elements at `left` and `right` of a basis given by its leading monomials.
    ///
    /// The monomial order does not appear: an lcm is the pointwise maximum of two exponent
    /// vectors, which no order enters into. The order is needed to *find* a leading monomial, not
    /// to pair two of them.
    ///
    /// # Panics
    /// If the two indices are equal.
    pub fn from_leads(leads: &[Monomial<N>], left: usize, right: usize) -> Self {
        assert_ne!(left, right, "a polynomial does not pair with itself");
        let (left, right) = (left.min(right), left.max(right));
        let lcm = Monomial::lcm(&leads[left], &leads[right]);
        let degree = lcm.degree();
        // The multipliers are lcm/LM(g) each. A leading monomial divides the lcm of the pair it
        // belongs to, so each quotient exists and `checked_div` cannot fail here; a failure would
        // mean the pair was built against a different basis.
        let multiplier = |lead: &Monomial<N>| {
            lcm.checked_div(lead)
                .expect("a leading monomial divides its own pair's lcm")
        };
        let (left_multiplier, right_multiplier) =
            (multiplier(&leads[left]), multiplier(&leads[right]));
        // Ordered by degree, which needs no monomial order. See the field documentation.
        let (larger_multiplier, smaller_multiplier) =
            if left_multiplier.degree() >= right_multiplier.degree() {
                (left_multiplier, right_multiplier)
            } else {
                (right_multiplier, left_multiplier)
            };
        Self {
            degree,
            lcm,
            left,
            right,
            larger_multiplier,
            smaller_multiplier,
        }
    }

    /// The degree of the larger of the two multipliers.
    pub fn larger_multiplier_degree(&self) -> u64 {
        self.larger_multiplier.degree()
    }

    /// The degree of the smaller of the two multipliers.
    ///
    /// `larger + smaller = 2 * degree - deg LM(g_left) - deg LM(g_right)`, so at a fixed lcm degree
    /// the sum is determined by the two leading monomials and only the *split* is free. That is why
    /// [`PairSchedule::SmallMultiplierDegree`] ranks on the larger and then the smaller rather than
    /// on their sum, which would order nothing the lcm degree does not already.
    pub fn smaller_multiplier_degree(&self) -> u64 {
        self.smaller_multiplier.degree()
    }

    /// True if Buchberger's first criterion eliminates this pair.
    ///
    /// When the two leading monomials share no variable their lcm is their product, and the
    /// S-polynomial is then guaranteed to reduce to zero modulo the two of them — so the reduction
    /// can be skipped without affecting the result. See Cox, Little, and O'Shea, Sec 2.9,
    /// Proposition 4.
    pub fn is_eliminated_by_product_criterion<F: FiniteField>(
        &self,
        basis: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> bool {
        are_relatively_prime(
            &basis[self.left].leading_monomial(order),
            &basis[self.right].leading_monomial(order),
        )
    }
}

/// True if `a` divides `b`, i.e. `a`'s exponent of every variable is at most `b`'s.
///
/// `Monomial::checked_div` answers the same question but builds the quotient to do it. The
/// criteria ask it of every basis element against every pair's lcm and never want the quotient.
pub fn divides<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents()
        .iter()
        .zip(b.exponents().iter())
        .all(|(x, y)| x <= y)
}

#[cfg(test)]
thread_local! {
    /// Full-width [`divides`] calls [`undivided_leads`] has made on this thread (#2769).
    pub(crate) static UNDIVIDED_LEADS_DIVIDES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Which of `leads` to keep so that none divides another: a lead no other lead properly divides,
/// and of equal leads the last (#1916).
///
/// #2769: leads are taken by ascending degree. A proper divisor has lower degree, and a lead with
/// one has one that is kept, so each lead is tested only against kept leads of lower degree, and
/// only those whose folded support is within its own reach a full-width [`divides`].
pub(crate) fn undivided_leads<const N: usize>(leads: &[Monomial<N>]) -> Vec<bool> {
    let keys: Vec<(u64, u128)> = leads.iter().map(lead_key).collect();
    undivided_leads_keyed(leads, &keys)
}

/// A lead's degree and its support folded onto 128 bits, the two [`undivided_leads`] filters on.
pub(crate) fn lead_key<const N: usize>(lead: &Monomial<N>) -> (u64, u128) {
    (lead.degree(), super::f4::symbolic::folded_support(lead))
}

/// [`undivided_leads`] with each lead's [`lead_key`] already computed.
pub(crate) fn undivided_leads_keyed<const N: usize, L: Borrow<Monomial<N>>>(
    leads: &[L],
    keys: &[(u64, u128)],
) -> Vec<bool> {
    let lead = |i: usize| leads[i].borrow();
    let mut by_degree: Vec<usize> = (0..leads.len()).collect();
    by_degree.sort_by_key(|&i| keys[i].0);
    let mut keep = vec![false; leads.len()];
    let mut kept: Vec<(u128, usize)> = Vec::new();
    let mut equal_degree: HashMap<u128, Vec<usize>> = HashMap::new();
    for group in by_degree.chunk_by(|&a, &b| keys[a].0 == keys[b].0) {
        let below = kept.len();
        equal_degree.clear();
        // Latest first, so that of equal leads the last is the one kept.
        for &i in group.iter().rev() {
            let support = keys[i].1;
            let divided = kept[..below]
                .iter()
                .any(|&(s, k)| s & !support == 0 && counted_divides(lead(k), lead(i)));
            if divided {
                continue;
            }
            let twins = equal_degree.entry(support).or_default();
            if twins.iter().any(|&k| lead(k) == lead(i)) {
                continue;
            }
            twins.push(i);
            keep[i] = true;
            kept.push((support, i));
        }
    }
    keep
}

/// [`divides`], counted in tests.
#[inline]
fn counted_divides<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    #[cfg(test)]
    UNDIVIDED_LEADS_DIVIDES.with(|count| count.set(count.get() + 1));
    divides(a, b)
}

/// [`divides`] with the comparison unrolled over blocks of 16 exponents, each decided at once, so
/// that the test compiles to vector compares and exits early at most once a block (#2201). The
/// same answer as `divides`.
// `chunks_exact` is the form that was timed (#2201); `as_chunks` would be a different build.
#[allow(clippy::chunks_exact_to_as_chunks)]
#[inline]
fn divides_blocked<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    const BLOCK: usize = 16;
    let (a, b) = (a.exponents(), b.exponents());
    let split = a.len() - a.len() % BLOCK;
    for (x, y) in a[..split]
        .chunks_exact(BLOCK)
        .zip(b[..split].chunks_exact(BLOCK))
    {
        let mut exceeds = false;
        for i in 0..BLOCK {
            exceeds |= x[i] > y[i];
        }
        if exceeds {
            return false;
        }
    }
    a[split..].iter().zip(&b[split..]).all(|(x, y)| x <= y)
}

/// Up to this many variables, criterion M's blocking test compares four exponents at a time with no
/// early exit ([`divides_four_lane`], #2767); above it, 16 at a time ([`divides_blocked`], #2201).
/// Both test `LM o | lcm(LM h, LM g)`, which is the same test as `lcm(LM h, LM o) | lcm(LM h, LM g)`
/// and forms no lcm. Until #2767, up to 16 variables formed that lcm in full (Cyclic-7 on the bench
/// host: 15 ms of pair update against 18 for an earlier direct test).
const FOUR_LANE_BLOCKING_MAX_VARIABLES: usize = 32;

/// [`divides`] over groups of four `u32` exponents, with no early exit; the last group overlaps the
/// one before it for a partial tail, since testing an exponent twice leaves the conjunction
/// unchanged. Needs `N >= 4` (#2205, #2767).
#[inline]
fn divides_four_lane<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    const LANES: usize = 4;
    let (a, b) = (a.exponents(), b.exponents());
    let mut ok = [true; LANES];
    for group in 0..N.div_ceil(LANES) {
        let start = (LANES * group).min(N - LANES);
        for lane in 0..LANES {
            ok[lane] &= a[start + lane] <= b[start + lane];
        }
    }
    ok.into_iter().fold(true, |x, y| x & y)
}

/// #2511: whether `other`, which blocks the pair with lcm `lcm` under criterion M, does so only by
/// an equal lcm with a lead not coprime to `lead_h`. Such a pair, not yet examined, leaves the
/// equal-lcm class to its oldest partner. Called only after a block, so it forms one lcm, and tests
/// coprimality only on a tie.
#[cold]
fn ties_without_coprimality<const N: usize>(
    lead_h: &Monomial<N>,
    other: &Monomial<N>,
    lcm: &Monomial<N>,
    lcms: &mut usize,
    coprimality: &mut usize,
) -> bool {
    *lcms += 1;
    if Monomial::lcm(lead_h, other) != *lcm {
        return false;
    }
    *coprimality += 1;
    !are_relatively_prime(lead_h, other)
}

/// Whether the lead `other` blocks the pair with lcm `lcm` (criterion M): whether it divides it.
#[inline(always)]
fn blocks_pair<const N: usize>(other: &Monomial<N>, lcm: &Monomial<N>) -> bool {
    if N < 4 {
        divides(other, lcm)
    } else if N <= FOUR_LANE_BLOCKING_MAX_VARIABLES {
        divides_four_lane(other, lcm)
    } else {
        divides_blocked(other, lcm)
    }
}

/// True if two monomials share no variable, i.e. their lcm is their product.
pub fn are_relatively_prime<const N: usize>(a: &Monomial<N>, b: &Monomial<N>) -> bool {
    a.exponents()
        .iter()
        .zip(b.exponents().iter())
        .all(|(x, y)| *x == 0 || *y == 0)
}

/// Monomials as support lists, in one flat buffer (#1939).
///
/// Entry `i` is the variables `vars[offsets[i]..offsets[i + 1]]`, ascending, with their nonzero
/// exponents beside them, its degree, and its support mask: one bit per variable, folded onto 128 bits by index modulo 128. A subset of
/// supports is a subset of masks, so a mask that is not a subset proves non-divisibility; the
/// converse does not hold above 128 variables.
#[derive(Clone, Debug)]
struct SparseLeads {
    offsets: Vec<usize>,
    vars: Vec<u32>,
    exps: Vec<u32>,
    degrees: Vec<u64>,
    masks: Vec<u128>,
}

/// What merging two supports into an lcm learned about them.
struct SharedSupport {
    /// `Σ min(a_v, b_v)`, so `deg lcm = deg a + deg b - overlap`.
    overlap: u64,
    /// Whether the two share a variable, i.e. are not coprime.
    common: bool,
}

impl Default for SparseLeads {
    fn default() -> Self {
        Self {
            offsets: vec![0],
            vars: Vec::new(),
            exps: Vec::new(),
            degrees: Vec::new(),
            masks: Vec::new(),
        }
    }
}

impl SparseLeads {
    fn len(&self) -> usize {
        self.offsets.len() - 1
    }

    fn clear(&mut self) {
        self.truncate(0);
    }

    fn truncate(&mut self, len: usize) {
        let end = self.offsets[len];
        self.offsets.truncate(len + 1);
        self.vars.truncate(end);
        self.exps.truncate(end);
        self.degrees.truncate(len);
        self.masks.truncate(len);
    }

    fn support(&self, index: usize) -> (&[u32], &[u32]) {
        let range = self.offsets[index]..self.offsets[index + 1];
        (&self.vars[range.clone()], &self.exps[range])
    }

    fn push<const N: usize>(&mut self, lead: &Monomial<N>) {
        let (mut degree, mut mask) = (0u64, 0u128);
        for (var, &exp) in lead.exponents().iter().enumerate() {
            if exp != 0 {
                self.vars.push(var as u32);
                self.exps.push(exp);
                degree += u64::from(exp);
                mask |= 1u128 << (var % 128);
            }
        }
        self.offsets.push(self.vars.len());
        self.degrees.push(degree);
        self.masks.push(mask);
    }

    /// Hold exactly `leads[..=added]`: drop entries from a replayed update on, convert new ones.
    fn sync<const N: usize>(&mut self, leads: &[Monomial<N>], added: usize) {
        if self.len() > added {
            self.truncate(added);
        }
        for lead in &leads[self.len()..=added] {
            self.push(lead);
        }
    }

    /// Append the support of `lcm(a, b)`; its degree and mask are the caller's to push.
    fn push_lcm(
        &mut self,
        a_vars: &[u32],
        a_exps: &[u32],
        b_vars: &[u32],
        b_exps: &[u32],
    ) -> SharedSupport {
        let (mut i, mut j) = (0, 0);
        let mut shared = SharedSupport {
            overlap: 0,
            common: false,
        };
        while i < a_vars.len() && j < b_vars.len() {
            match a_vars[i].cmp(&b_vars[j]) {
                std::cmp::Ordering::Less => {
                    self.vars.push(a_vars[i]);
                    self.exps.push(a_exps[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    self.vars.push(b_vars[j]);
                    self.exps.push(b_exps[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    self.vars.push(a_vars[i]);
                    self.exps.push(a_exps[i].max(b_exps[j]));
                    shared.overlap += u64::from(a_exps[i].min(b_exps[j]));
                    shared.common = true;
                    i += 1;
                    j += 1;
                }
            }
        }
        self.vars.extend_from_slice(&a_vars[i..]);
        self.exps.extend_from_slice(&a_exps[i..]);
        self.vars.extend_from_slice(&b_vars[j..]);
        self.exps.extend_from_slice(&b_exps[j..]);
        self.offsets.push(self.vars.len());
        shared
    }

    /// Whether entries `a` and `b` share no variable.
    fn coprime(&self, a: usize, b: usize) -> bool {
        if self.masks[a] & self.masks[b] == 0 {
            return true;
        }
        let ((a_vars, _), (b_vars, _)) = (self.support(a), self.support(b));
        let (mut i, mut j) = (0, 0);
        while i < a_vars.len() && j < b_vars.len() {
            match a_vars[i].cmp(&b_vars[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => return false,
            }
        }
        true
    }

    /// Whether entry `a` divides entry `b`.
    fn divides(&self, a: usize, b: usize) -> bool {
        if self.degrees[a] > self.degrees[b] || self.masks[a] & !self.masks[b] != 0 {
            return false;
        }
        let ((a_vars, a_exps), (b_vars, b_exps)) = (self.support(a), self.support(b));
        support_divides(a_vars, a_exps, b_vars, b_exps)
    }

    /// `deg lcm(a, b)`.
    fn lcm_degree(&self, a: usize, b: usize) -> u64 {
        let sum = self.degrees[a] + self.degrees[b];
        if self.masks[a] & self.masks[b] == 0 {
            return sum;
        }
        let ((a_vars, a_exps), (b_vars, b_exps)) = (self.support(a), self.support(b));
        let (mut i, mut j, mut overlap) = (0, 0, 0u64);
        while i < a_vars.len() && j < b_vars.len() {
            match a_vars[i].cmp(&b_vars[j]) {
                std::cmp::Ordering::Less => i += 1,
                std::cmp::Ordering::Greater => j += 1,
                std::cmp::Ordering::Equal => {
                    overlap += u64::from(a_exps[i].min(b_exps[j]));
                    i += 1;
                    j += 1;
                }
            }
        }
        sum - overlap
    }

    /// Whether entry `index` divides the full-width `b`, whose degree is `b_degree`.
    fn divides_dense<const N: usize>(&self, index: usize, b: &Monomial<N>, b_degree: u64) -> bool {
        if self.degrees[index] > b_degree {
            return false;
        }
        let (vars, exps) = self.support(index);
        let exponents = b.exponents();
        vars.iter()
            .zip(exps)
            .all(|(&var, &exp)| exponents[var as usize] >= exp)
    }
}

/// `G_min` over a prefix of the leads (#2754): the indices, ascending, of the leads no other lead
/// of the prefix divides; of equal leads, the oldest.
#[derive(Clone, Debug, Default)]
struct MinimalLeads {
    members: Vec<usize>,
    /// The prefix length the members describe.
    through: usize,
}

impl MinimalLeads {
    /// Describe exactly `leads[..added]`, rebuilt from the start after a replay or a restore.
    fn sync(&mut self, leads: &SparseLeads, added: usize) {
        if self.through == added {
            return;
        }
        self.members.clear();
        self.through = 0;
        for index in 0..added {
            self.insert(leads, index);
        }
    }

    /// Extend the prefix by the lead at `index`, which is `through`.
    fn insert(&mut self, leads: &SparseLeads, index: usize) {
        debug_assert_eq!(self.through, index);
        self.through = index + 1;
        if self.members.iter().any(|&m| leads.divides(m, index)) {
            return;
        }
        self.members.retain(|&m| !leads.divides(index, m));
        self.members.push(index);
    }
}

/// Whether the support list `a` divides the support list `b`, both ascending by variable.
fn support_divides(a_vars: &[u32], a_exps: &[u32], b_vars: &[u32], b_exps: &[u32]) -> bool {
    let mut j = 0;
    for (&var, &exp) in a_vars.iter().zip(a_exps) {
        while j < b_vars.len() && b_vars[j] < var {
            j += 1;
        }
        if j == b_vars.len() || b_vars[j] != var || b_exps[j] < exp {
            return false;
        }
        j += 1;
    }
    true
}

/// Below this many lazily deleted heap entries the heap is left as it is: a purge rebuilds it.
const PURGE_FLOOR: usize = 64;

/// In what order the pending pairs of one degree are taken.
///
/// **Not a criterion.** A criterion is a theorem that a pair need not be reduced at all; a schedule
/// only decides which of the pairs that *will* be reduced is reduced first. Every variant here
/// keeps every pending pair pending until it is selected or a sound criterion discards it, so every
/// variant returns the identical reduced Gröbner basis — which is asserted over the correctness
/// corpus, not assumed.
///
/// The lcm degree is primary under every schedule, and that is a correctness-adjacent requirement
/// rather than a preference: [`PairQueue::select_batch`] forms a batch from the pairs of one degree
/// and F4's termination argument is stated in terms of ascending degree. A schedule reorders
/// *within* a degree.
///
/// # What the reordering is for
///
/// A pair's two matrix rows are the shifted basis elements `(lcm / LM g_i) * g_i` and
/// `(lcm / LM g_j) * g_j`. A larger shift moves a polynomial further up, so its monomials are
/// larger, so more of them are reducible, so symbolic preprocessing adds more reducer rows to
/// cover them. The hypothesis is that preferring small multipliers gives a smaller symbolic
/// closure and therefore a narrower matrix.
///
/// It is a hypothesis. M22-0 measured reducer scaffolding at 40% to 99% of all rows, so the closure
/// is where the rows are — but a pair with smaller multipliers need not produce a smaller closure,
/// because what each reducer row costs is decided by *its* tail and not by the shift that asked for
/// it. The `Large…` variants are in this enum as the controls that settle the direction.
///
/// # Degree against monomial, which are different strategies
///
/// Sakata, K., Takagi, T. (2026), *An Efficient Variant of F4 Algorithm for Solving MQ Problem*,
/// IACR TCHES 2026(3), 1284–1309, rank candidate pairs on the larger and then the smaller of the
/// two multipliers **under the monomial order**. Comparing the multipliers' *degrees* is a coarser
/// relation: `x^2` and `y^2` have the same degree and are distinct under grevlex, so a
/// degree comparator falls through to the lcm tiebreak exactly where the published one still
/// discriminates.
///
/// Both are offered, and they are named for what they compare, because a measurement of one is not
/// a measurement of the other:
///
/// - [`PairSchedule::SmallMultiplierDegree`] is the degree heuristic.
/// - [`PairSchedule::SmallMultiplierMonomial`] is the published ordering.
///
/// # Multiplier size against term count, which is a different axis
///
/// Every schedule above ranks by the size of the multiplier. [`PairSchedule::ShortPair`] ranks by
/// how many terms the two polynomials have, which is orthogonal to all of them: two pairs with the
/// same lcm and the same multipliers can have S-polynomials of very different length. It is
/// `slimgb`'s `pair_weighted_length` (Singular, `kernel/GBEngine/tgb.cc`) specialized to a prime
/// field, where the coefficient-size factors drop out and the score is `terms(i) + terms(j) - 2`.
/// See `docs/research/singular-engine-notes.md` §4.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum PairSchedule {
    /// Lowest lcm degree first, then the lcm and the two indices. The measured baseline.
    #[default]
    DegreeThenLcm,

    /// Within a degree, the smallest larger multiplier *degree* first, then the smaller degree.
    ///
    /// A coarsening of [`PairSchedule::SmallMultiplierMonomial`] — see the type's documentation for
    /// why the two are not the same strategy. Ties fall through to the baseline's tiebreak, so the
    /// order is still total.
    SmallMultiplierDegree,

    /// Within a degree, the *largest* larger multiplier degree first.
    ///
    /// The control for [`PairSchedule::SmallMultiplierDegree`]. If preferring small multipliers
    /// reduces matrix growth, preferring large ones should increase it, and a heuristic that beats
    /// the baseline in both directions is measuring run-to-run noise.
    LargeMultiplierDegree,

    /// Within a degree, the smallest larger multiplier **monomial** first, then the smaller.
    ///
    /// Sakata–Takagi's refined ordering as published: the comparison is between monomials under the
    /// monomial order being computed, not between their degrees. This is the variant a claim about
    /// their strategy has to be measured with.
    SmallMultiplierMonomial,

    /// Within a degree, the *largest* larger multiplier monomial first. The control for the above.
    LargeMultiplierMonomial,

    /// Within a degree, the pair whose S-polynomial is expected to be shortest first.
    ///
    /// The score is `slimgb`'s `pair_weighted_length` over a prime field —
    /// `terms(left) + terms(right) - 2` — and the mechanism is that the two pair rows are the
    /// shifted basis elements, so a pair of sparse polynomials is two sparse rows and fewer
    /// monomials for symbolic preprocessing to cover. Orthogonal to the multiplier-size schedules:
    /// it says nothing about the shift and they say nothing about the length.
    ///
    /// Needs the basis's term counts, which a pair does not carry —
    /// [`PairQueue::seeded_from_leads_ranked`] is how they get in.
    ShortPair,

    /// Within a degree, the pair whose S-polynomial is expected to be *longest* first.
    ///
    /// The control for [`PairSchedule::ShortPair`], and not optional. If preferring short pairs
    /// narrows the matrix, preferring long ones should widen it; a heuristic that beats the
    /// baseline in both directions is measuring run-to-run variation, and without the opposite
    /// direction there is no way to tell.
    LongPair,
}

impl PairSchedule {
    /// Every schedule, for an ablation that should not have to be edited when one is added.
    pub const ALL: [Self; 7] = [
        Self::DegreeThenLcm,
        Self::SmallMultiplierDegree,
        Self::LargeMultiplierDegree,
        Self::SmallMultiplierMonomial,
        Self::LargeMultiplierMonomial,
        Self::ShortPair,
        Self::LongPair,
    ];

    /// A short name, for a table column.
    pub fn name(&self) -> &'static str {
        match self {
            Self::DegreeThenLcm => "degree-then-lcm",
            Self::SmallMultiplierDegree => "small-multiplier-degree",
            Self::LargeMultiplierDegree => "large-multiplier-degree",
            Self::SmallMultiplierMonomial => "small-multiplier-monomial",
            Self::LargeMultiplierMonomial => "large-multiplier-monomial",
            Self::ShortPair => "short-pair",
            Self::LongPair => "long-pair",
        }
    }

    /// True if the schedule compares multiplier monomials and so depends on the monomial order.
    ///
    /// The queue carries an order only for these; see [`PairQueue::scheduled_in`].
    pub fn needs_the_monomial_order(&self) -> bool {
        matches!(
            self,
            Self::SmallMultiplierMonomial | Self::LargeMultiplierMonomial
        )
    }

    /// True if the schedule ranks by how many terms the paired polynomials have.
    ///
    /// Those schedules need data a pair does not carry, so the queue has to be given the basis's
    /// term counts; see [`PairQueue::push_term_count`].
    pub fn ranks_by_term_count(&self) -> bool {
        matches!(self, Self::ShortPair | Self::LongPair)
    }
}

/// A pending pair together with the schedule that ranks it and the order that schedule needs.
///
/// The heap's element type. `BinaryHeap` takes its comparison from `Ord` on the element, so both
/// have to be reachable from one — hence a copy of two one-byte enums per entry rather than a
/// comparator stored on the queue. Every entry in a queue carries the same values, which
/// [`PairQueue::push`] is the only place that can establish and does.
#[derive(Clone, Debug)]
struct ScheduledPair<const N: usize> {
    schedule: PairSchedule,
    order: MonomialOrder,

    /// `terms(left) + terms(right) - 2`, the key [`PairSchedule::ShortPair`] ranks by. Zero under
    /// every other schedule, which does not read it.
    ///
    /// Here rather than on [`CriticalPair`] because it is not a property of the pair: it needs the
    /// two polynomials, and a pair deliberately carries leading monomials and indices only. The
    /// queue's term-count table supplies it, so within one queue it *is* a function of the pair —
    /// which is what keeps the `Ord` below consistent with the `Eq` beside it.
    pair_length: u64,

    /// The pair's lcm degree and indices, held beside the pointer (#1916): a walk of the heap
    /// reads these and follows the pointer only for a pair it has to test, and the heap moves
    /// an entry of a few words where a pair is three monomials of the ring's width.
    degree: u64,
    left: usize,
    right: usize,

    /// #2754: the lcm's support folded onto 128 bits as [`SparseLeads`] folds a lead, or all ones
    /// where the update that pushed the pair did not form it. A lead whose mask is not a subset
    /// does not divide the lcm, so criterion B's walk skips the entry without its pointer.
    lcm_mask: u128,

    pair: Box<CriticalPair<N>>,
}

/// Equality on the pair alone, so that `Ord` and `Eq` cannot disagree.
///
/// Derived equality would compare the schedule, the order and the length too, and `Ord` below
/// returns `Equal` exactly when the two pairs are the same pair — so two entries with equal pairs
/// and different schedules would be ordered equal and compare unequal, which `Ord`'s contract
/// forbids. The queue never holds mixed schedules, and its term-count table is append-only so a
/// pair's length never changes, so this is unreachable rather than a bug being papered over; it is
/// written this way so that the types agree without depending on that.
impl<const N: usize> PartialEq for ScheduledPair<N> {
    fn eq(&self, other: &Self) -> bool {
        self.pair == other.pair
    }
}

impl<const N: usize> Eq for ScheduledPair<N> {}

impl<const N: usize> Ord for ScheduledPair<N> {
    /// Degree first under every schedule; the rest is the schedule's own key, then the baseline's
    /// tiebreak so that the order is total whatever the schedule decided.
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let fallback = |a: &CriticalPair<N>, b: &CriticalPair<N>| {
            a.lcm
                .cmp(&b.lcm)
                .then(a.left.cmp(&b.left))
                .then(a.right.cmp(&b.right))
        };
        let (mine, theirs): (&CriticalPair<N>, &CriticalPair<N>) = (&self.pair, &other.pair);
        let order = self.order;

        self.degree
            .cmp(&other.degree)
            .then_with(|| match self.schedule {
                PairSchedule::DegreeThenLcm => std::cmp::Ordering::Equal,
                PairSchedule::SmallMultiplierDegree => mine
                    .larger_multiplier_degree()
                    .cmp(&theirs.larger_multiplier_degree())
                    .then(
                        mine.smaller_multiplier_degree()
                            .cmp(&theirs.smaller_multiplier_degree()),
                    ),
                PairSchedule::LargeMultiplierDegree => theirs
                    .larger_multiplier_degree()
                    .cmp(&mine.larger_multiplier_degree())
                    .then(
                        theirs
                            .smaller_multiplier_degree()
                            .cmp(&mine.smaller_multiplier_degree()),
                    ),
                PairSchedule::SmallMultiplierMonomial => order
                    .cmp(&mine.larger_multiplier, &theirs.larger_multiplier)
                    .then(order.cmp(&mine.smaller_multiplier, &theirs.smaller_multiplier)),
                PairSchedule::LargeMultiplierMonomial => order
                    .cmp(&theirs.larger_multiplier, &mine.larger_multiplier)
                    .then(order.cmp(&theirs.smaller_multiplier, &mine.smaller_multiplier)),
                PairSchedule::ShortPair => self.pair_length.cmp(&other.pair_length),
                PairSchedule::LongPair => other.pair_length.cmp(&self.pair_length),
            })
            .then_with(|| fallback(mine, theirs))
    }
}

impl<const N: usize> PartialOrd for ScheduledPair<N> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Which pair-elimination criteria a computation may apply.
///
/// A criterion here is a *theorem* that a pair's S-polynomial is guaranteed to reduce to zero
/// modulo relations the computation already has, so that reducing it cannot contribute a new basis
/// element. Enabling one must therefore leave the computed reduced Gröbner basis unchanged; it may
/// only change how much work was done to reach it. That is what the differential tests check, and
/// it is the reason each flag exists separately rather than as one "optimize" switch.
///
/// [`PairCriteria::default`] is Buchberger's first criterion alone, which is what the preceding
/// milestone implemented and what the measured baseline uses.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PairCriteria {
    /// Buchberger's first criterion: relatively prime leading monomials.
    ///
    /// Applied when a batch is selected, by [`PairQueue::filter_batch`].
    pub product: bool,

    /// Buchberger's chain criterion.
    ///
    /// Discards `(i, j)` when some `LM(f_k)` divides `lcm(LM f_i, LM f_j)` **and both `(i, k)` and
    /// `(k, j)` have already been handled**. The second half is not optional: divisibility of the
    /// lcm alone is not a sufficient condition, and acting on it alone returns an incomplete basis
    /// that a fixed test corpus will often fail to notice.
    ///
    /// Applied when a batch is selected, by [`PairQueue::filter_batch`] and
    /// [`PairQueue::is_discarded`]. See those for the exact condition and its citation.
    pub chain: bool,

    /// Gebauer–Möller pair-set minimization, applied as pairs are inserted.
    ///
    /// See [`PairQueue::push_pairs_from_leads`] for the three conditions and their citation.
    pub gebauer_moller: bool,
}

impl PairCriteria {
    /// Buchberger's first criterion only — the configuration the baseline was measured with.
    pub const PRODUCT_ONLY: Self = Self {
        product: true,
        chain: false,
        gebauer_moller: false,
    };

    /// No criterion at all: every pair is reduced.
    ///
    /// Not a configuration anyone should compute with. It is the reference the criteria are
    /// checked against, since a criterion is sound exactly when enabling it does not change the
    /// basis this computes.
    pub const NONE: Self = Self {
        product: false,
        chain: false,
        gebauer_moller: false,
    };

    /// Every criterion.
    pub const ALL: Self = Self {
        product: true,
        chain: true,
        gebauer_moller: true,
    };
}

impl Default for PairCriteria {
    fn default() -> Self {
        Self::PRODUCT_ONLY
    }
}

/// How many pairs each criterion discarded.
///
/// Counted per criterion rather than in total because the question a measurement has to answer is
/// which criterion is worth its complexity, and a single total cannot say.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CriterionCounts {
    /// Discarded by Buchberger's first criterion.
    pub product: usize,

    /// Discarded by the chain criterion.
    pub chain: usize,

    /// Discarded by Gebauer–Möller: never inserted into the queue, or removed from it unselected.
    ///
    /// Includes Gebauer–Möller's criterion F, which is Buchberger's first criterion applied to a
    /// new pair at insertion time. It is counted here rather than under `product` so that
    /// `product` keeps meaning what the baseline measured — pairs eliminated after being
    /// selected — and so that `pairs_considered` still bounds it.
    pub gebauer_moller: usize,

    /// Gebauer–Möller's criterion B: a pending pair removed unselected (#2498). The paper's
    /// chain criterion (C2) is these plus `chain` at selection.
    pub gebauer_moller_b: usize,

    /// Gebauer–Möller's criterion M: a new pair never inserted (#2498). Part of the paper's
    /// chain criterion (C2).
    pub gebauer_moller_m: usize,

    /// Gebauer–Möller's criterion F: a new pair discarded as coprime at insertion (#2498). The
    /// paper's product criterion (C1) is these plus `product` at selection.
    pub gebauer_moller_f: usize,
}

impl CriterionCounts {
    /// Pairs discarded by any criterion.
    pub fn total(&self) -> usize {
        self.product + self.chain + self.gebauer_moller
    }

    /// Fold another set of counts into these.
    pub fn add(&mut self, other: &Self) {
        self.product += other.product;
        self.chain += other.chain;
        self.gebauer_moller += other.gebauer_moller;
        self.gebauer_moller_b += other.gebauer_moller_b;
        self.gebauer_moller_m += other.gebauer_moller_m;
        self.gebauer_moller_f += other.gebauer_moller_f;
    }
}

/// What [`PairQueue::push_pairs_from_leads`] did, summed over a queue's life (#1935).
///
/// Always on: each figure is a local count added once an update, so it costs nothing a clock
/// would. Since #2201 the full-width update forms an lcm only for an older lead that shares a
/// variable with the new one, and the sparse update (#1939) forms one per older lead.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PairUpdateCounts {
    /// Calls: one for each element whose pairs were formed, the queue's seeding included.
    pub updates: usize,
    /// Candidate pairs before any criterion: the older leads the update visited (#2498). Since
    /// #2201 both updates visit every older lead, the sparse one forming an lcm for each and the
    /// full-width one only for a lead that shares a variable with the new one (see `lcms`).
    pub candidates: usize,
    /// Pairs the updates inserted into the pending set.
    pub pairs_inserted: usize,
    /// Full-width lcms formed. The sparse update forms one per older element, the full-width update
    /// one per older element that is not coprime to the new one, plus criterion B's witnesses.
    pub lcms: usize,
    /// Full-width divisibility tests made by criteria B and M, after the prefilters.
    pub divisibility_tests: usize,
    /// Full-width coprimality tests. Zero in the sparse update, which reads them off its supports.
    pub coprimality_tests: usize,
    /// Divisibility tests a degree or support-mask comparison decided without a full test.
    pub prefiltered: usize,
}

/// How much a [`PairQueue`] holds, counted in entries.
///
/// Exists because the pair queue is `O(B²)` in the basis size `B` while a Macaulay matrix is a
/// function of one batch, so on a system whose basis grows the queue outgrows the thing every
/// [`F4Options`](super::f4::F4Options) budget bounds. `heap_entries` and `live` differ by the
/// lazily deleted pairs, which still occupy the heap.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PairQueueFootprint {
    /// Entries in the binary heap, including the lazily deleted ones. One
    /// `ScheduledPair<N>` each, plus whatever slack the heap's doubling leaves.
    pub heap_entries: usize,

    /// Pairs actually waiting: `heap_entries` less the lazily deleted ones.
    pub live: usize,

    /// Keys in the Gebauer-Möller removal set. Monotonically growing; nothing is ever retired.
    pub removed: usize,

    /// Keys in the chain criterion's handled set. Monotonically growing, for the same reason.
    pub handled: usize,

    /// Pairs a selection heuristic set aside, which are promoted back before the loop can end.
    pub deferred: usize,
}

impl PairQueueFootprint {
    /// Entries in the two lazy-deletion sets, each a `PairKey`.
    pub fn criteria_keys(&self) -> usize {
        self.removed + self.handled
    }

    /// The larger of two footprints, field by field.
    ///
    /// Field by field rather than by a single ordering: the heap and the criteria sets peak at
    /// different moments, and a summary that picked one moment's values would understate whichever
    /// structure was not peaking then.
    pub fn max(&self, other: &Self) -> Self {
        Self {
            heap_entries: self.heap_entries.max(other.heap_entries),
            live: self.live.max(other.live),
            removed: self.removed.max(other.removed),
            handled: self.handled.max(other.handled),
            deferred: self.deferred.max(other.deferred),
        }
    }
}

/// The critical pairs still to be processed, lowest lcm degree first.
///
/// A min-heap, so adding the pairs of a newly found basis element costs a logarithmic insertion
/// each rather than a rescan of every pair. This is what makes pair processing incremental: the
/// textbook formulation rebuilds every pair on every pass.
/// A pair's identity: its two basis indices, smaller first.
type PairKey = (usize, usize);

#[derive(Debug, Clone)]
pub struct PairQueue<const N: usize> {
    // `Reverse` turns the max-heap into a min-heap.
    pending: BinaryHeap<Reverse<ScheduledPair<N>>>,

    /// Pairs Gebauer–Möller removed from the pending set, whose heap entry is still there.
    ///
    /// A binary heap cannot delete an interior element, and rebuilding it per removal would make
    /// insertion quadratic. The entry is instead left in place and skipped when it reaches the
    /// top, which is the standard lazy deletion. Empty unless Gebauer–Möller is enabled.
    removed: HashSet<PairKey>,

    /// Pairs that have been selected and whose batch has been processed.
    ///
    /// This is the chain criterion's "already handled". See [`PairQueue::is_discarded`] for why it
    /// is this set and not "absent from the pending set". Empty unless the chain criterion is
    /// enabled, since nothing else reads it.
    handled: HashSet<PairKey>,

    /// Pairs in the pending set: heap entries less the lazily deleted ones.
    live: usize,

    /// Whether to record handled pairs, which only the chain criterion needs.
    ///
    /// Set from the criteria the queue is driven with, which are fixed for a computation.
    track_handled: bool,

    /// In what order pairs of one degree come out. Fixed for the queue's lifetime.
    schedule: PairSchedule,

    /// The monomial order, for a schedule that compares multiplier monomials.
    ///
    /// The queue is otherwise order-agnostic, deliberately: an lcm is a pointwise maximum and the
    /// criteria are statements about divisibility, neither of which an order enters into. Only
    /// [`PairSchedule::needs_the_monomial_order`] schedules read this, and for the others any value
    /// gives the same queue — which [`PairQueue::scheduled`] relies on to keep the old constructor.
    order: MonomialOrder,

    /// Pairs a selection heuristic set aside, still part of the pair set.
    ///
    /// **Not discarded, and not "handled".** A heuristic is not a theorem, so a pair it declines to
    /// select now has to remain available — and it has to remain available *as an unprocessed
    /// pair*, which is a stronger requirement than merely being retrievable:
    ///
    /// - Gebauer–Möller's criterion B minimizes the pending set, so a deferred pair must be visible
    ///   to it or the installation would differ from the published one. It is: see
    ///   [`PairQueue::push_pairs_from_leads`], which scans this list alongside the heap.
    /// - The chain criterion's witnesses are pairs that have been *processed*, and a deferred pair
    ///   has not been. [`PairQueue::defer_degree`] therefore moves pairs without recording them as
    ///   handled, which is why it does not go through [`PairQueue::pop`].
    ///
    /// Empty unless a selection strategy defers, and emptied by
    /// [`PairQueue::promote_deferred`] before the computation can end.
    deferred: Vec<CriticalPair<N>>,

    /// How many terms each basis element has, in index order, for a length-ranking schedule.
    ///
    /// Append-only, which is the invariant a pair's rank rests on: the rank is computed when the
    /// pair is pushed, so a count that changed under an index would let two entries for the same
    /// pair rank differently. Empty unless the caller records them; see
    /// [`PairQueue::push_term_count`].
    term_counts: Vec<usize>,

    /// What the pair updates did, for [`PairQueue::update_counts`].
    update_counts: PairUpdateCounts,

    /// #1939: whether `LM h` and each older lead are coprime, for the sparse update. Kept between
    /// updates only for the allocation; the update refills it before reading it.
    scratch_coprime: Vec<bool>,

    /// #1939: the leads as support lists, when the queue was built
    /// [`with_sparse_leads`](PairQueue::with_sparse_leads). `None` keeps the full-width update.
    sparse: Option<SparseLeads>,

    /// #1939: one sparse update's `lcm(LM h, LM g)` for each older `g`, laid out like the leads.
    scratch_sparse: SparseLeads,

    /// #2754: `G_min`, when the queue was built
    /// [`with_minimal_pairs`](PairQueue::with_minimal_pairs).
    minimal: Option<MinimalLeads>,

    /// #2754: the `G_min` members a minimal update merged an lcm with, in index order.
    scratch_partners: Vec<usize>,
}

impl<const N: usize> Default for PairQueue<N> {
    /// An empty queue under the baseline schedule.
    ///
    /// Hand-written rather than derived because the queue carries a [`MonomialOrder`], which has no
    /// `Default` — deliberately, since no order is the obvious one. The baseline schedule does not
    /// read it.
    fn default() -> Self {
        Self::new()
    }
}

impl<const N: usize> PairQueue<N> {
    /// An empty queue, under the baseline schedule.
    pub fn new() -> Self {
        Self::scheduled(PairSchedule::default())
    }

    /// An empty queue, under the given schedule.
    ///
    /// # Panics
    /// If `schedule` compares multiplier monomials, which needs an order: use
    /// [`PairQueue::scheduled_in`]. Rejected rather than defaulted, because a monomial-comparing
    /// schedule silently ranked under the wrong order would produce a different computation and
    /// look like a measurement.
    pub fn scheduled(schedule: PairSchedule) -> Self {
        assert!(
            !schedule.needs_the_monomial_order(),
            "{} compares multiplier monomials and needs an order: use scheduled_in",
            schedule.name()
        );
        Self::scheduled_in(schedule, MonomialOrder::GradedReverseLexicographic)
    }

    /// An empty queue, under the given schedule and monomial order.
    pub fn scheduled_in(schedule: PairSchedule, order: MonomialOrder) -> Self {
        Self {
            pending: BinaryHeap::new(),
            removed: HashSet::new(),
            handled: HashSet::new(),
            live: 0,
            track_handled: false,
            schedule,
            order,
            deferred: Vec::new(),
            term_counts: Vec::new(),
            update_counts: PairUpdateCounts::default(),
            scratch_coprime: Vec::new(),
            sparse: None,
            scratch_sparse: SparseLeads::default(),
            minimal: None,
            scratch_partners: Vec::new(),
        }
    }

    /// The same queue, whose Gebauer–Möller update and selection-time criteria read the leads as
    /// support lists when `on` (#1939).
    ///
    /// A lead of a wide system has a handful of nonzero exponents among hundreds of variables. The
    /// full-width update forms `lcm(LM h, LM g)` across every variable for every older `g`; the
    /// sparse one forms it on the two supports and builds the full-width lcm only for a pair it
    /// stores. Every criterion decides exactly as before, so the pair set, the counts and the
    /// selection order are unchanged. The leads passed to the queue must be append-only, as F4's
    /// are: a lead is converted once, when an update first reaches it.
    pub fn with_sparse_leads(mut self, on: bool) -> Self {
        self.sparse = on.then(SparseLeads::default);
        self
    }

    /// The same queue, whose sparse Gebauer–Möller update pairs a new element only with `G_min`,
    /// the elements whose lead no other lead divides, when `on` (#2754).
    ///
    /// Becker, T., Weispfenning, V., *Gröbner Bases*, Algorithm 5.5 (`UPDATE`): an element whose
    /// lead the new lead divides leaves `G_min` once its pair with the new element is formed, and
    /// is never paired again. Its pending pairs stay pending, and criterion B still reads them.
    /// Within `G_min` no lead coprime to the new one divides another member's lcm with it, so
    /// coprime members are only criterion F's and are never merged. A new element whose lead a
    /// member divides (possible within one batch) is paired as any other and does not join.
    ///
    /// Serves only with [`with_sparse_leads`](PairQueue::with_sparse_leads), under Gebauer–Möller
    /// with the product criterion; otherwise the update is the sparse or full-width one. The
    /// reduced basis is the same; the pair set differs where an equal-lcm class's oldest partner
    /// has left `G_min`, or a class's coprime member has.
    pub fn with_minimal_pairs(mut self, on: bool) -> Self {
        self.minimal = on.then(MinimalLeads::default);
        self
    }

    /// What [`PairQueue::push_pairs_from_leads`] has done since the queue was made (#1935).
    pub fn update_counts(&self) -> PairUpdateCounts {
        self.update_counts
    }

    /// Record how many terms the next basis element has, for a schedule that ranks by it.
    ///
    /// Append-only by construction, so the counts a pushed pair was ranked with cannot be
    /// rewritten. The basis both engines maintain is append-only too, so this is the shape the
    /// data already has: call it once per element, before that element's pairs are pushed.
    pub fn push_term_count(&mut self, terms: usize) {
        self.term_counts.push(terms);
    }

    /// The schedule this queue selects under.
    pub fn schedule(&self) -> PairSchedule {
        self.schedule
    }

    /// Every pair of the given basis.
    pub fn seeded<F: FiniteField>(
        basis: &[MultivariatePolynomial<N, F>],
        order: MonomialOrder,
    ) -> Self {
        Self::seeded_from_leads(
            &leading_monomials(basis, order),
            &PairCriteria::NONE,
            &mut CriterionCounts::default(),
        )
    }

    /// Every pair of a basis given by its leading monomials, less those a criterion discards.
    ///
    /// Seeding is incremental in the same way appending is: element `i` is paired with everything
    /// before it, so an insertion-time criterion sees the same prefix it would see during the
    /// computation proper and makes the same decision.
    pub fn seeded_from_leads(
        leads: &[Monomial<N>],
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
    ) -> Self {
        Self::seeded_from_leads_scheduled(
            leads,
            criteria,
            PairSchedule::default(),
            MonomialOrder::GradedReverseLexicographic,
            counts,
        )
    }

    /// As [`PairQueue::seeded_from_leads`], under the given schedule and monomial order.
    ///
    /// The order is only read by a schedule that compares multiplier monomials; for every other
    /// schedule any value gives the same queue.
    ///
    /// A separate constructor rather than an extra parameter on the existing one, so that the two
    /// engines and the existing tests that drive the queue directly keep the signature they were
    /// written against and the baseline stays the thing you get by not asking for anything.
    pub fn seeded_from_leads_scheduled(
        leads: &[Monomial<N>],
        criteria: &PairCriteria,
        schedule: PairSchedule,
        order: MonomialOrder,
        counts: &mut CriterionCounts,
    ) -> Self {
        Self::seeded_from_leads_ranked(leads, &[], criteria, schedule, order, counts)
    }

    /// As [`PairQueue::seeded_from_leads_scheduled`], with the basis's term counts.
    ///
    /// The counts are only read by a [`PairSchedule::ranks_by_term_count`] schedule, which cannot
    /// be driven without them; for every other schedule an empty slice gives the same queue, which
    /// is what lets [`PairQueue::seeded_from_leads_scheduled`] keep its signature.
    ///
    /// # Panics
    /// If `term_counts` is shorter than `leads` under a length-ranking schedule — see
    /// [`PairQueue::push_term_count`].
    pub fn seeded_from_leads_ranked(
        leads: &[Monomial<N>],
        term_counts: &[usize],
        criteria: &PairCriteria,
        schedule: PairSchedule,
        order: MonomialOrder,
        counts: &mut CriterionCounts,
    ) -> Self {
        Self::scheduled_in(schedule, order)
            .seeded_with(leads, term_counts, criteria, counts, &|| false)
            .expect("never stopped")
    }

    /// This queue with `term_counts` recorded and every pair of `leads` pushed, as
    /// [`PairQueue::seeded_from_leads_ranked`] does, keeping how the queue was built. `None` once
    /// `stop` holds, polled before each element's pairs.
    pub(crate) fn seeded_with(
        mut self,
        leads: &[Monomial<N>],
        term_counts: &[usize],
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
        stop: &dyn Fn() -> bool,
    ) -> Option<Self> {
        for &terms in term_counts {
            self.push_term_count(terms);
        }
        for right in 0..leads.len() {
            if stop() {
                return None;
            }
            self.push_pairs_from_leads(leads, right, criteria, counts);
        }
        Some(self)
    }

    /// The pending pairs and the chain criterion's handled set, as sorted keys (#1228).
    ///
    /// Lazily deleted entries are left out, so the snapshot is the pair set itself and not the
    /// heap. [`PairQueue::restored`] rebuilds a queue that selects identically from it.
    ///
    /// # Panics
    /// If pairs are deferred: a deferring strategy is not resumable.
    pub(crate) fn snapshot(&self) -> (Vec<PairKey>, Vec<PairKey>) {
        assert!(
            self.deferred.is_empty(),
            "a deferring queue is not resumable"
        );
        let mut pending: Vec<PairKey> = self
            .pending
            .iter()
            .map(|Reverse(entry)| (entry.left, entry.right))
            .filter(|key| !self.removed.contains(key))
            .collect();
        pending.sort_unstable();
        let mut handled: Vec<PairKey> = self.handled.iter().copied().collect();
        handled.sort_unstable();
        (pending, handled)
    }

    /// A queue holding exactly `pending`, with `handled` as the chain criterion's handled set.
    ///
    /// Selection depends only on the pairs and the schedule, never on heap layout, so the
    /// rebuilt queue pops the same pairs in the same order as the one the snapshot came from.
    pub(crate) fn restored(
        schedule: PairSchedule,
        order: MonomialOrder,
        leads: &[Monomial<N>],
        term_counts: &[usize],
        pending: &[PairKey],
        handled: &[PairKey],
        track_handled: bool,
    ) -> Self {
        let mut queue = Self::scheduled_in(schedule, order);
        queue.term_counts.extend_from_slice(term_counts);
        queue.track_handled = track_handled;
        queue.handled.extend(handled.iter().copied());
        for &(left, right) in pending {
            queue.push(CriticalPair::from_leads(leads, left, right));
        }
        queue
    }

    /// Whether the chain criterion's handled set is being recorded.
    pub(crate) fn tracks_handled(&self) -> bool {
        self.track_handled
    }

    /// True if no pairs remain.
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    /// The number of pairs waiting.
    pub fn len(&self) -> usize {
        self.live
    }

    /// Add the pairs of the basis element at `added` with every element before it.
    ///
    /// Those are the only new pairs when an element is appended, which is the point: everything
    /// already handled stays handled.
    pub fn push_pairs_with<F: FiniteField>(
        &mut self,
        basis: &[MultivariatePolynomial<N, F>],
        added: usize,
        order: MonomialOrder,
    ) {
        self.push_pairs_from_leads(
            &leading_monomials(basis, order),
            added,
            &PairCriteria::NONE,
            &mut CriterionCounts::default(),
        );
    }

    /// Add the pairs of the element at `added` with every element before it, from leading
    /// monomials, less those an insertion-time criterion discards.
    ///
    /// This is the insertion point Gebauer–Möller acts at: it minimizes the pair *set* as it is
    /// built, which is cheaper and discards more than filtering a selected batch can, because it
    /// can compare the new element's pairs against one another.
    ///
    /// The baseline inserts every pair. `counts.gebauer_moller` records how many were not.
    ///
    /// # Gebauer–Möller
    ///
    /// Gebauer, R., Möller, H. M. (1988), *On an installation of Buchberger's algorithm*, J.
    /// Symbolic Computation 6, 275–286, criteria B, M and F; as installed in Becker, T.,
    /// Weispfenning, V., *Gröbner Bases*, Algorithm 5.5 (`UPDATE`). Writing `h` for the element
    /// just added and `B` for the pending set, with all three conditions on leading monomials:
    ///
    /// - **B**, applied to the pairs already pending. Discard `(g1, g2)` when `LM(h)` divides
    ///   `lcm(LM g1, LM g2)` and `lcm(LM g1, LM h)` and `lcm(LM h, LM g2)` both *differ* from it.
    ///   This is Buchberger's chain criterion with `h` as the witness, and the two inequalities
    ///   are what make it sound without any bookkeeping: together with the divisibility they say
    ///   both witness lcms divide `lcm(LM g1, LM g2)` strictly, so the justification descends in
    ///   a well-founded order and cannot be circular. Dropping either inequality is the classic
    ///   unsound shortcut.
    /// - **M**, applied to the new pairs `(h, g)`. Keep only pairs whose lcm is minimal under
    ///   divisibility among the new pairs: discard `(h, g)` when another new pair's lcm divides
    ///   `lcm(LM h, LM g)`. The asymmetry between the not-yet-examined candidates and the already
    ///   accepted ones is what keeps exactly one pair per lcm when several are equal. Which one
    ///   is a free choice, and Zeebra keeps the **oldest** `g` (#2511): a not-yet-examined pair
    ///   with an equal lcm blocks only if its lead is coprime to `LM h`, so a class with a
    ///   coprime member still loses every pair to F. The published order keeps the newest, and
    ///   on homogeneous MQ that pair's rows reach up to 14% more columns at the middle degrees
    ///   than msolve's, which keeps the oldest (`docs/research/2511-equal-lcm-partner.md`).
    /// - **F**, applied to the new pairs that survived M. Discard `(h, g)` when `LM(h)` and
    ///   `LM(g)` are relatively prime. Such a pair is admitted to the intermediate set first, so
    ///   that it can block another pair with the same lcm under M, and only then discarded —
    ///   which is why F is a second pass and not part of the first test.
    ///
    /// F is Buchberger's first criterion, so it is applied only when
    /// [`PairCriteria::product`] is also set. Keeping a pair is never unsound, only slower.
    pub fn push_pairs_from_leads(
        &mut self,
        leads: &[Monomial<N>],
        added: usize,
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
    ) {
        // The chain criterion is the only reader of the handled set, so it is only recorded when
        // the computation asked for it.
        self.track_handled |= criteria.chain;
        self.update_counts.updates += 1;

        if !criteria.gebauer_moller {
            if let Some(sparse) = self.sparse.as_mut() {
                sparse.sync(leads, added);
            }
            for existing in 0..added {
                self.push(CriticalPair::from_leads(leads, existing, added));
            }
            self.update_counts.candidates += added;
            self.update_counts.pairs_inserted += added;
            return;
        }

        if self.sparse.is_some() {
            if self.minimal.is_some() && criteria.product {
                self.push_pairs_minimal(leads, added, counts);
            } else {
                self.push_pairs_sparse(leads, added, criteria, counts);
            }
            return;
        }

        let lead_h = leads[added];
        let degree_h = lead_h.degree();

        // `a` divides `b` only if `deg a <= deg b`. Counted in locals and added once at the end:
        // the loops below are sensitive to their code generation (#1867).
        let full = std::cell::Cell::new(0usize);
        let decided = std::cell::Cell::new(0usize);
        let b_lcms = std::cell::Cell::new(0usize);

        // Criterion B. Applied to the old pairs before the new ones are inserted, as published:
        // a new pair (g, h) has lcm(LM g, LM h) = lcm(LM g, LM h), so the equality guard would
        // keep it regardless, but following the published order keeps the two sets distinct.
        // The witness lcms are formed only for a pair `LM h` divides, and a pair of lower degree
        // than `LM h` is decided by the degree alone (#2201).
        let condition = |pair: &CriticalPair<N>| {
            if degree_h > pair.degree {
                decided.set(decided.get() + 1);
                return false;
            }
            full.set(full.get() + 1);
            if !divides(&lead_h, &pair.lcm) {
                return false;
            }
            b_lcms.set(b_lcms.get() + 1);
            if Monomial::lcm(&leads[pair.left], &lead_h) == pair.lcm {
                return false;
            }
            b_lcms.set(b_lcms.get() + 1);
            Monomial::lcm(&lead_h, &leads[pair.right]) != pair.lcm
        };

        let stale: Vec<PairKey> = self
            .pending
            .iter()
            .map(|Reverse(entry)| entry)
            .filter(|entry| !self.removed.contains(&(entry.left, entry.right)))
            .filter(|entry| {
                // Decided from the entry, as `condition` would from the pair behind it.
                if degree_h > entry.degree {
                    decided.set(decided.get() + 1);
                    return false;
                }
                condition(&entry.pair)
            })
            .map(|entry| (entry.left, entry.right))
            .collect();
        for key in stale {
            self.removed.insert(key);
            self.live -= 1;
            counts.gebauer_moller += 1;
            counts.gebauer_moller_b += 1;
        }
        self.purge_removed();

        // The deferred pairs are part of the pair set, so criterion B applies to them too. Removing
        // them here rather than after promotion is what makes a deferring strategy's pair-set
        // minimization identical to a non-deferring one's, instead of merely similar.
        let before = self.deferred.len();
        self.deferred.retain(|pair| !condition(pair));
        counts.gebauer_moller += before - self.deferred.len();
        counts.gebauer_moller_b += before - self.deferred.len();

        // Criterion M. `accepted` holds the indices `g` whose pair with `h` survived, in the order
        // they were examined, which is the published algorithm's intermediate set `D`.
        //
        // `lcm(LM h, LM o)` divides `lcm(LM h, LM g)` exactly when `LM o` does, because `LM h`
        // already divides the latter, so a blocking test is one divisibility test against the
        // lcm of the candidate and needs no lcm of its own (#2201; see `blocks_pair`).
        let (mut lcms, mut coprimality, mut tests) = (0usize, 0usize, 0usize);
        let mut accepted: Vec<usize> = Vec::new();
        for existing in 0..added {
            coprimality += 1;
            if are_relatively_prime(&lead_h, &leads[existing]) {
                accepted.push(existing);
                continue;
            }

            lcms += 1;
            let lcm = Monomial::lcm(&lead_h, &leads[existing]);
            // Two plain loops, not one chained `any`: the chain's closure was compiled out of
            // line by an unrelated change elsewhere in the crate, which made this loop 3.8 times
            // slower and an eight-worker run 15% slower (#1867).
            // #2511: a not-yet-examined pair with the same lcm does not block, unless its lead is
            // coprime to `LM h`, so an equal-lcm class keeps its oldest partner.
            let mut blocked = false;
            for other in (existing + 1)..added {
                tests += 1;
                if blocks_pair(&leads[other], &lcm)
                    && !ties_without_coprimality(
                        &lead_h,
                        &leads[other],
                        &lcm,
                        &mut lcms,
                        &mut coprimality,
                    )
                {
                    blocked = true;
                    break;
                }
            }
            if !blocked {
                for &other in &accepted {
                    tests += 1;
                    if blocks_pair(&leads[other], &lcm) {
                        blocked = true;
                        break;
                    }
                }
            }

            if blocked {
                counts.gebauer_moller += 1;
                counts.gebauer_moller_m += 1;
            } else {
                accepted.push(existing);
            }
        }

        // Criterion F.
        let mut inserted = 0;
        for existing in accepted {
            if criteria.product {
                coprimality += 1;
                if are_relatively_prime(&lead_h, &leads[existing]) {
                    counts.gebauer_moller += 1;
                    counts.gebauer_moller_f += 1;
                    continue;
                }
            }
            inserted += 1;
            self.push(CriticalPair::from_leads(leads, existing, added));
        }

        let work = &mut self.update_counts;
        work.candidates += added;
        work.pairs_inserted += inserted;
        // A blocking test forms no lcm (#2767).
        work.lcms += lcms + b_lcms.get();
        work.divisibility_tests += tests + full.get();
        work.coprimality_tests += coprimality;
        work.prefiltered += decided.get();
    }

    /// [`PairQueue::push_pairs_from_leads`]'s Gebauer–Möller update on support lists (#1939).
    ///
    /// The same criteria B, M and F in the same order, each test decided as the full-width update
    /// decides it. The full-width lcm is formed only for a pair that is stored.
    fn push_pairs_sparse(
        &mut self,
        leads: &[Monomial<N>],
        added: usize,
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
    ) {
        let mut sparse = self.sparse.take().expect("called on a sparse queue");
        sparse.sync(leads, added);
        let mut lcms = std::mem::take(&mut self.scratch_sparse);
        let mut coprime = std::mem::take(&mut self.scratch_coprime);
        lcms.clear();
        coprime.clear();

        let (h_vars, h_exps) = sparse.support(added);
        let (degree_h, mask_h) = (sparse.degrees[added], sparse.masks[added]);
        for existing in 0..added {
            let (degree_g, mask_g) = (sparse.degrees[existing], sparse.masks[existing]);
            lcms.masks.push(mask_h | mask_g);
            // Disjoint masks are disjoint supports. The lcm of a coprime pair is never merged:
            // such a pair is kept without a test, and as a blocker it is read through
            // `LM g` alone (below). On a wide ring that is nearly every pair (#1916).
            if mask_h & mask_g == 0 {
                lcms.offsets.push(lcms.vars.len());
                lcms.degrees.push(degree_h + degree_g);
                coprime.push(true);
                continue;
            }
            let (g_vars, g_exps) = sparse.support(existing);
            let shared = lcms.push_lcm(h_vars, h_exps, g_vars, g_exps);
            lcms.degrees.push(degree_h + degree_g - shared.overlap);
            coprime.push(!shared.common);
        }

        let (mut full, mut decided) = (0usize, 0usize);

        // Criterion B. Once `LM h` divides `lcm(LM g1, LM g2)`, so does `lcm(LM g1, LM h)`, which
        // then equals it exactly when the two degrees are equal.
        let mut condition = |pair: &CriticalPair<N>| {
            if degree_h > pair.degree {
                decided += 1;
                return false;
            }
            full += 1;
            let exponents = pair.lcm.exponents();
            h_vars
                .iter()
                .zip(h_exps)
                .all(|(&var, &exp)| exponents[var as usize] >= exp)
                && lcms.degrees[pair.left] != pair.degree
                && lcms.degrees[pair.right] != pair.degree
        };
        let stale: Vec<PairKey> = self
            .pending
            .iter()
            .map(|Reverse(entry)| entry)
            .filter(|entry| !self.removed.contains(&(entry.left, entry.right)))
            .filter(|entry| condition(&entry.pair))
            .map(|entry| (entry.left, entry.right))
            .collect();
        for key in stale {
            self.removed.insert(key);
            self.live -= 1;
            counts.gebauer_moller += 1;
            counts.gebauer_moller_b += 1;
        }
        self.purge_removed();
        let before = self.deferred.len();
        self.deferred.retain(|pair| !condition(pair));
        counts.gebauer_moller += before - self.deferred.len();
        counts.gebauer_moller_b += before - self.deferred.len();

        // Criterion M, as in the full-width update.
        let mut accepted: Vec<usize> = Vec::new();
        let (mut tests, mut skipped) = (0usize, 0usize);
        for existing in 0..added {
            if coprime[existing] {
                accepted.push(existing);
                continue;
            }
            let (degree, mask) = (lcms.degrees[existing], lcms.masks[existing]);
            let (l_vars, l_exps) = lcms.support(existing);
            let mut blocks = |other: usize| {
                if lcms.degrees[other] > degree || lcms.masks[other] & !mask != 0 {
                    skipped += 1;
                    return false;
                }
                tests += 1;
                // `l` is a multiple of `LM h`, so a coprime `LM o` has `LM h * LM o` divide it
                // exactly when `LM o` does.
                let (o_vars, o_exps) = if coprime[other] {
                    sparse.support(other)
                } else {
                    lcms.support(other)
                };
                support_divides(o_vars, o_exps, l_vars, l_exps)
            };
            // #2511: equal lcms have equal degrees; see the full-width update.
            let mut blocked = false;
            for other in (existing + 1)..added {
                if blocks(other) && (coprime[other] || lcms.degrees[other] < degree) {
                    blocked = true;
                    break;
                }
            }
            if !blocked {
                for &other in &accepted {
                    if blocks(other) {
                        blocked = true;
                        break;
                    }
                }
            }
            if blocked {
                counts.gebauer_moller += 1;
                counts.gebauer_moller_m += 1;
            } else {
                accepted.push(existing);
            }
        }

        // Criterion F, and the one full-width lcm per stored pair.
        let mut inserted = 0;
        for existing in accepted {
            if criteria.product && coprime[existing] {
                counts.gebauer_moller += 1;
                counts.gebauer_moller_f += 1;
                continue;
            }
            inserted += 1;
            self.push(CriticalPair::from_leads(leads, existing, added));
        }

        let work = &mut self.update_counts;
        work.candidates += added;
        work.pairs_inserted += inserted;
        work.lcms += inserted;
        work.divisibility_tests += tests + full;
        work.prefiltered += skipped + decided;

        self.sparse = Some(sparse);
        self.scratch_sparse = lcms;
        self.scratch_coprime = coprime;
    }

    /// [`PairQueue::push_pairs_sparse`] over `G_min` under the product criterion (#2754; see
    /// [`PairQueue::with_minimal_pairs`]).
    ///
    /// Criterion B is unchanged, with a witness lcm's degree formed only for a pair `LM h`
    /// divides. Criteria M and F read only the members: a coprime member is F's, and M runs over
    /// the rest in index order as the sparse update does, with no coprime blocker to consult.
    fn push_pairs_minimal(
        &mut self,
        leads: &[Monomial<N>],
        added: usize,
        counts: &mut CriterionCounts,
    ) {
        let mut sparse = self.sparse.take().expect("called on a sparse queue");
        sparse.sync(leads, added);
        let mut minimal = self.minimal.take().expect("called on a minimal queue");
        minimal.sync(&sparse, added);
        let mut lcms = std::mem::take(&mut self.scratch_sparse);
        let mut partners = std::mem::take(&mut self.scratch_partners);
        lcms.clear();
        partners.clear();

        let (h_vars, h_exps) = sparse.support(added);
        let (degree_h, mask_h) = (sparse.degrees[added], sparse.masks[added]);
        let mut coprime = 0usize;
        for &g in &minimal.members {
            let mask_g = sparse.masks[g];
            if mask_h & mask_g == 0 {
                coprime += 1;
                continue;
            }
            let kept = lcms.len();
            let (g_vars, g_exps) = sparse.support(g);
            let shared = lcms.push_lcm(h_vars, h_exps, g_vars, g_exps);
            if !shared.common {
                lcms.truncate(kept);
                coprime += 1;
                continue;
            }
            lcms.degrees
                .push(degree_h + sparse.degrees[g] - shared.overlap);
            lcms.masks.push(mask_h | mask_g);
            partners.push(g);
        }

        let (mut full, mut decided) = (0usize, 0usize);
        let mut condition = |pair: &CriticalPair<N>| {
            if degree_h > pair.degree {
                decided += 1;
                return false;
            }
            full += 1;
            let exponents = pair.lcm.exponents();
            h_vars
                .iter()
                .zip(h_exps)
                .all(|(&var, &exp)| exponents[var as usize] >= exp)
                && sparse.lcm_degree(added, pair.left) != pair.degree
                && sparse.lcm_degree(added, pair.right) != pair.degree
        };
        // The entry's degree and mask decide most of the walk before the removed set or the
        // pointer is read; a removed entry is skipped either way.
        let (mut lower, mut masked) = (0usize, 0usize);
        let stale: Vec<PairKey> = self
            .pending
            .iter()
            .map(|Reverse(entry)| entry)
            .filter(|entry| {
                if degree_h > entry.degree {
                    lower += 1;
                    return false;
                }
                if mask_h & !entry.lcm_mask != 0 {
                    masked += 1;
                    return false;
                }
                true
            })
            .filter(|entry| !self.removed.contains(&(entry.left, entry.right)))
            .filter(|entry| condition(&entry.pair))
            .map(|entry| (entry.left, entry.right))
            .collect();
        for key in stale {
            self.removed.insert(key);
            self.live -= 1;
            counts.gebauer_moller += 1;
            counts.gebauer_moller_b += 1;
        }
        self.purge_removed();
        let before = self.deferred.len();
        self.deferred.retain(|pair| !condition(pair));
        counts.gebauer_moller += before - self.deferred.len();
        counts.gebauer_moller_b += before - self.deferred.len();

        // Criterion M over the partners, whose positions index `lcms`.
        let mut accepted: Vec<usize> = Vec::new();
        let (mut tests, mut skipped) = (0usize, 0usize);
        for k in 0..partners.len() {
            let (degree, mask) = (lcms.degrees[k], lcms.masks[k]);
            let (l_vars, l_exps) = lcms.support(k);
            let mut blocks = |other: usize| {
                if lcms.degrees[other] > degree || lcms.masks[other] & !mask != 0 {
                    skipped += 1;
                    return false;
                }
                tests += 1;
                let (o_vars, o_exps) = lcms.support(other);
                support_divides(o_vars, o_exps, l_vars, l_exps)
            };
            // #2511: a not-yet-examined partner blocks only with a smaller lcm.
            let mut blocked = false;
            for other in (k + 1)..partners.len() {
                if blocks(other) && lcms.degrees[other] < degree {
                    blocked = true;
                    break;
                }
            }
            if !blocked {
                for &other in &accepted {
                    if blocks(other) {
                        blocked = true;
                        break;
                    }
                }
            }
            if blocked {
                counts.gebauer_moller += 1;
                counts.gebauer_moller_m += 1;
            } else {
                accepted.push(k);
            }
        }
        counts.gebauer_moller += coprime;
        counts.gebauer_moller_f += coprime;
        for &k in &accepted {
            let pair = CriticalPair::from_leads(leads, partners[k], added);
            self.push_masked(pair, lcms.masks[k]);
        }

        let work = &mut self.update_counts;
        work.candidates += minimal.members.len();
        work.pairs_inserted += accepted.len();
        work.lcms += accepted.len();
        work.divisibility_tests += tests + full;
        work.prefiltered += skipped + decided + lower + masked;

        minimal.insert(&sparse, added);
        self.sparse = Some(sparse);
        self.minimal = Some(minimal);
        self.scratch_sparse = lcms;
        self.scratch_partners = partners;
    }

    /// Insert a pair into the pending set.
    ///
    /// The one place a heap entry is created, which is what makes "every entry carries the queue's
    /// schedule" an invariant rather than a convention.
    fn push(&mut self, pair: CriticalPair<N>) {
        self.push_masked(pair, u128::MAX);
    }

    /// [`PairQueue::push`] with the lcm's folded support mask (#2754).
    fn push_masked(&mut self, pair: CriticalPair<N>, lcm_mask: u128) {
        self.live += 1;
        let pair_length = self.pair_length(&pair);
        self.pending.push(Reverse(ScheduledPair {
            schedule: self.schedule,
            order: self.order,
            pair_length,
            degree: pair.degree,
            left: pair.left,
            right: pair.right,
            lcm_mask,
            pair: Box::new(pair),
        }));
    }

    /// `slimgb`'s `pair_weighted_length` over a prime field: `terms(left) + terms(right) - 2`.
    ///
    /// Zero under a schedule that does not rank by it, so the term counts are only required where
    /// they are read. A basis element has at least one term — a zero polynomial has no leading
    /// monomial and is not one — so the published `- 2` cannot go negative.
    ///
    /// # Panics
    /// If a length-ranking schedule has no recorded count for either index. Refused rather than
    /// defaulted, for [`PairQueue::scheduled`]'s reason: a schedule silently ranking every pair
    /// equal would fall through to the baseline's tiebreak and look like a measurement of itself.
    fn pair_length(&self, pair: &CriticalPair<N>) -> u64 {
        if !self.schedule.ranks_by_term_count() {
            return 0;
        }
        let terms = |index: usize| -> u64 {
            let count = self.term_counts.get(index).unwrap_or_else(|| {
                panic!(
                    "{} ranks by term count and basis element {} has none recorded: \
                     seed the queue with seeded_from_leads_ranked",
                    self.schedule.name(),
                    index
                )
            });
            *count as u64
        };
        (terms(pair.left) + terms(pair.right)).saturating_sub(2)
    }

    /// Drop every lazily deleted entry from the heap once they outnumber the pending pairs.
    ///
    /// Criterion B walks the whole heap at each update, and an entry it deleted stays until it
    /// reaches the top. On a wide ring most of a walk was over deleted entries, one hash probe
    /// each (#1916). Selection reads the heap through `Ord`, which is total, so rebuilding the
    /// heap changes no order; the bound keeps the rebuilds to a constant per deletion.
    fn purge_removed(&mut self) {
        if self.removed.len() <= self.live.max(PURGE_FLOOR) {
            return;
        }
        let removed = std::mem::take(&mut self.removed);
        self.pending
            .retain(|Reverse(entry)| !removed.contains(&(entry.left, entry.right)));
    }

    /// Drop lazily deleted entries from the top of the heap, so that the top is a pending pair.
    fn drop_stale_top(&mut self) {
        while !self.removed.is_empty() {
            let Some(Reverse(top)) = self.pending.peek() else {
                return;
            };
            let key = (top.left, top.right);
            if !self.removed.remove(&key) {
                return;
            }
            self.pending.pop();
        }
    }

    /// The next pair: of minimum lcm degree, and within that degree whichever the schedule ranks
    /// first.
    pub fn pop(&mut self) -> Option<CriticalPair<N>> {
        self.take(true)
    }

    /// Take the top pair, recording it as handled only if `processed`.
    ///
    /// `processed = false` is deferral, and the flag is not a convenience: the chain criterion may
    /// only discard a pair on the strength of witnesses that have been *reduced*, so a pair that
    /// left the pending set without being reduced must not enter `handled`. Letting it would close
    /// the justification loop the criterion's soundness argument rules out.
    fn take(&mut self, processed: bool) -> Option<CriticalPair<N>> {
        self.drop_stale_top();
        let Reverse(ScheduledPair { pair, .. }) = self.pending.pop()?;
        self.live -= 1;
        if processed && self.track_handled {
            self.handled.insert((pair.left, pair.right));
        }
        Some(*pair)
    }

    /// The lcm degree the next batch would be selected at, or `None` if nothing is pending.
    ///
    /// For a selection strategy that has to decide how large a batch to ask for *before* asking:
    /// the cap depends on the degree, and the degree is only knowable from the queue. Takes `&mut`
    /// because establishing it means skipping any lazily deleted entries at the top, which is the
    /// same work `select_batch` would have done.
    pub fn next_degree(&mut self) -> Option<u64> {
        self.drop_stale_top();
        self.pending.peek().map(|Reverse(entry)| entry.degree)
    }

    /// How many pending pairs are at `degree`.
    ///
    /// A scan of the heap, so a caller should ask only when it needs the answer. It exists because
    /// "did the cap bind?" is a question about the degree being selected and not about the queue:
    /// `len()` counts pairs at every degree, and using it would charge a cap with withholding
    /// pairs it was never offered.
    pub fn pending_at_degree(&self, degree: u64) -> usize {
        self.pending
            .iter()
            .filter(|Reverse(entry)| entry.degree == degree)
            .filter(|Reverse(entry)| !self.removed.contains(&(entry.left, entry.right)))
            .count()
    }

    /// Pairs waiting, pending and deferred together.
    ///
    /// What a main loop has to test to know whether it is finished: an empty pending set with
    /// deferred pairs left is not a finished computation.
    pub fn has_work(&self) -> bool {
        self.live > 0 || !self.deferred.is_empty()
    }

    /// Pairs set aside by a selection heuristic.
    pub fn deferred_len(&self) -> usize {
        self.deferred.len()
    }

    /// What the queue currently occupies, in entries rather than in bytes.
    ///
    /// Entries and not bytes because only the caller knows `N`, and `size_of` is what turns one
    /// into the other. Every count here is a field read, so a main loop may take it once per batch
    /// without paying for a scan.
    pub fn footprint(&self) -> PairQueueFootprint {
        PairQueueFootprint {
            heap_entries: self.pending.len(),
            live: self.live,
            removed: self.removed.len(),
            handled: self.handled.len(),
            deferred: self.deferred.len(),
        }
    }

    /// Recompute every derived field from `leads` and compare it to what is stored.
    ///
    /// `leads` is a parameter because a pair carries indices and monomials but deliberately not the
    /// two leading monomials (see [`CriticalPair::larger_multiplier`]), so there is nothing to
    /// recompute against without them. The caller holding both is F4's main loop.
    ///
    /// What this catches that the type system does not: `live` drifting from the heap, a pair whose
    /// lcm or multipliers no longer match the leads it names, the pending and deferred sets
    /// overlapping — which would let one pair be processed twice — and a deferred pair recorded as
    /// handled, which would let the chain criterion use an unprocessed pair as a witness and
    /// discard a pair that is not redundant.
    ///
    /// Modelled on Singular's `kTest_TS` (`kernel/GBEngine/kutil.cc`), which checks `S`, `T`, `L`
    /// and their cross-indices against each other rather than in isolation; see
    /// `docs/research/singular-engine-notes.md` §6.
    ///
    /// Debug-only, like `MonicBasis::check`, and the call site is gated the same way.
    ///
    /// # Panics
    /// If any stored field disagrees with its recomputation.
    #[cfg(debug_assertions)]
    pub(crate) fn check(&self, leads: &[Monomial<N>]) {
        // `live` is maintained by hand across push, pop, lazy deletion and deferral, and a drift
        // in it is silent: it is what `is_empty` reads, so too low ends a computation early.
        let live = self
            .pending
            .iter()
            .filter(|entry| !self.removed.contains(&(entry.0.left, entry.0.right)))
            .count();
        assert_eq!(
            self.live, live,
            "PairQueue: live is {} but the heap holds {live} entries not in `removed`",
            self.live
        );

        let mut pending_keys: HashSet<PairKey> = HashSet::new();
        for entry in &self.pending {
            let pair = &entry.0.pair;
            self.check_pair(pair, leads, "pending");
            if !self.removed.contains(&(pair.left, pair.right)) {
                pending_keys.insert((pair.left, pair.right));
            }
            assert_eq!(
                entry.0.schedule,
                self.schedule,
                "PairQueue: heap entry ({}, {}) carries schedule {} but the queue is {}",
                pair.left,
                pair.right,
                entry.0.schedule.name(),
                self.schedule.name()
            );
        }

        for pair in &self.deferred {
            self.check_pair(pair, leads, "deferred");
            let key = (pair.left, pair.right);
            assert!(
                !pending_keys.contains(&key),
                "PairQueue: pair ({}, {}) is both pending and deferred, so it could be \
                 processed twice",
                pair.left,
                pair.right
            );
            assert!(
                !self.handled.contains(&key),
                "PairQueue: deferred pair ({}, {}) is recorded as handled, so the chain \
                 criterion could use an unprocessed pair as a witness",
                pair.left,
                pair.right
            );
        }

        // #1939: the sparse leads are converted once, so a lead changed under its index would be
        // read stale by every later update.
        if let Some(sparse) = &self.sparse {
            for (index, lead) in leads.iter().enumerate().take(sparse.len()) {
                let mut converted = SparseLeads::default();
                converted.push(lead);
                assert_eq!(
                    sparse.support(index),
                    converted.support(0),
                    "PairQueue: sparse lead {index} no longer matches its leading monomial"
                );
            }
        }

        // A rank computed from a missing count would silently order every pair equal. The counts
        // are append-only precisely so that a pair's rank cannot change under it.
        if self.schedule.ranks_by_term_count() {
            assert!(
                self.term_counts.len() >= leads.len(),
                "PairQueue: schedule {} ranks by term count but only {} of {} counts are recorded",
                self.schedule.name(),
                self.term_counts.len(),
                leads.len()
            );
        }
    }

    /// One pair's lcm, degree, multipliers and index bounds, recomputed from `leads`.
    #[cfg(debug_assertions)]
    fn check_pair(&self, pair: &CriticalPair<N>, leads: &[Monomial<N>], set: &str) {
        let (left, right) = (pair.left, pair.right);
        assert!(
            left < right,
            "PairQueue {set} pair ({left}, {right}): indices are not ordered"
        );
        assert!(
            right < leads.len(),
            "PairQueue {set} pair ({left}, {right}): right is out of bounds for {} leads",
            leads.len()
        );

        let lcm = Monomial::lcm(&leads[left], &leads[right]);
        assert_eq!(
            pair.lcm, lcm,
            "PairQueue {set} pair ({left}, {right}): lcm {} disagrees with lcm of its leads, {lcm}",
            pair.lcm
        );
        assert_eq!(
            pair.degree,
            lcm.degree(),
            "PairQueue {set} pair ({left}, {right}): degree {} disagrees with lcm degree {}",
            pair.degree,
            lcm.degree()
        );

        // The two multipliers are the quotients, assigned by degree. Recomputing both and
        // comparing as a pair catches a swap, which comparing degrees alone would not.
        let from_left = lcm
            .checked_div(&leads[left])
            .expect("an lcm is divisible by each of its leads");
        let from_right = lcm
            .checked_div(&leads[right])
            .expect("an lcm is divisible by each of its leads");
        let (larger, smaller) = if from_left.degree() >= from_right.degree() {
            (from_left, from_right)
        } else {
            (from_right, from_left)
        };
        assert_eq!(
            pair.larger_multiplier, larger,
            "PairQueue {set} pair ({left}, {right}): larger_multiplier {} disagrees with the \
             recomputed {larger}",
            pair.larger_multiplier
        );
        assert_eq!(
            pair.smaller_multiplier, smaller,
            "PairQueue {set} pair ({left}, {right}): smaller_multiplier {} disagrees with the \
             recomputed {smaller}",
            pair.smaller_multiplier
        );
    }

    /// Move every pending pair of `degree` into the deferred set, and return how many.
    ///
    /// For a selection strategy that has decided it has taken enough of this degree and wants to
    /// move on. The pairs are **not** recorded as handled — see `PairQueue::deferred` — and they
    /// remain visible to Gebauer–Möller, so the pair set is minimized exactly as it would have
    /// been had they stayed pending.
    pub fn defer_degree(&mut self, degree: u64) -> usize {
        let mut moved = 0;
        loop {
            self.drop_stale_top();
            match self.pending.peek() {
                Some(Reverse(next)) if next.degree == degree => {
                    let pair = self.take(false).expect("peeked at a pair that is there");
                    self.deferred.push(pair);
                    moved += 1;
                }
                _ => return moved,
            }
        }
    }

    /// Remove every pending pair of `degree` unprocessed, and return how many.
    ///
    /// Only for pairs a theorem has shown to reduce to zero: the Hilbert-count route's certified
    /// degrees (`f4::count_route`). Not recorded as handled, so none becomes a chain-criterion
    /// witness, which is the conservative reading.
    pub fn discard_degree(&mut self, degree: u64) -> usize {
        let mut discarded = 0;
        loop {
            self.drop_stale_top();
            match self.pending.peek() {
                Some(Reverse(next)) if next.degree == degree => {
                    self.take(false).expect("peeked at a pair that is there");
                    discarded += 1;
                }
                _ => return discarded,
            }
        }
    }

    /// Remove every pair, pending and deferred, and return how many.
    ///
    /// For a computation a certificate has finished; see [`PairQueue::discard_degree`].
    pub fn discard_all(&mut self) -> usize {
        let discarded = self.live + self.deferred.len();
        self.pending.clear();
        self.removed.clear();
        self.deferred.clear();
        self.live = 0;
        discarded
    }

    /// Return every deferred pair to the pending set, and report how many.
    ///
    /// **This is what makes a deferring strategy complete**: the computation cannot end while
    /// deferred pairs remain, so every pair is eventually processed or discarded by a criterion that
    /// is a theorem. A deferral is a decision about *when*, never about *whether*.
    pub fn promote_deferred(&mut self) -> usize {
        let promoted = std::mem::take(&mut self.deferred);
        let count = promoted.len();
        for pair in promoted {
            self.push(pair);
        }
        count
    }

    /// Every remaining pair of minimum lcm degree, up to `limit` of them.
    ///
    /// This is the selection strategy F4 batches on: all the pairs at the lowest degree available,
    /// which is Faugère's `Sel` specialized to the normal strategy. `limit` caps the batch so that
    /// a degree with very many pairs cannot produce a matrix of unbounded size in one step; a
    /// limit of one reduces F4 to processing a single pair per matrix, which is a useful
    /// degenerate case to be able to test.
    ///
    /// **The `limit` is what decides whether a [`PairSchedule`] changes the batch *sets*.** Without a
    /// cap the batch is every pending pair of its degree whatever the schedule, so the sets are
    /// identical and only the row order differs; with a cap the schedule decides which pairs of the
    /// degree reach *this* matrix and which wait for the next. The pairs left behind stay pending
    /// either way, which is what makes every schedule complete.
    ///
    /// Row order is not inert even so — see [`PairSchedule`].
    ///
    /// # Panics
    /// If `limit` is `Some(0)`, which would select nothing and loop forever.
    pub fn select_batch(&mut self, limit: Option<usize>) -> Vec<CriticalPair<N>> {
        assert_ne!(limit, Some(0), "a batch of no pairs makes no progress");

        let Some(first) = self.pop() else {
            return Vec::new();
        };
        let degree = first.degree;
        let mut batch = vec![first];

        while limit.is_none_or(|limit| batch.len() < limit) {
            self.drop_stale_top();
            match self.pending.peek() {
                Some(Reverse(next)) if next.degree == degree => {
                    batch.push(self.pop().expect("peeked at a pair that is there"));
                }
                _ => break,
            }
        }

        batch
    }

    /// Discard the pairs of a selected batch that an enabled criterion proves redundant.
    ///
    /// Takes `&self` because a criterion is a statement about the pairs that are *still pending*
    /// as well as about the basis: the chain criterion may only discard `(i, j)` on the strength of
    /// a `k` whose own pairs with `i` and `j` have already been dealt with, and "already dealt
    /// with" is exactly "not in this queue".
    ///
    /// The returned batch keeps the input's order, so selection stays deterministic.
    pub fn filter_batch(
        &self,
        batch: Vec<CriticalPair<N>>,
        leads: &[Monomial<N>],
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
    ) -> Vec<CriticalPair<N>> {
        // The pairs of this batch have been selected but not yet reduced, so none of them is a
        // witness for another: see `is_discarded`. Only the chain criterion reads the set.
        let in_batch: HashSet<PairKey> = if criteria.chain {
            batch.iter().map(|pair| (pair.left, pair.right)).collect()
        } else {
            HashSet::new()
        };

        batch
            .into_iter()
            .filter(|pair| !self.discards(pair, leads, criteria, counts, &in_batch))
            .collect()
    }

    /// Discard the given selected pair if an enabled criterion proves it redundant.
    ///
    /// The one-pair-at-a-time form of [`PairQueue::filter_batch`], for an engine that selects one
    /// pair at a time. The pair must already have been popped.
    pub fn is_discarded(
        &self,
        pair: &CriticalPair<N>,
        leads: &[Monomial<N>],
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
    ) -> bool {
        self.discards(pair, leads, criteria, counts, &HashSet::new())
    }

    /// The selection-time criteria. `in_batch` holds pairs selected alongside `pair`.
    ///
    /// # The chain criterion
    ///
    /// Buchberger's chain criterion, in the form Cox, Little and O'Shea state as
    /// `Criterion(f_i, f_j, B)` in *Ideals, Varieties, and Algorithms* Sec 2.10: the pair
    /// `(i, j)` is discarded when there is a `k` outside `{i, j}` with `LM(f_k)` dividing
    /// `lcm(LM f_i, LM f_j)` **and** neither `(i, k)` nor `(k, j)` in the pair set `B`. The
    /// soundness is Sec 2.9's chain lemma: if `S(f_i, f_k)` and `S(f_k, f_j)` have standard
    /// representations then so does `S(f_i, f_j)`. Divisibility of the lcm alone does not imply
    /// that and discarding on it returns an incomplete basis.
    ///
    /// "In `B`" is read here as "not yet selected and processed", which is stronger than "absent
    /// from the pending set", and deliberately:
    ///
    /// - A pair selected in the same batch has been removed from the pending set but not yet
    ///   reduced. Three pairs on one another's lcms could then each be discarded on the strength
    ///   of the other two, and none of the three would ever be reduced. `in_batch` excludes them.
    /// - A pair Gebauer–Möller removed is absent from the pending set but was never reduced, and
    ///   its own redundancy is justified by two pairs that are still pending. Letting it witness
    ///   one of those would close the loop. Only popped pairs enter `handled`, so it cannot.
    ///
    /// With Gebauer–Möller off, every pair leaves the pending set by being selected, so the two
    /// readings coincide and this is exactly the published criterion. The invariant both
    /// installations maintain is the same one: every pair not in `B` has a standard representation
    /// modulo the final basis, justified either by a pair processed strictly earlier or by pairs
    /// whose lcm divides its own strictly.
    fn discards(
        &self,
        pair: &CriticalPair<N>,
        leads: &[Monomial<N>],
        criteria: &PairCriteria,
        counts: &mut CriterionCounts,
        in_batch: &HashSet<PairKey>,
    ) -> bool {
        // Buchberger's first criterion. The leading monomials share no variable, so their lcm is
        // their product and the S-polynomial is guaranteed to reduce to zero modulo the two of
        // them: there is no reason to put either half in a matrix.
        // #1939: a sparse queue that has reached every lead reads the two supports.
        let sparse = self
            .sparse
            .as_ref()
            .filter(|sparse| sparse.len() >= leads.len());
        let coprime = match sparse {
            Some(sparse) => sparse.coprime(pair.left, pair.right),
            None => are_relatively_prime(&leads[pair.left], &leads[pair.right]),
        };
        if criteria.product && coprime {
            counts.product += 1;
            return true;
        }

        if criteria.chain && self.chain_witness(pair, leads, in_batch).is_some() {
            counts.chain += 1;
            return true;
        }

        false
    }

    /// The index of an element witnessing the chain criterion for `pair`, if there is one.
    fn chain_witness(
        &self,
        pair: &CriticalPair<N>,
        leads: &[Monomial<N>],
        in_batch: &HashSet<PairKey>,
    ) -> Option<usize> {
        let sparse = self
            .sparse
            .as_ref()
            .filter(|sparse| sparse.len() >= leads.len());
        let lead_divides = |k: usize| match sparse {
            Some(sparse) => sparse.divides_dense(k, &pair.lcm, pair.degree),
            None => divides(&leads[k], &pair.lcm),
        };
        (0..leads.len()).find(|&k| {
            k != pair.left
                && k != pair.right
                && lead_divides(k)
                && self.is_handled(pair.left, k, in_batch)
                && self.is_handled(pair.right, k, in_batch)
        })
    }

    /// True if the pair of `a` and `b` has been selected and its batch processed.
    fn is_handled(&self, a: usize, b: usize, in_batch: &HashSet<PairKey>) -> bool {
        let key = (a.min(b), a.max(b));
        self.handled.contains(&key) && !in_batch.contains(&key)
    }
}

#[cfg(test)]
mod tests;
