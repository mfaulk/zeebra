//! Arithmetic operations for sparse multivariate polynomials.
//!
//! `Add`, `Sub` and `Neg` collect into one of their operands' maps rather than materialising a
//! `Vec` of `|a| + |b|` terms and rebuilding a third map through [`SparseMultiPoly::new`] — the
//! same change #243 made to `Mul`, one operator over. #243 left `Add` as the binding term in the
//! six-round `cico_bivariate` build, whose MDS layer folds sixteen 266 815-term state words
//! through it once per round and so allocated the sum two to three times over.
//!
//! Which map is merged into is chosen per ownership spelling, and that is the whole of the
//! optimisation: an owned operand is mutated, so `p + q` and `p += &q` allocate nothing beyond the
//! growth the sum's own support needs. Addition being commutative, the borrowed/borrowed spelling
//! clones the *larger* side and hashes the smaller.

use std::{ops, ops::Neg};

use crate::impl_mul_variants;

use crate::{
    poly::multivariate::{
        monomial_hash::MonomialMap, sparse_multivariate_multiply,
        sparse_multivariate_polynomial::SparseMultiPoly,
    },
    FiniteField, Monomial,
};

/// Merge `terms` into `accumulator`, dropping any monomial whose coefficient cancels to zero.
///
/// The canonical invariant is maintained entry by entry rather than by a `retain` pass afterwards.
/// A `retain` is linear in the accumulator, which would make `div_rem`'s `quotient += q` — one
/// term against the quotient built so far — linear in the quotient on every reduction step.
///
/// # Why there is no `reserve`
///
/// `|a| + |b|` is an upper bound on the sum's support and pre-sizing to it would save a handful of
/// rehashes, but it is the *wrong* bound to allocate: it is exactly the quantity the materialising
/// form was criticised for holding. Measured on the cancelling shape in
/// `tests/multivariate_add_memory.rs` — two 11 476-term triangles summing to one term — a
/// `reserve(|b|)` grew the accumulator's table to hold 22 952 entries and peaked at **426 KB** to
/// produce one term, against **594 KB** for materialising: a 1.4x improvement and no bound at all.
/// Letting the table grow geometrically instead only ever grows it when it is full of *live*
/// entries, so the live set is bounded by the output; the same case then peaks at under a
/// kilobyte. The amortised insert cost is unchanged, which is why this is not a trade.
fn merge_terms<const N: usize, F: FiniteField>(
    accumulator: &mut MonomialMap<N, F>,
    terms: impl Iterator<Item = (Monomial<N>, F)>,
) {
    for (monomial, coefficient) in terms {
        let cancelled = match accumulator.get_mut(&monomial) {
            Some(c) => {
                *c += coefficient;
                c.is_zero()
            }
            None => {
                // A zero coefficient is not a term of the polynomial, so it is never inserted.
                if !coefficient.is_zero() {
                    accumulator.insert(monomial, coefficient);
                }
                false
            }
        };
        if cancelled {
            accumulator.remove(&monomial);
        }
    }
}

/// Neg: -p
impl<const N: usize, F: FiniteField> Neg for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn neg(mut self) -> Self::Output {
        // One pass: `retain`'s closure holds the coefficient by mutable reference, so negating and
        // dropping the zeros happen together. The drop is not dead — `terms` admits the
        // non-canonical `0 * 1` spelling of the zero polynomial, and `-p` has always returned the
        // canonical form of it.
        self.terms.retain(|_monomial, c| {
            *c = -*c;
            !c.is_zero()
        });
        self
    }
}

/// Add: &p + &q
impl<const N: usize, F: FiniteField> ops::Add<&SparseMultiPoly<N, F>> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn add(self, other: &SparseMultiPoly<N, F>) -> Self::Output {
        // Clone the larger operand and merge the smaller into it. Addition is commutative, so the
        // choice is free, and it is the cheaper split: the clone copies a map, while the merge
        // hashes once per term of whichever side is merged.
        let (mut sum, addend) = if self.terms.len() >= other.terms.len() {
            (self.clone(), other)
        } else {
            (other.clone(), self)
        };
        sum += addend;
        sum
    }
}

/// Add: p + &q, accumulated into `p`'s map.
impl<const N: usize, F: FiniteField> ops::Add<&SparseMultiPoly<N, F>> for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn add(mut self, other: &SparseMultiPoly<N, F>) -> Self::Output {
        self += other;
        self
    }
}

/// Add: &p + q, accumulated into `q`'s map — equivalent, since addition commutes.
impl<const N: usize, F: FiniteField> ops::Add<SparseMultiPoly<N, F>> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn add(self, mut other: SparseMultiPoly<N, F>) -> Self::Output {
        other += self;
        other
    }
}

/// Add: p + q, accumulated into whichever map is larger.
impl<const N: usize, F: FiniteField> ops::Add for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn add(self, other: Self) -> Self::Output {
        let (mut sum, addend) = if self.terms.len() >= other.terms.len() {
            (self, other)
        } else {
            (other, self)
        };
        sum += addend;
        sum
    }
}

/// Add: &mut p + &mut q
impl<const N: usize, F: FiniteField> ops::Add<&mut SparseMultiPoly<N, F>>
    for &mut SparseMultiPoly<N, F>
{
    type Output = SparseMultiPoly<N, F>;

    fn add(self, other: &mut SparseMultiPoly<N, F>) -> Self::Output {
        &*self + &*other
    }
}

/// AddAssign: p += &q, merging `q`'s terms into `p`'s map.
impl<const N: usize, F: FiniteField> ops::AddAssign<&SparseMultiPoly<N, F>>
    for SparseMultiPoly<N, F>
{
    fn add_assign(&mut self, other: &SparseMultiPoly<N, F>) {
        merge_terms(
            &mut self.terms,
            other.terms.iter().map(|(monomial, c)| (*monomial, *c)),
        );
    }
}

/// AddAssign: p += q
impl<const N: usize, F: FiniteField> ops::AddAssign for SparseMultiPoly<N, F> {
    fn add_assign(&mut self, other: Self) {
        // Consuming `other`'s map rather than borrowing it, so its allocation is released here
        // instead of surviving until the end of the statement.
        merge_terms(&mut self.terms, other.terms.into_iter());
    }
}

/// Mul: &p * &q
impl<const N: usize, F: FiniteField> ops::Mul<&SparseMultiPoly<N, F>> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    /// Collected as the products are formed, by the route `sparse_multivariate_multiply::route`
    /// selects: see that module for the three routes and the dispatch between them.
    ///
    /// On the operator rather than behind an opt-in, because every form of multiplication in the
    /// crate funnels through here — `impl_mul_variants!`, `MulAssign`, `div_rem`'s `&q * divisor`,
    /// and a straight-line program's repeated-multiplication S-box — so a caller that had to opt in
    /// would be a caller that did not. Bit-identical to the materialising loop it
    /// replaces at every size; below the dispatch threshold it *is* that loop.
    fn mul(self, other: &SparseMultiPoly<N, F>) -> Self::Output {
        sparse_multivariate_multiply::multiply(self, other)
    }
}

impl_mul_variants!([const N: usize, F: FiniteField], SparseMultiPoly<N, F>);

/// Mul by a scalar: `&p * &c`.
///
/// The one definition of what scaling a multivariate polynomial means as an operator; the other
/// three ownership spellings and all four of `c * p` (`impl_left_scalar_mul!`) delegate here, so
/// no spelling can disagree with another. `scale` remains the route for code generic over `F`,
/// which the orphan rule keeps the left-hand operators out of reach of.
impl<const N: usize, F: FiniteField> ops::Mul<&F> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn mul(self, rhs: &F) -> Self::Output {
        self.scale(rhs)
    }
}

/// Mul by a scalar: `&p * c`.
impl<const N: usize, F: FiniteField> ops::Mul<F> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn mul(self, rhs: F) -> Self::Output {
        self * &rhs
    }
}

/// Mul by a scalar: `p * &c`. Scales in place, since the polynomial is owned.
impl<const N: usize, F: FiniteField> ops::Mul<&F> for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn mul(mut self, rhs: &F) -> Self::Output {
        self.scale_assign(rhs);
        self
    }
}

/// Mul by a scalar: `p * c`.
impl<const N: usize, F: FiniteField> ops::Mul<F> for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn mul(self, rhs: F) -> Self::Output {
        self * &rhs
    }
}

/// Sub: &p - &q
impl<const N: usize, F: FiniteField> ops::Sub<&SparseMultiPoly<N, F>> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn sub(self, other: &SparseMultiPoly<N, F>) -> Self::Output {
        // Subtraction does not commute, so unlike addition this is the one spelling with no owned
        // map to accumulate into and no choice about which side to clone.
        let mut difference = self.clone();
        difference -= other;
        difference
    }
}

/// Sub: p - &q, accumulated into `p`'s map.
impl<const N: usize, F: FiniteField> ops::Sub<&SparseMultiPoly<N, F>> for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn sub(mut self, other: &SparseMultiPoly<N, F>) -> Self::Output {
        self -= other;
        self
    }
}

/// Sub: &p - q, as `(-q) + p`, so that `q`'s map is the one accumulated into.
impl<const N: usize, F: FiniteField> ops::Sub<SparseMultiPoly<N, F>> for &SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn sub(self, other: SparseMultiPoly<N, F>) -> Self::Output {
        let mut difference = -other;
        difference += self;
        difference
    }
}

/// Sub: p - q
impl<const N: usize, F: FiniteField> ops::Sub for SparseMultiPoly<N, F> {
    type Output = SparseMultiPoly<N, F>;

    fn sub(mut self, other: Self) -> Self::Output {
        self -= other;
        self
    }
}

/// Sub: &mut p - &mut q
impl<const N: usize, F: FiniteField> ops::Sub<&mut SparseMultiPoly<N, F>>
    for &mut SparseMultiPoly<N, F>
{
    type Output = SparseMultiPoly<N, F>;

    fn sub(self, other: &mut SparseMultiPoly<N, F>) -> Self::Output {
        &*self - &*other
    }
}

/// SubAssign: p -= &q, merging `q`'s negated terms into `p`'s map.
impl<const N: usize, F: FiniteField> ops::SubAssign<&SparseMultiPoly<N, F>>
    for SparseMultiPoly<N, F>
{
    fn sub_assign(&mut self, other: &SparseMultiPoly<N, F>) {
        merge_terms(
            &mut self.terms,
            other.terms.iter().map(|(monomial, c)| (*monomial, -*c)),
        );
    }
}

/// SubAssign: p -= q
impl<const N: usize, F: FiniteField> ops::SubAssign for SparseMultiPoly<N, F> {
    fn sub_assign(&mut self, other: Self) {
        merge_terms(
            &mut self.terms,
            other.terms.into_iter().map(|(monomial, c)| (monomial, -c)),
        );
    }
}

#[cfg(test)]
mod tests;

/// #569: what the cross-call repeat counter counts, pinned on reductions small enough to count
/// by hand.
#[cfg(test)]
mod cross_call_repeat_tests;
