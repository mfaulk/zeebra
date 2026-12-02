//! The negacyclic transform and arithmetic in `F[x]/(x^n + 1)` (#1372), the ring of lattice
//! schemes: ML-KEM over `q = 3329`, ML-DSA over `q = 8380417`, Falcon over `q = 12289`.
//!
//! `x^n + 1` splits over a field holding a primitive `2n`th root `ψ`: its roots are the odd
//! powers of `ψ`. Evaluating at them is a cyclic transform after a twist by the powers of `ψ`.
//! Here the twist is merged into the butterflies, as Kyber's and Dilithium's reference code
//! merge it. Layer `s` splits each `x^{2m} - γ²` into `(x^m - γ)(x^m + γ)`, with `γ` read from a
//! table of powers of the root in bit-reversed order.
//!
//! **Incomplete transforms.** A field may lack the `2n`th root: `3329 - 1` is `2^8 · 13`, so
//! ML-KEM's field has a primitive 256th root but no 512th, and its transform of a degree-256
//! ring stops at 128 quadratic factors `x^2 - γ_i`. [`NegacyclicDomain`] takes that leaf width
//! (`leaf = 2` for ML-KEM); leaves are multiplied modulo their own `x^leaf - γ_i`.

use std::{
    ops::{Add, Mul, Neg, Sub},
    sync::Arc,
};

use rand::{CryptoRng, RngCore};

use crate::{fields::KnownOrder, FiniteField};

/// Why a [`NegacyclicDomain`] could not be built.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NegacyclicError {
    /// `n` or `leaf` is not a power of two, or `leaf > n`.
    Shape {
        /// The ring's degree.
        n: usize,
        /// The leaf width asked for.
        leaf: usize,
    },
    /// The root given is not a primitive `2n/leaf`th root of unity.
    NotPrimitive {
        /// The order the root must have.
        order: usize,
    },
    /// The field holds no primitive `2n/leaf`th root of unity.
    NoRoot {
        /// The order asked for.
        order: usize,
    },
}

impl std::fmt::Display for NegacyclicError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape { n, leaf } => write!(
                f,
                "n = {n} and leaf = {leaf} must be powers of two with leaf <= n"
            ),
            Self::NotPrimitive { order } => {
                write!(f, "the root is not a primitive {order}th root of unity")
            }
            Self::NoRoot { order } => {
                write!(f, "the field holds no primitive {order}th root of unity")
            }
        }
    }
}

impl std::error::Error for NegacyclicError {}

/// The tables of a negacyclic transform of length `n` that stops at leaves of width `leaf`.
///
/// The transform maps the coefficients of `a ∈ F[x]/(x^n + 1)` to its residues modulo the
/// `n / leaf` factors `x^leaf - γ_i`. Leaf `i` occupies `values[i * leaf..(i + 1) * leaf]`, and
/// `γ_i = ζ^{2 br(i) + 1}`, where `ζ` is the root, of order `2n / leaf`, and `br` reverses the
/// bits of `i` within `log2(n / leaf)` bits. This is FIPS 203's layout for ML-KEM at
/// `(n, leaf, ζ) = (256, 2, 17)` and FIPS 204's for ML-DSA at `(256, 1, 1753)`.
#[derive(Clone, Debug, PartialEq)]
pub struct NegacyclicDomain<F> {
    n: usize,
    leaf: usize,
    /// `zetas[k] = ζ^{br(k)}` for `k` in `1..n/leaf`; entry 0 is unused, as in FIPS 203.
    zetas: Vec<F>,
    /// The inverses of `zetas`.
    inverse_zetas: Vec<F>,
    /// `γ_i` of each leaf, in transform order.
    gammas: Vec<F>,
    /// `(n / leaf)^{-1}`, the inverse transform's scale.
    scale: F,
}

/// `k` with its low `bits` bits reversed.
fn bit_reverse(k: usize, bits: u32) -> usize {
    if bits == 0 {
        0
    } else {
        k.reverse_bits() >> (usize::BITS - bits)
    }
}

impl<F: FiniteField> NegacyclicDomain<F> {
    /// The transform of length `n` with leaves of width `leaf`, over `root`, which must be a
    /// primitive `2n / leaf`th root of unity.
    ///
    /// ```
    /// use zeebra::{fields::Zp3329, FiniteField, NegacyclicDomain};
    ///
    /// // ML-KEM: 17 is a primitive 256th root modulo 3329, so the transform stops at x^2 - γ.
    /// let domain = NegacyclicDomain::new(Zp3329::new(17), 256, 2).unwrap();
    /// assert_eq!(domain.zetas()[1], Zp3329::new(1729)); // FIPS 203 Appendix A
    /// ```
    ///
    /// # Errors
    /// [`NegacyclicError::Shape`] unless `n` and `leaf` are powers of two with `leaf <= n`, and
    /// [`NegacyclicError::NotPrimitive`] unless `root^{n/leaf} = -1`.
    pub fn new(root: F, n: usize, leaf: usize) -> Result<Self, NegacyclicError> {
        if !n.is_power_of_two() || !leaf.is_power_of_two() || leaf > n {
            return Err(NegacyclicError::Shape { n, leaf });
        }
        let leaves = n / leaf;
        // The order of `root` divides `2 leaves` and not `leaves`, both powers of two, so it is
        // exactly `2 leaves`.
        if root.pow(leaves as u128) != -F::one() {
            return Err(NegacyclicError::NotPrimitive { order: 2 * leaves });
        }
        let bits = leaves.trailing_zeros();
        let mut powers = Vec::with_capacity(2 * leaves);
        let mut power = F::one();
        for _ in 0..2 * leaves {
            powers.push(power);
            power *= root;
        }
        let zetas: Vec<F> = (0..leaves).map(|k| powers[bit_reverse(k, bits)]).collect();
        let inverse_zetas = zetas.iter().map(F::inverse).collect();
        let gammas = (0..leaves)
            .map(|i| powers[2 * bit_reverse(i, bits) + 1])
            .collect();
        Ok(Self {
            n,
            leaf,
            zetas,
            inverse_zetas,
            gammas,
            scale: F::new(leaves as u64).inverse(),
        })
    }

    /// The ring's degree `n`.
    pub fn n(&self) -> usize {
        self.n
    }

    /// The leaf width: `1` for a complete transform.
    pub fn leaf(&self) -> usize {
        self.leaf
    }

    /// `ζ^{br(k)}` for `k < n / leaf`, the twiddle of the `k`th butterfly group (entry 0 is
    /// `1` and unused), as FIPS 203 and 204 tabulate them.
    pub fn zetas(&self) -> &[F] {
        &self.zetas
    }

    /// `γ_i` of leaf `i`: the transform's leaf `i` is the residue modulo `x^leaf - γ_i`.
    pub fn gammas(&self) -> &[F] {
        &self.gammas
    }

    /// Replace the coefficients of `a ∈ F[x]/(x^n + 1)` in `values` by its leaves.
    ///
    /// # Panics
    /// If `values.len() != n`.
    pub fn forward(&self, values: &mut [F]) {
        assert_eq!(values.len(), self.n, "a ring element has n coefficients");
        let mut k = 1;
        let mut len = self.n / 2;
        while len >= self.leaf {
            for start in (0..self.n).step_by(2 * len) {
                let zeta = self.zetas[k];
                k += 1;
                let (low, high) = values[start..start + 2 * len].split_at_mut(len);
                for (a, b) in low.iter_mut().zip(high) {
                    let t = zeta * *b;
                    *b = *a - t;
                    *a += t;
                }
            }
            len /= 2;
        }
    }

    /// Undo [`Self::forward`]: replace leaves by the coefficients they come from.
    ///
    /// # Panics
    /// If `values.len() != n`.
    pub fn inverse(&self, values: &mut [F]) {
        assert_eq!(values.len(), self.n, "a ring element has n coefficients");
        let mut k = self.n / self.leaf;
        let mut len = self.leaf;
        while len < self.n {
            for start in (0..self.n).step_by(2 * len).rev() {
                k -= 1;
                let inverse = self.inverse_zetas[k];
                let (low, high) = values[start..start + 2 * len].split_at_mut(len);
                for (a, b) in low.iter_mut().zip(high) {
                    let t = *a;
                    *a = t + *b;
                    *b = (t - *b) * inverse;
                }
            }
            len *= 2;
        }
        for value in values.iter_mut() {
            *value *= self.scale;
        }
    }

    /// The product of two transformed elements, leaf by leaf, each modulo its `x^leaf - γ_i`.
    ///
    /// # Panics
    /// If either length is not `n`.
    pub fn multiply_leaves(&self, a: &[F], b: &[F]) -> Vec<F> {
        assert_eq!(a.len(), self.n, "a ring element has n coefficients");
        assert_eq!(b.len(), self.n, "a ring element has n coefficients");
        let ell = self.leaf;
        let mut product = vec![F::zero(); self.n];
        for (i, gamma) in self.gammas.iter().enumerate() {
            let at = i * ell;
            let (a, b) = (&a[at..at + ell], &b[at..at + ell]);
            let out = &mut product[at..at + ell];
            for (p, &x) in a.iter().enumerate() {
                for (q, &y) in b.iter().enumerate() {
                    let term = x * y;
                    if p + q < ell {
                        out[p + q] += term;
                    } else {
                        out[p + q - ell] += term * *gamma;
                    }
                }
            }
        }
        product
    }

    /// `a · b` in `F[x]/(x^n + 1)`, through the transform.
    ///
    /// # Panics
    /// If either length is not `n`.
    pub fn multiply(&self, a: &[F], b: &[F]) -> Vec<F> {
        let (mut a, mut b) = (a.to_vec(), b.to_vec());
        self.forward(&mut a);
        self.forward(&mut b);
        let mut product = self.multiply_leaves(&a, &b);
        self.inverse(&mut product);
        product
    }
}

impl<F: KnownOrder> NegacyclicDomain<F> {
    /// The transform of length `n` with leaves of width `leaf` over a primitive `2n / leaf`th
    /// root the field supplies.
    ///
    /// # Errors
    /// As [`Self::new`], and [`NegacyclicError::NoRoot`] when the field's two-adicity is below
    /// `log2(2n / leaf)`.
    pub fn for_field<R: RngCore + CryptoRng>(
        n: usize,
        leaf: usize,
        rng: &mut R,
    ) -> Result<Self, NegacyclicError> {
        if !n.is_power_of_two() || !leaf.is_power_of_two() || leaf > n {
            return Err(NegacyclicError::Shape { n, leaf });
        }
        let order = 2 * (n / leaf);
        let root = F::try_two_adic_root_of_unity(order.trailing_zeros(), rng)
            .map_err(|_| NegacyclicError::NoRoot { order })?;
        Self::new(root, n, leaf)
    }
}

/// `a · b` in `F[x]/(x^n + 1)` by schoolbook multiplication, `n²` products: the reference the
/// transform is checked against.
///
/// # Panics
/// If the lengths differ.
pub fn negacyclic_schoolbook<F: FiniteField>(a: &[F], b: &[F]) -> Vec<F> {
    assert_eq!(a.len(), b.len(), "both elements have n coefficients");
    let n = a.len();
    let mut product = vec![F::zero(); n];
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            let term = x * y;
            if i + j < n {
                product[i + j] += term;
            } else {
                product[i + j - n] -= term;
            }
        }
    }
    product
}

/// An element of `F[x]/(x^n + 1)`: its `n` coefficients, constant first, and the transform its
/// products go through.
///
/// ```
/// use std::sync::Arc;
/// use zeebra::{fields::Zp3329, FiniteField, NegacyclicDomain, NegacyclicPolynomial};
///
/// // Leaves of width 2 in a degree-4 ring need a root of order 4: 17 has order 256.
/// let ring = Arc::new(NegacyclicDomain::new(Zp3329::new(17).pow(64), 4, 2).unwrap());
/// let x = NegacyclicPolynomial::new(ring.clone(), [0, 1, 0, 0].map(Zp3329::new).to_vec());
/// let x2 = &x * &x;
/// // x^4 = -1 in F[x]/(x^4 + 1).
/// assert_eq!((&x2 * &x2).coefficients()[0], -Zp3329::new(1));
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct NegacyclicPolynomial<F> {
    ring: Arc<NegacyclicDomain<F>>,
    coefficients: Vec<F>,
}

impl<F: FiniteField> NegacyclicPolynomial<F> {
    /// The element with these coefficients, constant first.
    ///
    /// # Panics
    /// If `coefficients.len()` is not the ring's `n`.
    pub fn new(ring: Arc<NegacyclicDomain<F>>, coefficients: Vec<F>) -> Self {
        assert_eq!(
            coefficients.len(),
            ring.n(),
            "a ring element has n coefficients"
        );
        Self { ring, coefficients }
    }

    /// Zero in `ring`.
    pub fn zero(ring: Arc<NegacyclicDomain<F>>) -> Self {
        let n = ring.n();
        Self::new(ring, vec![F::zero(); n])
    }

    /// The coefficients, constant first.
    pub fn coefficients(&self) -> &[F] {
        &self.coefficients
    }

    /// The ring's transform.
    pub fn ring(&self) -> &Arc<NegacyclicDomain<F>> {
        &self.ring
    }

    fn same_ring(&self, other: &Self) {
        assert!(
            Arc::ptr_eq(&self.ring, &other.ring) || self.ring == other.ring,
            "both elements must be in the same ring"
        );
    }

    fn zip_with(&self, other: &Self, f: impl Fn(F, F) -> F) -> Self {
        self.same_ring(other);
        let coefficients = self
            .coefficients
            .iter()
            .zip(&other.coefficients)
            .map(|(&a, &b)| f(a, b))
            .collect();
        Self {
            ring: self.ring.clone(),
            coefficients,
        }
    }
}

impl<F: FiniteField> Add for &NegacyclicPolynomial<F> {
    type Output = NegacyclicPolynomial<F>;
    fn add(self, other: Self) -> NegacyclicPolynomial<F> {
        self.zip_with(other, |a, b| a + b)
    }
}

impl<F: FiniteField> Sub for &NegacyclicPolynomial<F> {
    type Output = NegacyclicPolynomial<F>;
    fn sub(self, other: Self) -> NegacyclicPolynomial<F> {
        self.zip_with(other, |a, b| a - b)
    }
}

impl<F: FiniteField> Neg for &NegacyclicPolynomial<F> {
    type Output = NegacyclicPolynomial<F>;
    fn neg(self) -> NegacyclicPolynomial<F> {
        NegacyclicPolynomial {
            ring: self.ring.clone(),
            coefficients: self.coefficients.iter().map(|&a| -a).collect(),
        }
    }
}

impl<F: FiniteField> Mul for &NegacyclicPolynomial<F> {
    type Output = NegacyclicPolynomial<F>;
    /// The product through the ring's transform.
    ///
    /// # Panics
    /// If the elements are in different rings.
    fn mul(self, other: Self) -> NegacyclicPolynomial<F> {
        self.same_ring(other);
        NegacyclicPolynomial {
            ring: self.ring.clone(),
            coefficients: self.ring.multiply(&self.coefficients, &other.coefficients),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{Zp12289, Zp3329, Zp8380417};
    use crate::{One, Zero};
    use rand::{rngs::StdRng, SeedableRng};

    fn random<F: FiniteField>(n: usize, rng: &mut StdRng) -> Vec<F> {
        (0..n).map(|_| F::new(rng.next_u64())).collect()
    }

    fn agrees_with_schoolbook<F: FiniteField>(domain: &NegacyclicDomain<F>, rng: &mut StdRng) {
        let n = domain.n();
        for _ in 0..4 {
            let (a, b) = (random::<F>(n, rng), random::<F>(n, rng));
            assert_eq!(
                domain.multiply(&a, &b),
                negacyclic_schoolbook(&a, &b),
                "n = {n}, leaf = {}",
                domain.leaf()
            );
            let mut round = a.clone();
            domain.forward(&mut round);
            domain.inverse(&mut round);
            assert_eq!(round, a, "n = {n}, leaf = {}", domain.leaf());
        }
    }

    // Each leaf is the residue modulo its x^leaf - γ_i: the transform is the CRT map.
    #[test]
    fn test_leaves_are_residues_modulo_their_factors() {
        let mut rng = StdRng::seed_from_u64(1372);
        for (n, leaf) in [(8, 1), (8, 2), (16, 4), (256, 2)] {
            let domain = NegacyclicDomain::new(
                Zp3329::new(17).pow((256 / (2 * (n / leaf))) as u128),
                n,
                leaf,
            )
            .unwrap();
            let a = random::<Zp3329>(n, &mut rng);
            let mut leaves = a.clone();
            domain.forward(&mut leaves);
            for (i, &gamma) in domain.gammas().iter().enumerate() {
                // Reduce a modulo x^leaf - γ: x^leaf ≡ γ.
                let mut residue = vec![Zp3329::zero(); leaf];
                let mut weight = Zp3329::one();
                for chunk in a.chunks(leaf) {
                    for (r, &c) in residue.iter_mut().zip(chunk) {
                        *r += c * weight;
                    }
                    weight *= gamma;
                }
                assert_eq!(
                    &leaves[i * leaf..(i + 1) * leaf],
                    residue,
                    "n {n} leaf {leaf}"
                );
                assert_eq!(gamma.pow((n / leaf) as u128), -Zp3329::one());
            }
        }
    }

    #[test]
    fn test_products_agree_with_schoolbook_for_the_standard_moduli() {
        let mut rng = StdRng::seed_from_u64(1372);
        // ML-KEM: no 512th root, so the transform stops at quadratics.
        agrees_with_schoolbook(
            &NegacyclicDomain::new(Zp3329::new(17), 256, 2).unwrap(),
            &mut rng,
        );
        // ML-DSA: complete.
        agrees_with_schoolbook(
            &NegacyclicDomain::new(Zp8380417::new(1753), 256, 1).unwrap(),
            &mut rng,
        );
        // Falcon: complete at 512 and 1024.
        for n in [512, 1024] {
            let domain = NegacyclicDomain::<Zp12289>::for_field(n, 1, &mut rng).unwrap();
            agrees_with_schoolbook(&domain, &mut rng);
        }
        for (n, leaf) in [(1, 1), (2, 1), (2, 2), (4, 4), (32, 8)] {
            let domain = NegacyclicDomain::<Zp3329>::for_field(n, leaf, &mut rng).unwrap();
            agrees_with_schoolbook(&domain, &mut rng);
        }
    }

    // FIPS 203 Appendix A: ζ^{BitRev7(k)} modulo 3329 for ζ = 17, the first sixteen.
    #[test]
    fn test_ml_kem_zetas_are_fips_203s() {
        let domain = NegacyclicDomain::new(Zp3329::new(17), 256, 2).unwrap();
        let published = [
            1, 1729, 2580, 3289, 2642, 630, 1897, 848, 1062, 1919, 193, 797, 2786, 3260, 569, 1746,
        ];
        assert_eq!(domain.zetas().len(), 128);
        assert_eq!(&domain.zetas()[..16], &published.map(Zp3329::new));
    }

    #[test]
    fn test_roots_and_shapes_are_checked() {
        let mut rng = StdRng::seed_from_u64(1372);
        assert_eq!(
            NegacyclicDomain::<Zp3329>::for_field(256, 1, &mut rng),
            Err(NegacyclicError::NoRoot { order: 512 })
        );
        assert_eq!(
            NegacyclicDomain::new(Zp3329::new(17).pow(2), 256, 2),
            Err(NegacyclicError::NotPrimitive { order: 256 })
        );
        for (n, leaf) in [(12, 1), (8, 3), (4, 8), (0, 1)] {
            assert_eq!(
                NegacyclicDomain::new(Zp3329::new(17), n, leaf),
                Err(NegacyclicError::Shape { n, leaf })
            );
        }
    }

    #[test]
    fn test_ring_elements_add_subtract_and_multiply() {
        let mut rng = StdRng::seed_from_u64(1372);
        let ring = Arc::new(NegacyclicDomain::new(Zp8380417::new(1753), 256, 1).unwrap());
        let element = |rng: &mut StdRng| NegacyclicPolynomial::new(ring.clone(), random(256, rng));
        let (a, b, c) = (element(&mut rng), element(&mut rng), element(&mut rng));
        assert_eq!(&(&a + &b) * &c, &(&a * &c) + &(&b * &c));
        assert_eq!(&(&a - &b) + &b, a);
        assert_eq!(&a + &(-&a), NegacyclicPolynomial::zero(ring.clone()));
        assert_eq!(
            (&a * &b).coefficients(),
            negacyclic_schoolbook(a.coefficients(), b.coefficients())
        );
    }
}
