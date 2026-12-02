//! A Finite Field (I)FFT domain.
//!
//! The Fast Fourier Transform is a "divide-and-conquer" algorithm that decomposes a Fourier transform
//! of size n = n_1 * n_2 into smaller Fourier transforms of size n_1 and n_2. These can also be
//! decomposed recursively if n_1 and n_2 are composite, and the FFT is fastest when the size
//! n is the product of small prime factors.
//!
//! A power-of-two size takes the radix-2 kernel; any other size is decomposed by
//! [`prime_factor`](super::prime_factor). A domain of any size is therefore constructible, and
//! what it costs to transform over is a property of the size's factorization rather than a
//! precondition on building it.

use crate::{
    fft::{evens_and_odds, prime_factor::distinct_prime_factors as prime_factors},
    fields::batch_inverse,
    powers_of, FiniteField,
};
use std::{
    fmt::{Display, Formatter},
    ops::Index,
};

/// Why an element does not generate an FFT domain of the requested size.
///
/// Facts about the field and the requested size rather than programmer errors, so
/// [`FFTDomain::try_from_generator`] returns them instead of aborting.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DomainError {
    /// A domain of no points, which no transform is defined over.
    SizeZero,

    /// `g^size != 1`, so the powers of `g` do not close up after `size` of them.
    NotAnNthRoot { size: usize },

    /// `g^size = 1` but the order of `g` is a proper divisor of `size`, so its powers repeat.
    NotPrimitive { size: usize },
}

impl Display for DomainError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::SizeZero => {
                write!(f, "an FFT domain must have at least one point")
            }
            Self::NotAnNthRoot { size } => {
                write!(f, "the generator is not a {size}-th root of unity")
            }
            Self::NotPrimitive { size } => write!(
                f,
                "the generator's order is a proper divisor of {size}, so its powers repeat"
            ),
        }
    }
}

impl std::error::Error for DomainError {}

/// An (I)FFT domain.
///
/// Optionally carries the convolution domain Bluestein's algorithm needs, which is what lets
/// [`evaluate`](super::evaluate) reach the quasi-linear route at a prime size without a
/// `KnownOrder` bound of its own — see [`Self::with_bluestein_domain`].
#[derive(Clone, Debug)]
pub struct FFTDomain<F: FiniteField> {
    /// Powers of the generator: 1, g, g^2, ...
    powers: Vec<F>,

    /// Whether `powers` is known to be `1, g, ..., g^{n-1}` for a primitive `n`-th root `g`.
    ///
    /// Recorded by the constructors that know it, never inferred: `new` takes a vector unchecked
    /// and does not claim it, and the odd half from `split` is not one. A power sequence's inverse
    /// is the same table reversed, `g^{-i} = g^{n-i}`, which is what lets `inverse` and
    /// `interpolate` skip the batch inversion (#1465).
    power_sequence: bool,

    /// The convolution domain for Bluestein, when one has been prepared.
    ///
    /// `Box` rather than inline because the type is recursive, and the inner domain never carries
    /// one of its own: it is a power of two, so the radix-2 kernel handles it and Bluestein is
    /// never reached from inside it.
    bluestein: Option<Box<FFTDomain<F>>>,
}

/// Two domains are equal when their points are, whatever either has cached or knows.
///
/// Hand-written rather than derived, and that is the point: `bluestein` is a *prepared
/// capability*, and `power_sequence` a recorded fact about the points, not part of the
/// mathematical object. A derived `PartialEq` would make a domain
/// stop being equal to itself after preparation, which would silently change the meaning of every
/// existing assertion over domains.
impl<F: FiniteField> PartialEq for FFTDomain<F> {
    fn eq(&self, other: &Self) -> bool {
        self.powers == other.powers
    }
}

impl<F: FiniteField> Eq for FFTDomain<F> {}

impl<F: FiniteField> FFTDomain<F> {
    /// An FFT domain.
    ///
    /// Any size: a transform whose size is not a power of two goes through the prime-factor
    /// decomposition rather than the radix-2 kernel. See `prime_factor`.
    ///
    /// The vector is not checked, so the domain does not claim to be a power sequence
    /// ([`Self::is_power_sequence`] is false) and its [`Self::inverse`] takes the batch-inversion
    /// route. [`Self::try_from_generator`] builds the same points with the claim.
    ///
    /// # Arguments
    /// * `powers` - Powers of the generator `g` : 1, g, g^2, ...
    pub fn new(powers: Vec<F>) -> Self {
        assert!(
            !powers.is_empty(),
            "an FFT domain must have at least one point"
        );
        Self {
            powers,
            power_sequence: false,
            bluestein: None,
        }
    }

    /// An FFT domain of `size` points, the powers of a primitive `size`-th root of unity.
    ///
    /// Whether a given element has the requested order is a fact about the field, so the three
    /// ways this can fail are [`DomainError`] values rather than panics.
    ///
    /// The order has to be *exactly* `size`: an element merely satisfying `g^n = 1` whose order
    /// is a proper divisor of n produces a point sequence that repeats, and a transform over
    /// repeated points is not invertible.
    ///
    /// # Arguments
    /// * `generator` - A primitive `size`-th root of unity.
    /// * `size` - The number of elements `n` in the domain.
    pub fn try_from_generator(generator: F, size: usize) -> Result<Self, DomainError> {
        if size == 0 {
            return Err(DomainError::SizeZero);
        }
        if generator.pow(size as u128) != F::one() {
            return Err(DomainError::NotAnNthRoot { size });
        }
        // The order is exactly `size` iff `g^(size/p) != 1` for every prime `p | size`. For a
        // power of two that is the single check `g^(size/2) != 1`; for a general size it is one
        // check per distinct prime factor, which is why the factorization is needed at all. The
        // size-one domain is the powers of one and has no prime factors to check.
        for p in prime_factors(size) {
            if generator.pow((size / p) as u128) == F::one() {
                return Err(DomainError::NotPrimitive { size });
            }
        }

        Ok(Self {
            powers: powers_of(&generator, size),
            power_sequence: true,
            bluestein: None,
        })
    }

    /// An FFT domain of `size` points, panicking if `generator` does not generate one.
    ///
    /// A convenience over [`Self::try_from_generator`].
    ///
    /// # Panics
    /// Panics with the [`DomainError`] the fallible form returns.
    pub fn from_generator(generator: F, size: usize) -> Self {
        Self::try_from_generator(generator, size).unwrap_or_else(|e| panic!("{e}"))
    }

    /// Generator `g` of the domain.
    pub fn generator(&self) -> &F {
        &self.powers[1]
    }

    /// Number of elements in the domain.
    pub fn size(&self) -> usize {
        self.powers.len()
    }

    /// Powers of the generator: 1, g, g^2, ...
    pub fn powers(&self) -> &[F] {
        &self.powers
    }

    /// Split the domain into even and odd powers of the generator.
    ///
    /// # Panics
    /// Panics on an odd size, where the two halves would not be the same length. This is the
    /// radix-2 decomposition; an odd factor is handled by
    /// `prime_factor` instead.
    pub fn split(&self) -> (FFTDomain<F>, FFTDomain<F>) {
        assert!(
            self.size().is_multiple_of(2),
            "a domain of odd size {} does not split in two",
            self.size()
        );
        let (evens, odds) = evens_and_odds(self.powers());
        // The even powers of a power sequence are the powers of `g^2`, which has order exactly
        // `n / 2`; the odd powers start at `g`, not at one.
        let mut evens = FFTDomain::new(evens);
        evens.power_sequence = self.power_sequence;
        (evens, FFTDomain::new(odds))
    }

    /// Whether this domain is known to be `1, g, ..., g^{n-1}` for a primitive `n`-th root `g`.
    ///
    /// True for a domain from [`Self::try_from_generator`], the even half of such a domain's
    /// [`Self::split`], and the [`Self::inverse`] of any of these. False for [`Self::new`], which
    /// does not check its vector, and for the odd half of a split. It decides the route
    /// [`Self::inverse`] and [`crate::interpolate`] take, never the result.
    pub fn is_power_sequence(&self) -> bool {
        self.power_sequence
    }

    /// Inverse powers 1, g^{-1}, g^{-2}, ...
    ///
    /// For a power sequence, the same table reversed after its first entry: `g^{-i} = g^{n-i}`,
    /// one `n`-element copy and no field arithmetic (#1465). Otherwise one inversion for the whole
    /// domain rather than one per element, by Montgomery's trick — see [`batch_inverse`]. Every
    /// power of a root of unity is a unit, so no element is skipped.
    ///
    /// Not `from_generator(self.generator().inverse(), self.size())`, which is what this used to
    /// hold as commented-out code. A domain is not required to be a power sequence starting at
    /// one: [`Self::split`] produces the odd powers `g, g^3, g^5, ...`, whose `generator()` is
    /// `g^3` and whose inverses are *not* the powers of `g^-3`. That form would also panic on such
    /// a domain, since `(g^3)^(n/2)` is `-1` rather than one.
    pub fn inverse(&self) -> FFTDomain<F> {
        if !self.power_sequence {
            return FFTDomain::new(batch_inverse(self.powers()));
        }
        let n = self.size();
        let powers = (0..n).map(|i| self.powers[(n - i) % n]).collect();
        FFTDomain {
            powers,
            power_sequence: true,
            bluestein: None,
        }
    }

    /// Returns an iterator over the elements of this domain.
    pub fn iter(&self) -> impl Iterator<Item = &F> {
        self.powers.iter()
    }

    /// The prepared convolution domain, if this domain carries one.
    ///
    /// `None` is the ordinary case and means the transform takes its quadratic fallback at any
    /// prime-power factor. It is deliberately not an error: a field that is not
    /// [`KnownOrder`](crate::KnownOrder) cannot have one, and Mersenne-31 — two-adicity 1 — cannot
    /// host one at any size above two however the bound is written.
    pub fn bluestein_domain(&self) -> Option<&FFTDomain<F>> {
        self.bluestein.as_deref()
    }

    /// This domain with a convolution domain attached, taking it from another domain.
    ///
    /// For callers that already hold a suitable one and want to avoid building a second. The
    /// contract [`bluestein_transform`](super::bluestein_transform) states is checked there, not
    /// here: a convolution domain merely has to be a power of two at least
    /// `bluestein_convolution_length(m)` for every prime-power factor `m` this domain decomposes
    /// to, and *larger is fine*, which is what makes one cached domain serve every factor.
    pub fn with_bluestein_domain(mut self, convolution: FFTDomain<F>) -> Self {
        self.bluestein = Some(Box::new(convolution));
        self
    }
}

impl<F: FiniteField> Index<usize> for FFTDomain<F> {
    type Output = F;

    fn index(&self, index: usize) -> &Self::Output {
        &self.powers[index]
    }
}

impl<F: FiniteField> Display for FFTDomain<F> {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "FFTDomain(generator: {}, size: {})",
            self.powers[1],
            self.powers.len()
        )
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        fields::PrimeFieldElement64,
        identities::{One, Zero},
        powers_of, DomainError, FFTDomain, FiniteField, KnownOrder,
    };
    use rand::{prelude::StdRng, SeedableRng};

    #[test]
    // Should create an FFT domain as the powers of the given nth root of unity.
    fn test_from_generator() {
        type F = PrimeFieldElement64<65537>; // Proth prime, 2^16 + 1
        let mut rng = StdRng::seed_from_u64(3889);
        let n: usize = 32;
        let generator = F::root_of_unity(n as u64, &mut rng);
        let domain: FFTDomain<F> = FFTDomain::from_generator(generator, n);
        assert_eq!(*domain.generator(), generator);
        assert_eq!(domain.size(), n);
        for (i, w_i) in domain.powers.iter().enumerate() {
            assert_eq!(*w_i, generator.pow(i as u128));
        }
    }

    #[test]
    #[should_panic]
    // Should fail if the generator is not an nth root of unity.
    fn test_generator_must_be_nth_root_of_unity() {
        type Zp = PrimeFieldElement64<541>; // // 540 = 2^2 × 3^3 × 5
        let g = Zp::new(13); // Not a primitive root.
        assert_ne!(g.pow(540), Zp::one());
        let _domain = FFTDomain::from_generator(g, 540);
    }

    /// A size the field cannot supply a root for fails on the root, not on the size.
    ///
    /// Three does not divide 65536, so this field has no element of order three. Since #125 the
    /// size itself is no longer a reason to refuse — the prime-factor decomposition handles a
    /// size that is not a power of two — so what is refused here is the generator: one satisfies
    /// `1^3 = 1` but has order one, a proper divisor of three.
    #[test]
    fn test_a_size_the_field_has_no_root_for_is_an_error() {
        type F = PrimeFieldElement64<65537>;
        assert_eq!(
            FFTDomain::try_from_generator(F::one(), 3),
            Err(DomainError::NotPrimitive { size: 3 })
        );
    }

    /// A size of zero is refused: there is no transform over no points.
    #[test]
    fn test_a_size_of_zero_is_an_error() {
        type F = PrimeFieldElement64<65537>;
        assert_eq!(
            FFTDomain::try_from_generator(F::one(), 0),
            Err(DomainError::SizeZero)
        );
    }

    /// A domain of a size that is not a power of two is built, since #125, from a root of that
    /// exact order.
    #[test]
    fn test_a_domain_of_a_size_that_is_not_a_power_of_two() {
        // 65520 = 2^4 * 3^2 * 5 * 7 * 13, so this field has a primitive 12th root of unity.
        type F = PrimeFieldElement64<65521>;
        let mut rng = StdRng::seed_from_u64(125);
        let g = F::root_of_unity(12, &mut rng);
        let domain = FFTDomain::try_from_generator(g, 12).expect("a primitive 12th root");
        assert_eq!(domain.size(), 12);
        for (i, w_i) in domain.powers().iter().enumerate() {
            assert_eq!(*w_i, g.pow(i as u128));
        }
    }

    /// A root whose order is a proper divisor is still refused at a size that is not a power of
    /// two, which needs one check per distinct prime factor rather than the single `g^(n/2)` one.
    #[test]
    fn test_a_non_primitive_root_is_refused_at_a_composite_size() {
        type F = PrimeFieldElement64<65521>;
        let mut rng = StdRng::seed_from_u64(7);
        let g = F::root_of_unity(12, &mut rng);
        // Order 6 and order 4: each is caught by a different prime's check, and `g^(12/2) != 1`
        // holds for the first of them, so the power-of-two test alone would have let it through.
        for divisor in [2u128, 3] {
            let not_primitive = g.pow(divisor);
            assert!(not_primitive.pow(12).is_one());
            assert_eq!(
                FFTDomain::try_from_generator(not_primitive, 12),
                Err(DomainError::NotPrimitive { size: 12 }),
                "g^{divisor} has order {}",
                12 / divisor
            );
        }
    }

    /// A generator that is not an nth root of unity is an error value rather than a panic.
    #[test]
    fn test_a_generator_that_is_not_an_nth_root_is_an_error() {
        type F = PrimeFieldElement64<65537>;
        // 2 has order 32 in this field, so it is not a 16th root of unity.
        let g = F::new(2);
        assert!(!g.pow(16).is_one());
        assert_eq!(
            FFTDomain::try_from_generator(g, 16),
            Err(DomainError::NotAnNthRoot { size: 16 })
        );
    }

    /// A primitive nth root of the requested order is accepted.
    #[test]
    fn test_a_primitive_root_builds_a_domain() {
        type F = PrimeFieldElement64<65537>;
        let mut rng = StdRng::seed_from_u64(7);
        let n = 16;
        let g = F::root_of_unity(n as u64, &mut rng);
        let domain = FFTDomain::try_from_generator(g, n).expect("a primitive 16th root");
        assert_eq!(domain.size(), n);
    }

    /// An nth root of unity whose order is a proper divisor of n is refused, not silently used.
    ///
    /// `g^8` satisfies `x^16 = 1` but has order 2, so its powers repeat and the domain would hold
    /// two distinct points under sixteen indices — which is the failure the old `pow(size) == 1`
    /// assertion let through.
    #[test]
    fn test_a_root_of_too_small_an_order_is_refused() {
        type F = PrimeFieldElement64<65537>;
        let mut rng = StdRng::seed_from_u64(11);
        let g = F::root_of_unity(16, &mut rng);
        let not_primitive = g.pow(8);
        assert!(not_primitive.pow(16).is_one());
        assert_eq!(
            FFTDomain::try_from_generator(not_primitive, 16),
            Err(DomainError::NotPrimitive { size: 16 })
        );
    }

    /// The one-element domain is the powers of 1, which is a primitive first root of unity.
    #[test]
    fn test_the_one_element_domain_is_accepted() {
        type F = PrimeFieldElement64<65537>;
        let domain = FFTDomain::try_from_generator(F::one(), 1).expect("1 is a first root");
        assert_eq!(domain.size(), 1);
    }

    #[test]
    // Should compute the inverse powers 1, g^{-1}, g^{-2}, .... of the generator g.
    fn test_inverse() {
        type F = PrimeFieldElement64<65537>; // Proth prime, 2^16 + 1
        let mut rng = StdRng::seed_from_u64(3889);
        let n: usize = 32;
        let g = F::root_of_unity(n as u64, &mut rng);
        let domain: FFTDomain<F> = FFTDomain::from_generator(g, n);
        let inverse = domain.inverse();
        let expected_powers = powers_of(&g.inverse(), n);
        assert_eq!(inverse.powers, expected_powers);
    }

    /// A split domain inverts elementwise, though it is not a power sequence starting at one.
    ///
    /// The case that rules out `from_generator(generator().inverse(), size())`: the odd powers
    /// `g, g^3, g^5, ...` have `generator() == g^3`, whose powers are a different set, and
    /// `from_generator` would reject `g^3` outright because `(g^3)^(n/2) = -1`.
    #[test]
    fn test_inverse_of_a_split_domain() {
        type F = PrimeFieldElement64<65537>;
        let mut rng = StdRng::seed_from_u64(104729);
        let n: usize = 32;
        let g = F::root_of_unity(n as u64, &mut rng);
        let domain: FFTDomain<F> = FFTDomain::from_generator(g, n);
        let (evens, odds) = domain.split();

        for part in [&evens, &odds] {
            let inverted = part.inverse();
            assert_eq!(inverted.size(), part.size());
            for (w_i, inverse) in part.iter().zip(inverted.iter()) {
                assert_eq!(*inverse, w_i.inverse(), "domain element {w_i}");
                assert!((*w_i * *inverse).is_one());
            }
        }

        // The odd part really is not a power sequence from one, so the cheaper form is unavailable.
        assert_ne!(odds[0], F::one());
        assert_eq!(odds.generator().pow((n / 2) as u128), F::zero() - F::one());
    }

    /// A domain records whether it is a power sequence from one, and does not infer it.
    ///
    /// `try_from_generator` and the even half of a split power sequence know it; the odd half is
    /// not one, and `new` takes a vector it has not checked, so it does not claim one (#1465).
    #[test]
    fn test_a_domain_knows_whether_it_is_a_power_sequence() {
        type F = PrimeFieldElement64<65537>;
        let mut rng = StdRng::seed_from_u64(1465);
        let n: usize = 32;
        let g = F::root_of_unity(n as u64, &mut rng);
        let domain = FFTDomain::from_generator(g, n);
        assert!(domain.is_power_sequence());

        let (evens, odds) = domain.split();
        assert!(evens.is_power_sequence());
        assert!(!odds.is_power_sequence());

        // The same points, unchecked: equal as a domain, but no claim about its kind.
        let unchecked = FFTDomain::new(powers_of(&g, n));
        assert_eq!(unchecked, domain);
        assert!(!unchecked.is_power_sequence());

        assert!(domain.inverse().is_power_sequence());
        assert!(!odds.inverse().is_power_sequence());
        assert!(!unchecked.inverse().is_power_sequence());
    }

    /// The reversed-table inverse of a power sequence agrees with batch inversion element for
    /// element, at every power-of-two size to 2^12 and at sizes that are not powers of two.
    #[test]
    fn test_the_reversed_inverse_agrees_with_batch_inversion() {
        use crate::fields::batch_inverse;
        type F = PrimeFieldElement64<65521>; // 65520 = 2^4 * 3^2 * 5 * 7 * 13
        type G = PrimeFieldElement64<18_446_744_069_414_584_321>; // Goldilocks
        let mut rng = StdRng::seed_from_u64(0x1465);
        for n in [1u64, 2, 3, 12, 16, 45, 2520] {
            let domain = FFTDomain::from_generator(F::root_of_unity(n, &mut rng), n as usize);
            assert_eq!(
                domain.inverse().powers(),
                batch_inverse(domain.powers()),
                "n = {n}"
            );
        }
        for log_n in 0..=12u32 {
            let n = 1usize << log_n;
            let domain = FFTDomain::from_generator(G::two_adic_root_of_unity(log_n, &mut rng), n);
            assert_eq!(
                domain.inverse().powers(),
                batch_inverse(domain.powers()),
                "n = {n}"
            );
        }
    }

    #[test]
    // Should split the domain into even and odd powers of the generator.
    fn test_split() {
        type F = PrimeFieldElement64<65537>; // Proth prime, 2^16 + 1
        let mut rng = StdRng::seed_from_u64(3889);
        let n: usize = 32;
        let g = F::root_of_unity(n as u64, &mut rng);
        let domain: FFTDomain<F> = FFTDomain::from_generator(g, n);
        let (evens, odds) = domain.split();
        assert_eq!(evens.size(), n / 2);
        assert_eq!(odds.size(), n / 2);
        for (i, w_i) in evens.iter().enumerate() {
            assert_eq!(*w_i, g.pow((2 * i) as u128));
        }
        for (i, w_i) in odds.iter().enumerate() {
            assert_eq!(*w_i, g.pow((2 * i + 1) as u128));
        }
    }
}
