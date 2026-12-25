//! BCH codes over a prime field, with their roots in an extension the caller names (#2359).
//!
//! A BCH code of length `n` over `GF(p)` with designed distance `δ` and offset `b` is the cyclic
//! code of the polynomials that vanish at `β^b, β^(b+1), ..., β^(b+δ-2)`, for `β` a primitive
//! `n`-th root of unity in an extension `GF(p^m)`. Its generator polynomial is the product of the
//! distinct minimal polynomials of those roots ([`minimal_polynomial`]), and the BCH bound says
//! its minimum distance is at least `δ`.
//!
//! # Which fields are served
//!
//! The crate has no field extension chosen at run time, so the two fields are two type
//! parameters and the caller names both: `BchCode<F, E>` has its symbols in the prime field `F`
//! and its roots in `E`, any field of the same characteristic that holds a primitive `n`-th root
//! of unity, which the caller also supplies. A binary code of length 15 is
//! `BchCode::<Zp2, Gf16>`, one of length 255 is `BchCode::<Zp2, Gf256>`, and `E = F` gives the
//! codes of length dividing `p - 1`, which are Reed–Solomon codes. A symbol field that is not a
//! prime field, a pair of different characteristics and a length with no root in `E` are typed
//! errors.
//!
//! # Decoding
//!
//! [`BchCode::decode`] corrects up to `t = (δ - 1) / 2` errors. The syndromes `S_j = r(β^(b+j))`
//! of a word with errors `e_i` at positions `i` are `sum_i e_i X_i^b X_i^j` with `X_i = β^i`, a
//! linear recurrence whose minimal polynomial ([`berlekamp_massey`]) has the `X_i` as its roots.
//! The positions are found by evaluating that polynomial at every `β^i`, the values by solving
//! the Vandermonde system the first syndromes give, and the corrected word is checked to be a
//! codeword before it is returned.

use std::{
    collections::HashMap,
    fmt::{Display, Formatter},
};

use crate::{
    berlekamp_massey,
    codes::{Correction, LinearCode, LinearCodeError, MAX_FAMILY_LENGTH},
    fields::{conjugates, minimal_polynomial, prime_subfield_element, PrimeSubfieldError},
    integers::big_uint::BigUInt,
    linalg::{LinearSolution, Matrix, Vector},
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// Why a [`BchCode`] could not be constructed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BchError {
    /// The symbol field `F` is not the prime subfield of the root field `E`.
    Field(PrimeSubfieldError),

    /// The length is zero or past [`MAX_FAMILY_LENGTH`].
    LengthOutOfRange { length: usize, max: usize },

    /// The designed distance is outside `1..=length`.
    DesignedDistanceOutOfRange {
        designed_distance: usize,
        length: usize,
    },

    /// The root given is not a primitive `length`-th root of unity: its multiplicative order is
    /// not the length of the code.
    NotAPrimitiveRoot { length: usize },
}

impl Display for BchError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Field(reason) => write!(
                f,
                "the symbol field is not the prime subfield of the root field: {reason}"
            ),
            Self::LengthOutOfRange { length, max } => {
                write!(f, "a length of {length} is outside 1..={max}")
            }
            Self::DesignedDistanceOutOfRange {
                designed_distance,
                length,
            } => write!(
                f,
                "a designed distance of {designed_distance} is outside 1..={length}"
            ),
            Self::NotAPrimitiveRoot { length } => write!(
                f,
                "the root is not a primitive root of unity of order {length}"
            ),
        }
    }
}

impl std::error::Error for BchError {}

/// A BCH code with symbols in the prime field `F` and roots in the extension `E`.
///
/// ```
/// use zeebra::{
///     codes::BchCode,
///     fields::{Gf16, Zp2},
///     FiniteField,
/// };
///
/// // The binary [15, 7] code of designed distance 5. The class of x generates GF(16)*.
/// let code = BchCode::<Zp2, Gf16>::narrow_sense(15, Gf16::new(2), 5).unwrap();
/// assert_eq!((code.length(), code.dimension(), code.max_errors()), (15, 7, 2));
///
/// let message = [1, 0, 1, 1, 0, 0, 1].map(Zp2::new);
/// let codeword = code.encode(&message).unwrap();
/// let mut received = codeword.clone();
/// received[3] += Zp2::new(1);
/// received[11] += Zp2::new(1);
/// let decoded = code.decode(&received).unwrap();
/// assert_eq!(decoded.message, message);
/// assert_eq!(decoded.error_positions, vec![3, 11]);
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BchCode<F: KnownOrder, E: KnownOrder> {
    code: LinearCode<F>,
    generator_polynomial: UnivariatePolynomial<F>,
    offset: usize,
    designed_distance: usize,
    /// `root^i` for `i` in `0..length`.
    powers: Vec<E>,
}

/// The image in `E` of an element of the prime field `F` of the same characteristic.
fn embed<F: KnownOrder, E: KnownOrder>(c: &F) -> Option<E> {
    if let Some(residue) = c.word_residue() {
        return Some(<E as FiniteField>::new(residue));
    }
    // A prime field wider than a word writes its element as a decimal residue.
    let residue = BigUInt::from_dec_str(&c.to_string()).ok()?;
    let mut image = E::ZERO;
    for limb in residue.as_le_words().iter().rev() {
        for bit in (0..u64::BITS).rev() {
            image = image.double();
            if (limb >> bit) & 1 == 1 {
                image += E::ONE;
            }
        }
    }
    Some(image)
}

impl<F: KnownOrder, E: KnownOrder> BchCode<F, E> {
    /// The BCH code of length `length` whose codewords vanish at `root^offset`,
    /// `root^(offset + 1)`, ..., `root^(offset + designed_distance - 2)`.
    ///
    /// `root` is a primitive `length`-th root of unity in `E`, and it fixes the code: another
    /// root of the same order gives an equivalent code, with the same parameters, that is in
    /// general a different set of words. [`KnownOrder::try_root_of_unity`] finds one;
    /// [`KnownOrder::element_at`] names a particular one.
    ///
    /// A designed distance of 1 imposes no root and gives the whole space.
    ///
    /// # Errors
    /// * [`BchError::Field`] unless `F` is a prime field of `E`'s characteristic.
    /// * [`BchError::LengthOutOfRange`] for a length of zero or past [`MAX_FAMILY_LENGTH`].
    /// * [`BchError::DesignedDistanceOutOfRange`] for a designed distance outside `1..=length`.
    /// * [`BchError::NotAPrimitiveRoot`] if the order of `root` is not `length`.
    pub fn new(
        length: usize,
        root: E,
        offset: usize,
        designed_distance: usize,
    ) -> Result<Self, BchError> {
        // The minimal polynomial of one is x - 1, which exercises the check on the two fields
        // and the carrying of an element of E's prime subfield into F.
        minimal_polynomial::<E, F>(&E::ONE).map_err(BchError::Field)?;
        let minus_one = F::ZERO - F::ONE;
        if embed::<F, E>(&minus_one) != Some(E::ZERO - E::ONE) {
            return Err(BchError::Field(PrimeSubfieldError::NoIntegerRepresentation));
        }
        if length == 0 || length > MAX_FAMILY_LENGTH {
            return Err(BchError::LengthOutOfRange {
                length,
                max: MAX_FAMILY_LENGTH,
            });
        }
        if designed_distance == 0 || designed_distance > length {
            return Err(BchError::DesignedDistanceOutOfRange {
                designed_distance,
                length,
            });
        }

        // The order of the root is read off its powers, which the decoder keeps.
        let mut powers = Vec::with_capacity(length);
        let mut power = E::ONE;
        for _ in 0..length {
            powers.push(power);
            power *= root;
        }
        if !power.is_one() || powers[1..].iter().any(|p| p.is_one()) {
            return Err(BchError::NotAPrimitiveRoot { length });
        }
        let exponent_of: HashMap<E, usize> =
            powers.iter().enumerate().map(|(i, p)| (*p, i)).collect();

        // One minimal polynomial for each conjugacy class among the prescribed roots.
        let offset = offset % length;
        let mut covered = vec![false; length];
        let mut generator_polynomial = UnivariatePolynomial::<F>::one();
        for i in 0..designed_distance - 1 {
            let exponent = (offset + i) % length;
            if covered[exponent] {
                continue;
            }
            let zero = powers[exponent];
            for conjugate in conjugates(&zero) {
                covered[exponent_of[&conjugate]] = true;
            }
            let factor = minimal_polynomial::<E, F>(&zero).map_err(BchError::Field)?;
            generator_polynomial = &generator_polynomial * &factor;
        }

        let code = LinearCode::cyclic(length, &generator_polynomial)
            .expect("a product of distinct minimal polynomials of n-th roots divides x^n - 1");
        Ok(Self {
            code,
            generator_polynomial,
            offset,
            designed_distance,
            powers,
        })
    }

    /// The narrow-sense code: [`Self::new`] with offset 1, whose codewords vanish at `root`,
    /// `root^2`, ..., `root^(designed_distance - 1)`.
    ///
    /// # Errors
    /// As [`Self::new`].
    pub fn narrow_sense(
        length: usize,
        root: E,
        designed_distance: usize,
    ) -> Result<Self, BchError> {
        Self::new(length, root, 1, designed_distance)
    }

    /// The length `n`.
    pub fn length(&self) -> usize {
        self.code.length()
    }

    /// The dimension `k`: `n` less the degree of [`Self::generator_polynomial`].
    pub fn dimension(&self) -> usize {
        self.code.dimension()
    }

    /// The designed distance `δ`. The minimum distance is at least this, and can be more;
    /// [`LinearCode::minimum_distance`] on [`Self::linear_code`] computes it.
    pub fn designed_distance(&self) -> usize {
        self.designed_distance
    }

    /// The number of errors [`Self::decode`] corrects: `t = (δ - 1) / 2`, rounded down.
    pub fn max_errors(&self) -> usize {
        (self.designed_distance - 1) / 2
    }

    /// The offset `b`, reduced modulo the length: the exponent of the first prescribed root.
    pub fn offset(&self) -> usize {
        self.offset
    }

    /// The primitive `n`-th root of unity the code was built on.
    pub fn root(&self) -> E {
        self.powers[1 % self.powers.len()]
    }

    /// The generator polynomial: monic, of degree `n - k`, a divisor of `x^n - 1`.
    pub fn generator_polynomial(&self) -> &UnivariatePolynomial<F> {
        &self.generator_polynomial
    }

    /// The code as a [`LinearCode`]. Row `i` of its generator is `x^i g(x)`, low order first.
    pub fn linear_code(&self) -> &LinearCode<F> {
        &self.code
    }

    /// The codeword `m(x) g(x)` for the message polynomial `m`, coefficients low order first.
    pub fn encode(&self, message: &[F]) -> Result<Vec<F>, LinearCodeError> {
        self.code.encode(message)
    }

    /// Whether a word of length `n` is a codeword.
    pub fn is_codeword(&self, word: &[F]) -> Result<bool, LinearCodeError> {
        self.code.is_codeword(word)
    }

    /// The `δ - 1` syndromes of a word: its values, as a polynomial, at the prescribed roots
    /// `root^(b + j)`. All are zero exactly when the word is a codeword.
    pub fn syndromes(&self, word: &[F]) -> Result<Vec<E>, LinearCodeError> {
        let n = self.length();
        if word.len() != n {
            return Err(LinearCodeError::WrongLength {
                expected: n,
                actual: word.len(),
            });
        }
        let lifted: Vec<E> = word
            .iter()
            .map(|symbol| embed(symbol).expect("the constructor checked the embedding"))
            .collect();
        Ok((0..self.designed_distance - 1)
            .map(|j| {
                let x = self.powers[(self.offset + j) % n];
                lifted.iter().rev().fold(E::ZERO, |sum, c| sum * x + *c)
            })
            .collect())
    }

    /// Correct up to [`Self::max_errors`] symbol errors at unknown positions.
    ///
    /// The correction is checked against the code before it is returned. A word within
    /// `max_errors` of a codeword decodes to that codeword, and no other word decodes at all: a
    /// code whose true distance is above the designed one is still decoded only to the designed
    /// radius.
    ///
    /// # Errors
    /// [`LinearCodeError::Uncorrectable`] for a word farther than `max_errors` from every
    /// codeword, and [`LinearCodeError::WrongLength`].
    pub fn decode(&self, received: &[F]) -> Result<Correction<F>, LinearCodeError> {
        let syndromes = self.syndromes(received)?;
        let n = self.length();
        let mut codeword = received.to_vec();
        let mut error_positions = Vec::new();

        if syndromes.iter().any(|s| !s.is_zero()) {
            // The recurrence of e errors has order e, and 2e <= δ - 1 terms determine it.
            let locator = UnivariatePolynomial::new(&berlekamp_massey(&syndromes));
            let errors = locator.degree() as usize;
            if errors == 0 || errors > self.max_errors() {
                return Err(LinearCodeError::Uncorrectable);
            }
            error_positions = (0..n)
                .filter(|&i| locator.eval(&self.powers[i]).is_zero())
                .collect();
            if error_positions.len() != errors {
                return Err(LinearCodeError::Uncorrectable);
            }

            // S_j = sum_l e_l X_l^(b + j): a Vandermonde system in the error values, with
            // distinct nonzero X_l.
            let mut system = Matrix::zero(errors, errors);
            for (l, &position) in error_positions.iter().enumerate() {
                let x = self.powers[position];
                let mut entry = self.powers[(position * self.offset) % n];
                for j in 0..errors {
                    system[[j, l]] = entry;
                    entry *= x;
                }
            }
            let solution = system
                .solve(&Vector::new(&syndromes[..errors]))
                .expect("the system and its right-hand side have as many rows");
            let LinearSolution::Unique(values) = solution else {
                return Err(LinearCodeError::Uncorrectable);
            };
            for (&position, value) in error_positions.iter().zip(values.elements()) {
                // An error value outside the symbol field is not an error pattern.
                match prime_subfield_element::<E, F>(value) {
                    Ok(value) if !value.is_zero() => codeword[position] -= value,
                    _ => return Err(LinearCodeError::Uncorrectable),
                }
            }
        }

        // With zero syndromes this is a division by a divisor; otherwise it is the check that
        // makes the correction more than a candidate.
        let (quotient, remainder) =
            UnivariatePolynomial::new(&codeword).div_with_remainder(&self.generator_polynomial);
        if !remainder.is_zero() {
            return Err(LinearCodeError::Uncorrectable);
        }
        let mut message = quotient.coefficients().to_vec();
        message.resize(self.dimension(), F::ZERO);
        Ok(Correction {
            codeword,
            message,
            error_positions,
        })
    }
}

#[cfg(test)]
mod tests {
    use rand::{prelude::StdRng, SeedableRng};

    use super::*;
    use crate::fields::{Gf16, Gf256, Zp2, Zp7};

    fn polynomial<F: FiniteField>(coefficients: &[u64]) -> UnivariatePolynomial<F> {
        let coefficients: Vec<F> = coefficients.iter().map(|&c| F::new(c)).collect();
        UnivariatePolynomial::new(&coefficients)
    }

    /// Every word of `F^length`, by counting in base `q`.
    fn all_words<F: KnownOrder>(length: usize) -> Vec<Vec<F>> {
        let q = F::order_u128().unwrap();
        let mut words = vec![Vec::new()];
        for _ in 0..length {
            words = words
                .into_iter()
                .flat_map(|word: Vec<F>| {
                    (0..q).map(move |i| {
                        let mut longer = word.clone();
                        longer.push(F::element_at(i).unwrap());
                        longer
                    })
                })
                .collect();
        }
        words
    }

    /// Every error pattern of exactly `weight` nonzero symbols in a word of length `n`.
    fn error_patterns<F: KnownOrder>(n: usize, weight: usize) -> Vec<Vec<F>> {
        let q = F::order_u128().unwrap();
        let mut patterns = vec![(vec![F::ZERO; n], 0)];
        for _ in 0..weight {
            patterns = patterns
                .into_iter()
                .flat_map(|(pattern, from): (Vec<F>, usize)| {
                    (from..n).flat_map(move |position| {
                        let pattern = pattern.clone();
                        (1..q).map(move |i| {
                            let mut heavier = pattern.clone();
                            heavier[position] = F::element_at(i).unwrap();
                            (heavier, position + 1)
                        })
                    })
                })
                .collect();
        }
        patterns.into_iter().map(|(pattern, _)| pattern).collect()
    }

    fn add<F: FiniteField>(a: &[F], b: &[F]) -> Vec<F> {
        a.iter().zip(b).map(|(x, y)| *x + *y).collect()
    }

    fn support<F: FiniteField>(word: &[F]) -> Vec<usize> {
        (0..word.len()).filter(|&i| !word[i].is_zero()).collect()
    }

    /// Every pattern of up to `max_errors` errors on each given codeword is corrected, and a
    /// pattern of one more never decodes to anything but a codeword within the radius.
    fn check_decoding<F: KnownOrder, E: KnownOrder>(code: &BchCode<F, E>, messages: &[Vec<F>]) {
        let (n, t) = (code.length(), code.max_errors());
        for message in messages {
            let codeword = code.encode(message).unwrap();
            assert!(code.is_codeword(&codeword).unwrap());
            assert!(code
                .syndromes(&codeword)
                .unwrap()
                .iter()
                .all(|s| s.is_zero()));
            for weight in 0..=t {
                for error in error_patterns::<F>(n, weight) {
                    let decoded = code.decode(&add(&codeword, &error)).unwrap();
                    assert_eq!(decoded.codeword, codeword);
                    assert_eq!(&decoded.message, message);
                    assert_eq!(decoded.error_positions, support(&error));
                }
            }
        }

        let codeword = code.encode(&messages[messages.len() - 1]).unwrap();
        let (mut refused, mut elsewhere) = (0, 0);
        for error in error_patterns::<F>(n, t + 1) {
            let received = add(&codeword, &error);
            match code.decode(&received) {
                Err(reason) => {
                    assert_eq!(reason, LinearCodeError::Uncorrectable);
                    refused += 1;
                }
                Ok(decoded) => {
                    // Another codeword, which really is within the radius of the received word.
                    assert_ne!(decoded.codeword, codeword);
                    assert!(code.is_codeword(&decoded.codeword).unwrap());
                    let moved: Vec<usize> = (0..n)
                        .filter(|&i| decoded.codeword[i] != received[i])
                        .collect();
                    assert!(moved.len() <= t);
                    assert_eq!(decoded.error_positions, moved);
                    assert_eq!(code.encode(&decoded.message).unwrap(), decoded.codeword);
                    elsewhere += 1;
                }
            }
        }
        assert!(refused + elsewhere > 0);
    }

    #[test]
    fn test_the_binary_codes_of_length_15_have_their_known_generators() {
        // The class of x is primitive in GF(16) = GF(2)[x] / (x^4 + x + 1), so its minimal
        // polynomial is the modulus.
        let root = Gf16::new(2);
        let table: [(usize, usize, &[u64]); 4] = [
            (1, 15, &[1]),
            (3, 11, &[1, 1, 0, 0, 1]),
            (5, 7, &[1, 0, 0, 0, 1, 0, 1, 1, 1]),
            (7, 5, &[1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1]),
        ];
        for (designed, dimension, generator) in table {
            let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, designed).unwrap();
            assert_eq!((code.length(), code.dimension()), (15, dimension));
            assert_eq!(code.generator_polynomial(), &polynomial(generator));
            assert_eq!((code.designed_distance(), code.offset()), (designed, 1));
            assert_eq!(code.max_errors(), (designed - 1) / 2);
            assert_eq!(code.root(), root);
            // For these the BCH bound is met.
            assert_eq!(code.linear_code().minimum_distance(100_000), Ok(designed));
        }
        // An even designed distance prescribes a root whose conjugate was already there.
        for (even, odd) in [(2, 3), (4, 5), (6, 7)] {
            let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, even).unwrap();
            let next = BchCode::<Zp2, Gf16>::narrow_sense(15, root, odd).unwrap();
            assert_eq!(code.generator_polynomial(), next.generator_polynomial());
        }
        // Past 7 every nonzero exponent is covered: the repetition code.
        let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, 8).unwrap();
        assert_eq!(code.dimension(), 1);
        assert_eq!(code.linear_code().minimum_distance(100), Ok(15));
    }

    #[test]
    fn test_the_binary_codes_of_length_255_have_their_known_dimensions() {
        let mut rng = StdRng::seed_from_u64(2359);
        let root = Gf256::root_of_unity(255, &mut rng);
        let dimensions = [
            247, 239, 231, 223, 215, 207, 199, 191, 187, 179, 171, 163, 155, 147, 139,
        ];
        for (index, dimension) in dimensions.into_iter().enumerate() {
            let t = index + 1;
            let code = BchCode::<Zp2, Gf256>::narrow_sense(255, root, 2 * t + 1).unwrap();
            assert_eq!((code.length(), code.dimension()), (255, dimension));
            assert_eq!(code.max_errors(), t);
            let g = code.generator_polynomial();
            assert_eq!(g.degree() as usize, 255 - dimension);
            // G Hᵀ = 0 for the code's two matrices.
            let linear = code.linear_code();
            assert_eq!(
                linear.generator() * &linear.parity_check().transpose(),
                Matrix::zero(dimension, 255 - dimension)
            );
        }
        // A proper divisor of 255 as the length, in the same field.
        let root = Gf256::root_of_unity(51, &mut rng);
        let code = BchCode::<Zp2, Gf256>::narrow_sense(51, root, 5).unwrap();
        assert_eq!((code.length(), code.dimension()), (51, 35));
    }

    #[test]
    fn test_a_long_binary_code_corrects_errors_up_to_its_radius() {
        let mut rng = StdRng::seed_from_u64(7);
        let root = Gf256::root_of_unity(255, &mut rng);
        let code = BchCode::<Zp2, Gf256>::narrow_sense(255, root, 21).unwrap();
        let message: Vec<Zp2> = (0..code.dimension())
            .map(|i| Zp2::new((i * i % 7 % 2) as u64))
            .collect();
        let codeword = code.encode(&message).unwrap();
        let positions = [0, 3, 17, 64, 100, 101, 180, 200, 254, 31];
        for count in 0..=positions.len() {
            let mut received = codeword.clone();
            for &position in &positions[..count] {
                received[position] += Zp2::new(1);
            }
            let decoded = code.decode(&received).unwrap();
            assert_eq!((&decoded.codeword, &decoded.message), (&codeword, &message));
            let mut expected = positions[..count].to_vec();
            expected.sort_unstable();
            assert_eq!(decoded.error_positions, expected);
        }
        // An eleventh error is past the radius, and the true distance of this code is not so
        // far above 21 that a codeword could be near.
        let mut received = codeword.clone();
        for position in positions.into_iter().chain([77]) {
            received[position] += Zp2::new(1);
        }
        assert_eq!(code.decode(&received), Err(LinearCodeError::Uncorrectable));
    }

    #[test]
    fn test_binary_decoding_is_exhaustive_to_the_designed_radius() {
        let root = Gf16::new(2);
        for designed in [3, 5, 7] {
            let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, designed).unwrap();
            let messages = all_words::<Zp2>(code.dimension());
            let step = if designed == 3 { 64 } else { 1 };
            let chosen: Vec<Vec<Zp2>> = messages.into_iter().step_by(step).collect();
            check_decoding(&code, &chosen);
        }
        // Another primitive root gives the reciprocal code, and the decoder follows it.
        let code = BchCode::<Zp2, Gf16>::narrow_sense(15, Gf16::new(2).inverse(), 5).unwrap();
        assert_eq!(
            code.generator_polynomial(),
            &polynomial(&[1, 1, 1, 0, 1, 0, 0, 0, 1])
        );
        check_decoding(&code, &all_words::<Zp2>(7)[100..104]);
    }

    #[test]
    fn test_a_general_offset_moves_the_prescribed_roots() {
        // Roots 1, β, β^2: the even-weight subcode of the Hamming code, of distance 4.
        let root = Gf16::new(2);
        let code = BchCode::<Zp2, Gf16>::new(15, root, 0, 4).unwrap();
        assert_eq!(
            (code.dimension(), code.offset(), code.max_errors()),
            (10, 0, 1)
        );
        assert_eq!(
            code.generator_polynomial(),
            &polynomial(&[1, 0, 1, 0, 1, 1])
        );
        assert_eq!(code.linear_code().minimum_distance(100_000), Ok(4));
        check_decoding(&code, &all_words::<Zp2>(10)[500..508]);
        // The offset is an exponent, so it is read modulo the length.
        let wrapped = BchCode::<Zp2, Gf16>::new(15, root, 30, 4).unwrap();
        assert_eq!(wrapped, code);

        // Roots β^14, 1, β: a code that is its own reciprocal, with an offset that wraps.
        let code = BchCode::<Zp2, Gf16>::new(15, root, 14, 4).unwrap();
        assert_eq!((code.dimension(), code.offset()), (6, 14));
        check_decoding(&code, &all_words::<Zp2>(6)[20..24]);
    }

    #[test]
    fn test_a_code_with_its_roots_in_the_symbol_field_is_reed_solomon() {
        // 3 is primitive modulo 7, so the length is 6 and every minimal polynomial is linear.
        let code = BchCode::<Zp7, Zp7>::narrow_sense(6, Zp7::new(3), 5).unwrap();
        assert_eq!((code.dimension(), code.max_errors()), (2, 2));
        // (x - 3)(x - 2)(x - 6)(x - 4)
        let roots = [3, 2, 6, 4].map(Zp7::new);
        assert_eq!(
            code.generator_polynomial(),
            &UnivariatePolynomial::from_zeros(&roots)
        );
        assert_eq!(code.linear_code().minimum_distance(1_000), Ok(5));
        check_decoding(&code, &all_words::<Zp7>(2));

        // Offset 0 and an even designed distance: one spare syndrome beyond the 2t.
        let code = BchCode::<Zp7, Zp7>::new(6, Zp7::new(5), 0, 4).unwrap();
        assert_eq!((code.dimension(), code.max_errors()), (3, 1));
        check_decoding(&code, &all_words::<Zp7>(3)[..60]);
    }

    #[test]
    fn test_construction_refuses_what_it_cannot_build() {
        let root = Gf16::new(2);
        assert_eq!(
            BchCode::<Zp7, Gf16>::narrow_sense(15, root, 3),
            Err(BchError::Field(PrimeSubfieldError::CharacteristicMismatch))
        );
        assert_eq!(
            BchCode::<Gf16, Gf16>::narrow_sense(15, root, 3),
            Err(BchError::Field(PrimeSubfieldError::NotAPrimeField))
        );
        let out_of_range = |length| {
            Err(BchError::LengthOutOfRange {
                length,
                max: MAX_FAMILY_LENGTH,
            })
        };
        assert_eq!(
            BchCode::<Zp2, Gf16>::narrow_sense(0, root, 1),
            out_of_range(0)
        );
        assert_eq!(
            BchCode::<Zp2, Gf16>::narrow_sense(1025, root, 3),
            out_of_range(1025)
        );
        for designed_distance in [0, 16] {
            assert_eq!(
                BchCode::<Zp2, Gf16>::narrow_sense(15, root, designed_distance),
                Err(BchError::DesignedDistanceOutOfRange {
                    designed_distance,
                    length: 15
                })
            );
        }
        // The order of the root has to be the length exactly: 5 divides it, 30 is a multiple, and
        // 7 does not divide 15 at all. Zero has no order.
        let fifth = root.pow(3);
        for (length, root) in [(15, fifth), (30, root), (7, root), (15, Gf16::new(0))] {
            assert_eq!(
                BchCode::<Zp2, Gf16>::narrow_sense(length, root, 3),
                Err(BchError::NotAPrimitiveRoot { length })
            );
        }
        assert!(BchCode::<Zp2, Gf16>::narrow_sense(5, fifth, 3).is_ok());
        // A length whose roots lie in a proper subfield of E: the cube roots of unity are in
        // GF(4), and the minimal polynomial of a primitive one is x^2 + x + 1.
        let cubic = BchCode::<Zp2, Gf16>::narrow_sense(3, root.pow(5), 2).unwrap();
        assert_eq!(cubic.generator_polynomial(), &polynomial(&[1, 1, 1]));
        assert_eq!((cubic.length(), cubic.dimension()), (3, 1));
        // Length one: the root is one, and the code is the whole space of one symbol.
        let trivial = BchCode::<Zp2, Gf16>::narrow_sense(1, Gf16::new(1), 1).unwrap();
        assert_eq!((trivial.length(), trivial.dimension()), (1, 1));
        assert_eq!(trivial.root(), Gf16::new(1));

        let code = BchCode::<Zp2, Gf16>::narrow_sense(15, root, 5).unwrap();
        let wrong_length = Err(LinearCodeError::WrongLength {
            expected: 15,
            actual: 14,
        });
        assert_eq!(code.decode(&[Zp2::new(0); 14]), wrong_length);
        assert!(code.syndromes(&[Zp2::new(0); 14]).is_err());
        for error in [
            BchError::Field(PrimeSubfieldError::NotAPrimeField),
            BchError::LengthOutOfRange { length: 0, max: 4 },
            BchError::DesignedDistanceOutOfRange {
                designed_distance: 9,
                length: 4,
            },
            BchError::NotAPrimitiveRoot { length: 4 },
        ] {
            assert!(!error.to_string().is_empty());
        }
    }

    #[test]
    fn test_the_embedding_of_the_symbol_field_is_the_ring_map() {
        use crate::fields::Bn254Fr;
        for value in [0u64, 1, 2, 6] {
            assert_eq!(embed::<Zp7, Zp7>(&Zp7::new(value)), Some(Zp7::new(value)));
        }
        assert_eq!(embed::<Zp2, Gf256>(&Zp2::new(1)), Some(Gf256::new(1)));
        // A prime field wider than a word has no word residue and goes by its decimal form.
        let wide = Bn254Fr::from_str(
            "21888242871839275222246405745257275088548364400416034343698204186575808495610",
        )
        .unwrap();
        assert_eq!(wide.word_residue(), None);
        assert_eq!(embed::<Bn254Fr, Bn254Fr>(&wide), Some(wide));
    }
}
