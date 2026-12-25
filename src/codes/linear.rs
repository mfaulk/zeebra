//! Linear codes given by a generator or a parity-check matrix (#2359).
//!
//! A linear `[n, k]` code over a field `F` is a `k`-dimensional subspace of `F^n`. [`LinearCode`]
//! holds it as two matrices: a generator `G`, whose `k` rows are a basis, and a parity-check
//! matrix `H`, whose `n - k` rows are a basis of the dual, so that `G Hᵀ = 0` and a word `w` is a
//! codeword exactly when `H wᵀ = 0`. Each is the kernel of the other
//! ([`Matrix::right_kernel`]), and the systematic generator is the reduced row echelon form of
//! `G`, whose pivot columns are an information set.
//!
//! # What costs what, and what takes a budget
//!
//! Construction, encoding, the syndrome and the dual are linear algebra on `k x n` matrices. Three
//! operations are exponential in a parameter of the code and take an explicit budget that is
//! checked before anything is allocated or enumerated:
//!
//! * [`LinearCode::weight_distribution`] walks all `q^k` codewords.
//! * [`LinearCode::syndrome_table`] stores one coset leader for each of the `q^(n-k)` syndromes.
//! * [`LinearCode::minimum_distance`] enumerates codewords by the weight of their message over
//!   several disjoint information sets (Brouwer–Zimmermann). It stops as soon as the lower bound
//!   that enumeration proves meets the lightest codeword found, and a budget that ends first
//!   returns both bounds in [`LinearCodeError::BudgetExceeded`].
//!
//! All three enumerate the field through [`KnownOrder::element_at`].

use std::{
    collections::HashMap,
    fmt::{Display, Formatter},
};

use crate::{
    codes::Correction,
    linalg::{gauss_jordan_elimination, Matrix},
    FiniteField, KnownOrder, Polynomial, UnivariatePolynomial,
};

/// The longest code the family constructors build: [`LinearCode::hamming`],
/// [`LinearCode::simplex`], [`LinearCode::repetition`], [`LinearCode::cyclic`] and
/// [`BchCode`](crate::codes::BchCode).
///
/// A code is held as dense matrices with `n` columns and `n` rows between them, and constructing
/// it costs a cubic elimination, so the length is what bounds both. A longer code can still be
/// built from a matrix the caller allocates, with [`LinearCode::from_generator`].
pub const MAX_FAMILY_LENGTH: usize = 1024;

/// Why an operation on a [`LinearCode`] did not produce an answer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LinearCodeError {
    /// A message or word of the wrong length for this code.
    WrongLength { expected: usize, actual: usize },

    /// The word is not a codeword, so it carries no message.
    NotACodeword,

    /// The code is the zero code, which has no nonzero codeword and so no minimum distance.
    NoNonzeroCodeword,

    /// The field does not enumerate its elements: [`KnownOrder::element_at`] returned `None`
    /// below the order.
    NotEnumerable,

    /// The operation was refused before it started, because its cost is known in advance and is
    /// over the budget.
    TooLarge {
        /// What the operation would cost, in the unit its budget is stated in, or `None` if that
        /// number does not fit a `u128`.
        cost: Option<u128>,
        /// The budget it was given.
        budget: u64,
    },

    /// [`LinearCode::minimum_distance`] ran out of budget with the distance still open.
    BudgetExceeded {
        /// A proven lower bound: every nonzero codeword has at least this weight.
        lower_bound: usize,
        /// A proven upper bound: the weight of a codeword that was found.
        upper_bound: usize,
    },

    /// The polynomial given to [`LinearCode::cyclic`] is zero or does not divide `x^n - 1`.
    NotCyclic,

    /// The received word has no unique nearest codeword within the decoder's reach.
    ///
    /// Returned instead of a guess, as [`CodeError::Uncorrectable`](crate::codes::CodeError) is.
    Uncorrectable,
}

impl Display for LinearCodeError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::WrongLength { expected, actual } => {
                write!(f, "expected {expected} symbols, got {actual}")
            }
            Self::NotACodeword => write!(f, "the word is not a codeword"),
            Self::NoNonzeroCodeword => write!(f, "the zero code has no minimum distance"),
            Self::NotEnumerable => write!(f, "the field does not enumerate its elements"),
            Self::TooLarge {
                cost: Some(cost),
                budget,
            } => write!(f, "a cost of {cost} exceeds the budget of {budget}"),
            Self::TooLarge { cost: None, budget } => {
                write!(f, "a cost beyond 128 bits exceeds the budget of {budget}")
            }
            Self::BudgetExceeded {
                lower_bound,
                upper_bound,
            } => write!(
                f,
                "the budget ran out with the minimum distance between {lower_bound} and \
                 {upper_bound}"
            ),
            Self::NotCyclic => write!(
                f,
                "the generator polynomial is zero or does not divide x^n - 1"
            ),
            Self::Uncorrectable => write!(
                f,
                "the received word has no unique nearest codeword within the decoder's reach"
            ),
        }
    }
}

impl std::error::Error for LinearCodeError {}

/// A linear `[n, k]` code over `F`: a `k`-dimensional subspace of `F^n`.
///
/// Words and messages are slices of field elements, as they are for
/// [`ReedSolomon`](crate::codes::ReedSolomon). Equality compares the stored matrices; two values
/// describe the same subspace exactly when their [`Self::systematic_generator`]s are equal.
///
/// ```
/// use zeebra::{codes::LinearCode, fields::Zp2, linalg::Matrix, FiniteField};
///
/// let bits = |bits: &[u64]| bits.iter().map(|&b| Zp2::new(b)).collect::<Vec<_>>();
/// let generator = Matrix::new(2, 5, &bits(&[1, 0, 1, 1, 0, 0, 1, 0, 1, 1]));
/// let code = LinearCode::from_generator(&generator);
/// assert_eq!((code.length(), code.dimension()), (5, 2));
/// assert_eq!(code.minimum_distance(1_000), Ok(3));
///
/// let codeword = code.encode(&bits(&[1, 1])).unwrap();
/// assert_eq!(codeword, bits(&[1, 1, 1, 0, 1]));
/// assert!(code.syndrome(&codeword).unwrap().iter().all(|s| *s == Zp2::new(0)));
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearCode<F: FiniteField> {
    generator: Matrix<F>,
    parity_check: Matrix<F>,
    /// The reduced row echelon form of `generator`.
    systematic: Matrix<F>,
    /// The pivot columns of `systematic`, ascending.
    information_set: Vec<usize>,
    /// The inverse of the columns of `generator` at `information_set`: a codeword restricted to
    /// the information set, times this, is its message.
    unencoder: Matrix<F>,
}

/// Row `i` of a matrix, as a slice.
fn row<F: FiniteField>(matrix: &Matrix<F>, i: usize) -> &[F] {
    let n = matrix.num_columns();
    &matrix.elements()[i * n..(i + 1) * n]
}

/// The number of nonzero symbols of a word.
fn weight<F: FiniteField>(word: &[F]) -> usize {
    word.iter().filter(|symbol| !symbol.is_zero()).count()
}

/// The combination of the rows of `matrix` with the given coefficients.
fn combine<F: FiniteField>(matrix: &Matrix<F>, coefficients: &[F]) -> Vec<F> {
    let mut word = vec![F::ZERO; matrix.num_columns()];
    for (i, c) in coefficients.iter().enumerate() {
        if c.is_zero() {
            continue;
        }
        for (symbol, entry) in word.iter_mut().zip(row(matrix, i)) {
            *symbol += *c * *entry;
        }
    }
    word
}

/// The column of the first nonzero entry of each row of a reduced row echelon form with no zero
/// row.
fn pivots<F: FiniteField>(reduced: &Matrix<F>) -> Vec<usize> {
    (0..reduced.num_rows())
        .map_while(|i| row(reduced, i).iter().position(|x| !x.is_zero()))
        .collect()
}

fn check_length<F>(word: &[F], expected: usize) -> Result<(), LinearCodeError> {
    if word.len() == expected {
        Ok(())
    } else {
        Err(LinearCodeError::WrongLength {
            expected,
            actual: word.len(),
        })
    }
}

/// `base^exponent`, or `None` past a `u128`.
fn checked_power(base: u128, exponent: usize) -> Option<u128> {
    let mut power: u128 = 1;
    for _ in 0..exponent {
        power = power.checked_mul(base)?;
    }
    Some(power)
}

/// Refuse a cost that is over `budget`, before any of it is spent.
fn within_budget(cost: Option<u128>, budget: u64) -> Result<u128, LinearCodeError> {
    match cost {
        Some(cost) if cost <= u128::from(budget) => Ok(cost),
        _ => Err(LinearCodeError::TooLarge { cost, budget }),
    }
}

fn element<F: KnownOrder>(index: u128) -> Result<F, LinearCodeError> {
    F::element_at(index).ok_or(LinearCodeError::NotEnumerable)
}

/// The elements of `F` at the indices `from..q`. The caller has bounded `q` by a budget.
fn elements_from<F: KnownOrder>(from: u128, q: u128) -> Result<Vec<F>, LinearCodeError> {
    (from..q).map(element::<F>).collect()
}

impl<F: FiniteField> LinearCode<F> {
    /// The code spanned by the rows of `generator`.
    ///
    /// Any matrix is accepted. Independent rows are kept as the generator, so that
    /// [`Self::encode`] uses the caller's basis; dependent rows are replaced by the reduced
    /// echelon basis of their span. The parity-check matrix is the reduced echelon basis of the
    /// kernel.
    pub fn from_generator(generator: &Matrix<F>) -> Self {
        let systematic = generator.row_space();
        let parity_check = systematic.right_kernel();
        let generator = if systematic.num_rows() == generator.num_rows() {
            generator.clone()
        } else {
            systematic.clone()
        };
        Self::assemble(generator, parity_check, systematic)
    }

    /// The code of the words `w` with `H wᵀ = 0`, for `H = parity_check`.
    ///
    /// Any matrix is accepted. Independent rows are kept as the parity-check matrix, so that
    /// [`Self::syndrome`] is the caller's; dependent rows are replaced by the reduced echelon
    /// basis of their span. The generator is the reduced echelon basis of the kernel.
    pub fn from_parity_check(parity_check: &Matrix<F>) -> Self {
        let generator = parity_check.right_kernel();
        let reduced = parity_check.row_space();
        let parity_check = if reduced.num_rows() == parity_check.num_rows() {
            parity_check.clone()
        } else {
            reduced
        };
        Self::assemble(generator.clone(), parity_check, generator)
    }

    fn assemble(generator: Matrix<F>, parity_check: Matrix<F>, systematic: Matrix<F>) -> Self {
        let information_set = pivots(&systematic);
        let k = systematic.num_rows();
        let unencoder = if generator == systematic {
            Matrix::identity(k)
        } else {
            let rows: Vec<usize> = (0..k).collect();
            generator
                .submatrix(&rows, &information_set)
                .inverse()
                .expect("the columns of a generator at an information set are independent")
        };
        Self {
            generator,
            parity_check,
            systematic,
            information_set,
            unencoder,
        }
    }

    /// The repetition code of length `n`: the multiples of the all-ones word, an `[n, 1, n]` code.
    ///
    /// # Errors
    /// [`LinearCodeError::TooLarge`] past [`MAX_FAMILY_LENGTH`].
    pub fn repetition(n: usize) -> Result<Self, LinearCodeError> {
        within_budget(Some(n as u128), MAX_FAMILY_LENGTH as u64)?;
        Ok(Self::from_generator(&Matrix::new(1, n, &vec![F::ONE; n])))
    }

    /// The cyclic code of length `n` generated by `generator_polynomial`, which must divide
    /// `x^n - 1`.
    ///
    /// For `g` of degree `r` the code has dimension `n - r`, and row `i` of its generator holds
    /// the coefficients of `x^i g(x)`, low order first. So [`Self::encode`] multiplies the
    /// message polynomial by `g`.
    ///
    /// # Errors
    /// [`LinearCodeError::NotCyclic`] if `g` is zero or does not divide `x^n - 1`, and
    /// [`LinearCodeError::TooLarge`] past [`MAX_FAMILY_LENGTH`].
    pub fn cyclic(
        n: usize,
        generator_polynomial: &UnivariatePolynomial<F>,
    ) -> Result<Self, LinearCodeError> {
        within_budget(Some(n as u128), MAX_FAMILY_LENGTH as u64)?;
        if generator_polynomial.is_zero() || generator_polynomial.degree() as usize > n {
            return Err(LinearCodeError::NotCyclic);
        }
        let mut modulus = vec![F::ZERO; n + 1];
        modulus[n] = F::ONE;
        modulus[0] -= F::ONE;
        let (_, remainder) =
            UnivariatePolynomial::new(&modulus).div_with_remainder(generator_polynomial);
        if !remainder.is_zero() {
            return Err(LinearCodeError::NotCyclic);
        }

        let degree = generator_polynomial.degree() as usize;
        let g = &generator_polynomial.coefficients()[..=degree];
        let k = n - degree;
        let mut generator = Matrix::zero(k, n);
        for i in 0..k {
            for (j, c) in g.iter().enumerate() {
                generator[[i, i + j]] = *c;
            }
        }
        Ok(Self::from_generator(&generator))
    }

    /// The length `n`: the number of symbols in a codeword.
    pub fn length(&self) -> usize {
        self.generator.num_columns()
    }

    /// The dimension `k`: the number of symbols in a message.
    pub fn dimension(&self) -> usize {
        self.generator.num_rows()
    }

    /// The generator matrix, `k x n`, with independent rows.
    pub fn generator(&self) -> &Matrix<F> {
        &self.generator
    }

    /// The parity-check matrix, `(n - k) x n`, with independent rows.
    pub fn parity_check(&self) -> &Matrix<F> {
        &self.parity_check
    }

    /// The systematic generator: the reduced row echelon form of the generator, which is the
    /// identity on [`Self::information_set`]. It is the same for every generator of the code.
    pub fn systematic_generator(&self) -> &Matrix<F> {
        &self.systematic
    }

    /// The pivot columns of [`Self::systematic_generator`], ascending: `k` positions whose
    /// symbols determine a codeword, and the lexicographically first such set.
    pub fn information_set(&self) -> &[usize] {
        &self.information_set
    }

    /// The code with its coordinates reordered so that the generator is `[I | P]`, and the
    /// reordering: position `j` of the new code is position `permutation[j]` of this one.
    ///
    /// The information set comes first, in order, then the other positions, in order.
    pub fn standard_form(&self) -> (Self, Vec<usize>) {
        let mut permutation = self.information_set.clone();
        permutation.extend((0..self.length()).filter(|j| !self.information_set.contains(j)));
        let rows: Vec<usize> = (0..self.dimension()).collect();
        let generator = self.systematic.submatrix(&rows, &permutation);
        (Self::from_generator(&generator), permutation)
    }

    /// The dual code: the words orthogonal to every codeword, an `[n, n - k]` code whose
    /// generator is this code's parity-check matrix.
    pub fn dual(&self) -> Self {
        Self::assemble(
            self.parity_check.clone(),
            self.generator.clone(),
            self.parity_check.row_space(),
        )
    }

    /// The codeword `message · G` for the generator `G` of [`Self::generator`].
    pub fn encode(&self, message: &[F]) -> Result<Vec<F>, LinearCodeError> {
        check_length(message, self.dimension())?;
        Ok(combine(&self.generator, message))
    }

    /// The codeword that carries `message` verbatim at the positions of
    /// [`Self::information_set`].
    pub fn encode_systematic(&self, message: &[F]) -> Result<Vec<F>, LinearCodeError> {
        check_length(message, self.dimension())?;
        Ok(combine(&self.systematic, message))
    }

    /// The message [`Self::encode`] maps to `codeword`.
    ///
    /// # Errors
    /// [`LinearCodeError::NotACodeword`] if the word is not in the code.
    pub fn unencode(&self, codeword: &[F]) -> Result<Vec<F>, LinearCodeError> {
        if !self.is_codeword(codeword)? {
            return Err(LinearCodeError::NotACodeword);
        }
        Ok(self.message_of(codeword))
    }

    /// The message of a word known to be a codeword.
    fn message_of(&self, codeword: &[F]) -> Vec<F> {
        let at_information_set: Vec<F> =
            self.information_set.iter().map(|&j| codeword[j]).collect();
        combine(&self.unencoder, &at_information_set)
    }

    /// The syndrome `H wᵀ` of a word, of length `n - k`: zero exactly when the word is a codeword,
    /// and the same for two words exactly when they differ by a codeword.
    pub fn syndrome(&self, word: &[F]) -> Result<Vec<F>, LinearCodeError> {
        check_length(word, self.length())?;
        Ok((0..self.parity_check.num_rows())
            .map(|i| {
                row(&self.parity_check, i)
                    .iter()
                    .zip(word)
                    .fold(F::ZERO, |sum, (h, w)| sum + *h * *w)
            })
            .collect())
    }

    /// Whether a word of length `n` is a codeword.
    pub fn is_codeword(&self, word: &[F]) -> Result<bool, LinearCodeError> {
        Ok(self.syndrome(word)?.iter().all(|s| s.is_zero()))
    }

    /// Generators of the code in reduced form over disjoint information sets, each with the size
    /// of its set.
    ///
    /// The first set is [`Self::information_set`]. Each later one is a largest independent set
    /// among the columns the earlier ones left, so its size may be below `k`; the matrix is then
    /// the identity on that set in as many rows.
    fn information_set_generators(&self) -> Vec<(Matrix<F>, usize)> {
        let (k, n) = self.systematic.shape();
        let rows: Vec<usize> = (0..k).collect();
        let mut remaining: Vec<usize> = (0..n).collect();
        let mut used: Vec<usize> = Vec::new();
        let mut generators = Vec::new();
        while !remaining.is_empty() {
            let order: Vec<usize> = remaining.iter().chain(&used).copied().collect();
            let reduced = gauss_jordan_elimination(&self.systematic.submatrix(&rows, &order));
            let set: Vec<usize> = pivots(&reduced)
                .into_iter()
                .filter(|&p| p < remaining.len())
                .map(|p| order[p])
                .collect();
            if set.is_empty() {
                break;
            }
            let mut generator = Matrix::zero(k, n);
            for i in 0..k {
                for (c, &j) in order.iter().enumerate() {
                    generator[[i, j]] = reduced[[i, c]];
                }
            }
            remaining.retain(|j| !set.contains(j));
            used.extend(&set);
            generators.push((generator, set.len()));
        }
        generators
    }
}

/// Advance `chosen`, an ascending selection from `0..k`, to the next one in lexicographic order.
/// False once the last has been passed.
fn next_combination(chosen: &mut [usize], k: usize) -> bool {
    let w = chosen.len();
    for i in (0..w).rev() {
        if chosen[i] < k - (w - i) {
            chosen[i] += 1;
            for j in i + 1..w {
                chosen[j] = chosen[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// The number of codewords [`LinearCode::minimum_distance`] forms for the messages of weight `w`:
/// `C(k, w) (q - 1)^(w - 1)` for each generator, one message from each class of scalar multiples.
fn layer_cost(generators: usize, k: usize, w: usize, order: Option<u128>) -> Option<u128> {
    let mut selections: u128 = 1;
    for i in 0..w {
        selections = selections.checked_mul((k - i) as u128)? / (i as u128 + 1);
    }
    let scalings = if w == 1 {
        1
    } else {
        checked_power(order? - 1, w - 1)?
    };
    selections
        .checked_mul(scalings)?
        .checked_mul(generators as u128)
}

/// Lower `lightest` to the least weight among the combinations of exactly `w` rows of `generator`
/// with nonzero coefficients, the first of them one.
fn lightest_in_layer<F: KnownOrder>(
    generator: &Matrix<F>,
    w: usize,
    order: u128,
    lightest: &mut usize,
) -> Result<(), LinearCodeError> {
    let (k, n) = generator.shape();
    let mut chosen: Vec<usize> = (0..w).collect();
    loop {
        let mut indices = vec![1u128; w - 1];
        let mut coefficients = vec![F::ONE; w - 1];
        'scalings: loop {
            let mut found = 0;
            for j in 0..n {
                let mut symbol = generator[[chosen[0], j]];
                for (c, &i) in coefficients.iter().zip(&chosen[1..]) {
                    symbol += *c * generator[[i, j]];
                }
                if !symbol.is_zero() {
                    found += 1;
                    if found >= *lightest {
                        break;
                    }
                }
            }
            if found < *lightest {
                *lightest = found;
            }

            let mut position = 0;
            loop {
                if position == w - 1 {
                    break 'scalings;
                }
                indices[position] += 1;
                if indices[position] < order {
                    coefficients[position] = element(indices[position])?;
                    break;
                }
                indices[position] = 1;
                coefficients[position] = F::ONE;
                position += 1;
            }
        }
        if !next_combination(&mut chosen, k) {
            return Ok(());
        }
    }
}

impl<F: KnownOrder> LinearCode<F> {
    /// The Hamming code of redundancy `r` over `F = GF(q)`: the code whose parity-check matrix
    /// has one column for each point of the projective space of dimension `r - 1`.
    ///
    /// Its length is `n = (q^r - 1) / (q - 1)`, its dimension `n - r`, and for `r >= 2` its
    /// minimum distance is 3. The columns are the vectors of `F^r` whose first nonzero entry is
    /// one, in lexicographic order by [`KnownOrder::element_at`] index; over GF(2) column `j` is
    /// `j + 1` in binary, high bit in the first row.
    ///
    /// # Errors
    /// [`LinearCodeError::TooLarge`] if the length is past [`MAX_FAMILY_LENGTH`], and
    /// [`LinearCodeError::NotEnumerable`] over a field that does not enumerate its elements.
    pub fn hamming(r: usize) -> Result<Self, LinearCodeError> {
        let order = F::order_u128();
        let length = order.and_then(|q| Some((checked_power(q, r)? - 1) / (q - 1)));
        let n = within_budget(length, MAX_FAMILY_LENGTH as u64)? as usize;
        // n >= q^(r-1), so for r >= 2 the field has at most n elements. For r < 2 none is needed.
        let field: Vec<F> = match order {
            Some(q) if r >= 2 => elements_from(0, q)?,
            _ => vec![F::ZERO, F::ONE],
        };

        let mut parity_check = Matrix::zero(r, n);
        let mut column = 0;
        for lead in (0..r).rev() {
            let mut tail = vec![0usize; r - 1 - lead];
            loop {
                parity_check[[lead, column]] = F::ONE;
                for (offset, &digit) in tail.iter().enumerate() {
                    parity_check[[lead + 1 + offset, column]] = field[digit];
                }
                column += 1;
                let Some(position) = tail.iter().rposition(|&digit| digit + 1 < field.len()) else {
                    break;
                };
                tail[position] += 1;
                tail[position + 1..].fill(0);
            }
        }
        Ok(Self::from_parity_check(&parity_check))
    }

    /// The simplex code of dimension `r`: the dual of [`Self::hamming`], in which every nonzero
    /// codeword has weight `q^(r-1)`.
    ///
    /// # Errors
    /// As [`Self::hamming`].
    pub fn simplex(r: usize) -> Result<Self, LinearCodeError> {
        Ok(Self::hamming(r)?.dual())
    }

    /// The minimum distance: the least weight of a nonzero codeword.
    ///
    /// `max_codewords` bounds the number of codewords formed. The search is Brouwer–Zimmermann's:
    /// the generator is reduced over several disjoint information sets, and the messages of
    /// weight 1, 2, ... are encoded with each. Once every message of weight at most `w` has been
    /// seen, a codeword not yet seen has more than `w` nonzero symbols on every full information
    /// set, which is a lower bound that grows with `w`; the search ends when it reaches the weight
    /// of the lightest codeword found. A code with many disjoint information sets is settled by
    /// the first weights.
    ///
    /// The cost of a weight is known before it is enumerated, so a weight the remaining budget
    /// does not cover is not started.
    ///
    /// # Errors
    /// * [`LinearCodeError::BudgetExceeded`] with the bounds proven so far. The lower bound is at
    ///   least 1, and the upper bound is the weight of a codeword.
    /// * [`LinearCodeError::NoNonzeroCodeword`] for the zero code.
    /// * [`LinearCodeError::NotEnumerable`] over a field that does not enumerate its elements.
    pub fn minimum_distance(&self, max_codewords: u64) -> Result<usize, LinearCodeError> {
        let k = self.dimension();
        if k == 0 {
            return Err(LinearCodeError::NoNonzeroCodeword);
        }
        let generators = self.information_set_generators();
        let order = F::order_u128();

        // The rows of the systematic generator are codewords, read without forming any.
        let mut lightest = (0..k)
            .map(|i| weight(row(&self.systematic, i)))
            .min()
            .expect("the code has a nonzero dimension");
        // A bound on the weight of every nonzero codeword not yet enumerated.
        let mut unseen = 1;
        let mut spent: u128 = 0;

        for w in 1..=k {
            if unseen >= lightest {
                break;
            }
            let cost = layer_cost(generators.len(), k, w, order);
            match cost.and_then(|cost| spent.checked_add(cost)) {
                Some(total) if total <= u128::from(max_codewords) => spent = total,
                _ => {
                    return Err(LinearCodeError::BudgetExceeded {
                        lower_bound: unseen.min(lightest),
                        upper_bound: lightest,
                    })
                }
            }
            for (generator, _) in &generators {
                lightest_in_layer(generator, w, order.unwrap_or(u128::MAX), &mut lightest)?;
            }
            // A codeword not yet seen has a message of weight above w for every generator, and
            // all but k - rank of that message's symbols appear on the generator's own set.
            unseen = generators
                .iter()
                .map(|(_, rank)| (w + 1).saturating_sub(k - rank))
                .sum();
        }
        Ok(lightest)
    }

    /// The weight distribution: entry `w` is the number of codewords of weight `w`, for
    /// `w = 0..=n`.
    ///
    /// Every one of the `q^k` codewords is formed, so this is for small codes.
    ///
    /// # Errors
    /// [`LinearCodeError::TooLarge`] if `q^k` is over `max_codewords`, before anything is
    /// enumerated, and [`LinearCodeError::NotEnumerable`] over a field that does not enumerate
    /// its elements.
    pub fn weight_distribution(&self, max_codewords: u64) -> Result<Vec<u64>, LinearCodeError> {
        let (k, n) = self.systematic.shape();
        let mut distribution = vec![0u64; n + 1];
        if k == 0 {
            distribution[0] = 1;
            return Ok(distribution);
        }
        let count = F::order_u128().and_then(|q| checked_power(q, k));
        within_budget(count, max_codewords)?;
        // q <= q^k, which the budget has just bounded.
        let field: Vec<F> = elements_from(0, F::order_u128().unwrap_or(0))?;

        // words[i] is the combination of the first i rows with the current digits.
        let mut words = vec![vec![F::ZERO; n]; k + 1];
        let mut digits = vec![0usize; k];
        loop {
            distribution[weight(&words[k])] += 1;

            let mut changed = k;
            loop {
                if changed == 0 {
                    return Ok(distribution);
                }
                changed -= 1;
                digits[changed] += 1;
                if digits[changed] < field.len() {
                    break;
                }
                digits[changed] = 0;
            }
            for i in changed..k {
                let (before, after) = words.split_at_mut(i + 1);
                let scalar = field[digits[i]];
                for ((next, previous), entry) in after[0]
                    .iter_mut()
                    .zip(&before[i])
                    .zip(row(&self.systematic, i))
                {
                    *next = *previous + scalar * *entry;
                }
            }
        }
    }

    /// The table of coset leaders for syndrome decoding.
    ///
    /// The table has one entry for each of the `q^(n-k)` syndromes, and it is built breadth
    /// first from the zero syndrome, one error symbol at a time, which takes `n (q - 1)` syndrome
    /// updates for each entry. `budget` bounds the total, `q^(n-k) (1 + n (q - 1))`.
    ///
    /// # Errors
    /// [`LinearCodeError::TooLarge`] if that total is over `budget`, before anything is
    /// allocated, and [`LinearCodeError::NotEnumerable`] over a field that does not enumerate
    /// its elements.
    pub fn syndrome_table(&self, budget: u64) -> Result<SyndromeTable<F>, LinearCodeError> {
        let n = self.length();
        let redundancy = n - self.dimension();
        let order = F::order_u128();
        let cost = order.and_then(|q| {
            let per_entry = (n as u128).checked_mul(q - 1)?.checked_add(1)?;
            checked_power(q, redundancy)?.checked_mul(per_entry)
        });
        // With no redundancy the only syndrome is the empty one and no scalar is needed.
        let cost = if redundancy == 0 { Some(1) } else { cost };
        within_budget(cost, budget)?;
        let scalars: Vec<F> = if redundancy == 0 {
            Vec::new()
        } else {
            elements_from(1, order.unwrap_or(0))?
        };
        let columns: Vec<Vec<F>> = (0..n)
            .map(|j| self.parity_check.column(j).copied().collect())
            .collect();

        let mut leaders: HashMap<Vec<F>, CosetLeader<F>> = HashMap::new();
        let zero = vec![F::ZERO; redundancy];
        leaders.insert(
            zero.clone(),
            CosetLeader {
                error: Vec::new(),
                unique: true,
            },
        );

        // Every coset of weight w + 1 is one error symbol away from a coset of weight w, at a
        // position outside that coset's leader. A second minimum-weight word of a coset shows up
        // as a different candidate from a parent, or is inherited from a parent that has two.
        let mut level = vec![zero];
        let mut covering_radius = 0;
        while !level.is_empty() {
            let mut next = Vec::new();
            for syndrome in &level {
                let parent = leaders[syndrome].clone();
                for (j, column) in columns.iter().enumerate() {
                    if parent.error.iter().any(|(position, _)| *position == j) {
                        continue;
                    }
                    for scalar in &scalars {
                        let child: Vec<F> = syndrome
                            .iter()
                            .zip(column)
                            .map(|(s, h)| *s + *scalar * *h)
                            .collect();
                        let candidate = || {
                            let mut error = parent.error.clone();
                            let at = error.partition_point(|(position, _)| *position < j);
                            error.insert(at, (j, *scalar));
                            error
                        };
                        match leaders.get_mut(&child) {
                            None => {
                                leaders.insert(
                                    child.clone(),
                                    CosetLeader {
                                        error: candidate(),
                                        unique: parent.unique,
                                    },
                                );
                                next.push(child);
                            }
                            Some(leader)
                                if leader.unique
                                    && leader.error.len() == parent.error.len() + 1 =>
                            {
                                if !parent.unique || leader.error != candidate() {
                                    leader.unique = false;
                                }
                            }
                            Some(_) => {}
                        }
                    }
                }
            }
            if !next.is_empty() {
                covering_radius += 1;
            }
            level = next;
        }

        Ok(SyndromeTable {
            code: self.clone(),
            leaders,
            covering_radius,
        })
    }
}

/// A word of least weight in one coset of a code, as its nonzero symbols by ascending position,
/// and whether it is the only word of that weight in the coset.
#[derive(Clone, Debug, Eq, PartialEq)]
struct CosetLeader<F: FiniteField> {
    error: Vec<(usize, F)>,
    unique: bool,
}

/// The coset leaders of a [`LinearCode`], by syndrome: a complete nearest-codeword decoder for a
/// code small enough to tabulate. Built by [`LinearCode::syndrome_table`].
///
/// ```
/// use zeebra::{codes::LinearCode, fields::Zp2, FiniteField};
///
/// // The [7, 4, 3] Hamming code is perfect: every word is within one symbol of one codeword.
/// let code = LinearCode::<Zp2>::hamming(3).unwrap();
/// let table = code.syndrome_table(1_000).unwrap();
/// assert_eq!((table.num_cosets(), table.covering_radius()), (8, 1));
///
/// let codeword = code.encode(&[1, 0, 1, 1].map(Zp2::new)).unwrap();
/// let mut received = codeword.clone();
/// received[5] += Zp2::new(1);
/// let decoded = table.decode(&received).unwrap();
/// assert_eq!((decoded.codeword, decoded.error_positions), (codeword, vec![5]));
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SyndromeTable<F: FiniteField> {
    code: LinearCode<F>,
    leaders: HashMap<Vec<F>, CosetLeader<F>>,
    covering_radius: usize,
}

impl<F: FiniteField> SyndromeTable<F> {
    /// The code the table decodes.
    pub fn code(&self) -> &LinearCode<F> {
        &self.code
    }

    /// The number of cosets, `q^(n-k)`: the number of entries of the table.
    pub fn num_cosets(&self) -> usize {
        self.leaders.len()
    }

    /// The covering radius of the code: the greatest weight of a coset leader, which is the
    /// greatest distance from any word to the code.
    pub fn covering_radius(&self) -> usize {
        self.covering_radius
    }

    /// The number of cosets whose leader has each weight, for weights `0..=covering_radius`.
    pub fn coset_weight_distribution(&self) -> Vec<usize> {
        let mut distribution = vec![0; self.covering_radius + 1];
        for leader in self.leaders.values() {
            distribution[leader.error.len()] += 1;
        }
        distribution
    }

    /// The nearest codeword to `received`, when there is exactly one.
    ///
    /// Every error of weight up to `(d - 1) / 2` is corrected, and so is any heavier error that
    /// is the only lightest word of its coset.
    ///
    /// # Errors
    /// [`LinearCodeError::Uncorrectable`] when two or more codewords are nearest, where any
    /// answer would be a guess. [`Self::decode_to_nearest`] makes that guess.
    pub fn decode(&self, received: &[F]) -> Result<Correction<F>, LinearCodeError> {
        self.correct(received, true)
    }

    /// A nearest codeword to `received`. Where several are equally near, the one the table's
    /// coset leader gives, which is the same on every call.
    pub fn decode_to_nearest(&self, received: &[F]) -> Result<Correction<F>, LinearCodeError> {
        self.correct(received, false)
    }

    fn correct(
        &self,
        received: &[F],
        only_if_unique: bool,
    ) -> Result<Correction<F>, LinearCodeError> {
        let syndrome = self.code.syndrome(received)?;
        let leader = self
            .leaders
            .get(&syndrome)
            .expect("the table holds every syndrome");
        if only_if_unique && !leader.unique {
            return Err(LinearCodeError::Uncorrectable);
        }
        let mut codeword = received.to_vec();
        for (position, value) in &leader.error {
            codeword[*position] -= *value;
        }
        Ok(Correction {
            message: self.code.message_of(&codeword),
            codeword,
            error_positions: leader.error.iter().map(|(position, _)| *position).collect(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{Gf16, PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp7},
        linalg::{is_reduced_row_echelon, MatrixParams},
    };
    use proptest::prelude::*;

    type Zp3 = PrimeFieldElement32<3>;
    type Goldilocks = Zp18446744069414584321;

    fn matrix_of<F: FiniteField + Arbitrary + 'static>(
        max_rows: usize,
        max_columns: usize,
    ) -> BoxedStrategy<Matrix<F>> {
        (0..=max_rows, 0..=max_columns)
            .prop_flat_map(|(m, n)| any_with::<Matrix<F>>(MatrixParams::from((m, n))))
            .boxed()
    }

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

    fn all_codewords<F: KnownOrder>(code: &LinearCode<F>) -> Vec<Vec<F>> {
        all_words::<F>(code.dimension())
            .iter()
            .map(|message| code.encode(message).unwrap())
            .collect()
    }

    fn distance<F: FiniteField>(a: &[F], b: &[F]) -> usize {
        a.iter().zip(b).filter(|(x, y)| x != y).count()
    }

    /// The identities that tie the two matrices of a code together.
    fn check_structure<F: FiniteField>(matrix: &Matrix<F>) {
        let n = matrix.num_columns();
        let code = LinearCode::from_generator(matrix);
        let k = matrix.rank();
        assert_eq!((code.length(), code.dimension()), (n, k));
        assert_eq!(code.generator().shape(), (k, n));
        assert_eq!(code.parity_check().shape(), (n - k, n));
        assert_eq!(code.parity_check().rank(), n - k);
        assert_eq!(
            code.generator() * &code.parity_check().transpose(),
            Matrix::zero(k, n - k)
        );
        if k == matrix.num_rows() {
            assert_eq!(code.generator(), matrix);
        }

        // The systematic generator is canonical, and is the identity on the information set.
        let systematic = code.systematic_generator();
        assert!(is_reduced_row_echelon(systematic));
        assert_eq!(systematic, &matrix.row_space());
        assert_eq!(code.information_set(), matrix.rank_profile());
        let rows: Vec<usize> = (0..k).collect();
        assert_eq!(
            systematic.submatrix(&rows, code.information_set()),
            Matrix::identity(k)
        );

        // The dual of the dual is the code, and the parity-check matrix defines the same code.
        let dual = code.dual();
        assert_eq!((dual.length(), dual.dimension()), (n, n - k));
        assert_eq!(dual.generator(), code.parity_check());
        assert_eq!(dual.dual().systematic_generator(), systematic);
        let from_checks = LinearCode::from_parity_check(code.parity_check());
        assert_eq!(from_checks.systematic_generator(), systematic);
        assert_eq!(from_checks.parity_check(), code.parity_check());
        // A parity-check matrix with dependent rows describes the kernel all the same.
        let as_checks = LinearCode::from_parity_check(matrix);
        assert_eq!(
            as_checks.systematic_generator(),
            dual.systematic_generator()
        );

        // Standard form is [I | P] on the permuted coordinates.
        let (standard, permutation) = code.standard_form();
        let mut sorted = permutation.clone();
        sorted.sort_unstable();
        assert_eq!(sorted, (0..n).collect::<Vec<_>>());
        assert_eq!(standard.information_set(), (0..k).collect::<Vec<_>>());
        assert_eq!(
            standard.generator(),
            &systematic.submatrix(&rows, &permutation)
        );
    }

    /// Encoding, the syndrome and the message of a codeword, on the messages given.
    fn check_words<F: FiniteField>(matrix: &Matrix<F>, seeds: &[F]) {
        let code = LinearCode::from_generator(matrix);
        let (n, k) = (code.length(), code.dimension());
        let message: Vec<F> = (0..k).map(|i| seeds[i % seeds.len()]).collect();

        let codeword = code.encode(&message).unwrap();
        assert_eq!(codeword.len(), n);
        assert!(code.is_codeword(&codeword).unwrap());
        assert_eq!(code.unencode(&codeword).unwrap(), message);

        let systematic = code.encode_systematic(&message).unwrap();
        assert!(code.is_codeword(&systematic).unwrap());
        let read: Vec<F> = code
            .information_set()
            .iter()
            .map(|&j| systematic[j])
            .collect();
        assert_eq!(read, message);

        // The syndrome is linear, and constant on a coset.
        let word: Vec<F> = (0..n).map(|i| seeds[(i * 7 + 3) % seeds.len()]).collect();
        let shifted: Vec<F> = word.iter().zip(&codeword).map(|(w, c)| *w + *c).collect();
        assert_eq!(code.syndrome(&word), code.syndrome(&shifted));
        if !code.is_codeword(&word).unwrap() {
            assert_eq!(code.unencode(&word), Err(LinearCodeError::NotACodeword));
        }

        let wrong = vec![F::ZERO; n + 1];
        let wrong_length = |expected| LinearCodeError::WrongLength {
            expected,
            actual: n + 1,
        };
        assert_eq!(code.syndrome(&wrong), Err(wrong_length(n)));
        assert_eq!(code.encode(&wrong), Err(wrong_length(k)));
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        #[test]
        fn proptest_generator_and_parity_check_are_orthogonal_over_gf2(
            matrix in matrix_of::<Zp2>(6, 8), seeds in proptest::collection::vec(any::<Zp2>(), 1..9),
        ) {
            check_structure(&matrix);
            check_words(&matrix, &seeds);
        }

        #[test]
        fn proptest_generator_and_parity_check_are_orthogonal_over_gf7(
            matrix in matrix_of::<Zp7>(5, 7), seeds in proptest::collection::vec(any::<Zp7>(), 1..9),
        ) {
            check_structure(&matrix);
            check_words(&matrix, &seeds);
        }

        #[test]
        fn proptest_generator_and_parity_check_are_orthogonal_over_gf16(
            matrix in matrix_of::<Gf16>(4, 6), seeds in proptest::collection::vec(any::<Gf16>(), 1..9),
        ) {
            check_structure(&matrix);
            check_words(&matrix, &seeds);
        }

        #[test]
        fn proptest_generator_and_parity_check_are_orthogonal_over_goldilocks(
            matrix in matrix_of::<Goldilocks>(4, 6),
            seeds in proptest::collection::vec(any::<Goldilocks>(), 1..9),
        ) {
            check_structure(&matrix);
            check_words(&matrix, &seeds);
        }
    }

    /// The weight distribution, the minimum distance at every budget and the syndrome table,
    /// each against a walk over the whole code.
    fn check_against_enumeration<F: KnownOrder>(matrix: &Matrix<F>) {
        let code = LinearCode::from_generator(matrix);
        let n = code.length();
        let codewords = all_codewords(&code);

        let mut expected = vec![0u64; n + 1];
        for codeword in &codewords {
            expected[weight(codeword)] += 1;
        }
        assert_eq!(code.weight_distribution(1 << 20), Ok(expected.clone()));

        let true_distance = (1..=n).find(|&w| expected[w] != 0);
        match true_distance {
            None => assert_eq!(
                code.minimum_distance(u64::MAX),
                Err(LinearCodeError::NoNonzeroCodeword)
            ),
            Some(d) => {
                assert_eq!(code.minimum_distance(u64::MAX), Ok(d));
                // A budget that ends early brackets the distance, and never misreports it.
                for budget in [0, 1, 2, 5, 10, 30, 100] {
                    match code.minimum_distance(budget) {
                        Ok(found) => assert_eq!(found, d),
                        Err(LinearCodeError::BudgetExceeded {
                            lower_bound,
                            upper_bound,
                        }) => {
                            assert!(1 <= lower_bound && lower_bound <= d && d <= upper_bound);
                            assert!(codewords.iter().any(|c| weight(c) == upper_bound));
                        }
                        Err(other) => panic!("{other}"),
                    }
                }
            }
        }

        let table = code.syndrome_table(1 << 22).unwrap();
        let q = F::order_u128().unwrap() as usize;
        assert_eq!(table.num_cosets(), q.pow((n - code.dimension()) as u32));
        assert_eq!(
            table.coset_weight_distribution().iter().sum::<usize>(),
            table.num_cosets()
        );
        let mut farthest = 0;
        for word in all_words::<F>(n) {
            let nearest = codewords.iter().map(|c| distance(c, &word)).min().unwrap();
            let ties: Vec<&Vec<F>> = codewords
                .iter()
                .filter(|c| distance(c, &word) == nearest)
                .collect();
            farthest = farthest.max(nearest);

            let guess = table.decode_to_nearest(&word).unwrap();
            assert!(ties.contains(&&guess.codeword));
            assert_eq!(guess.error_positions.len(), nearest);
            assert_eq!(code.encode(&guess.message).unwrap(), guess.codeword);
            let differing: Vec<usize> = (0..n).filter(|&i| word[i] != guess.codeword[i]).collect();
            assert_eq!(guess.error_positions, differing);

            match table.decode(&word) {
                Ok(decoded) => {
                    assert_eq!(ties.len(), 1);
                    assert_eq!(decoded, guess);
                }
                Err(error) => {
                    assert_eq!(error, LinearCodeError::Uncorrectable);
                    assert!(ties.len() > 1);
                }
            }
        }
        assert_eq!(table.covering_radius(), farthest);
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(48))]

        #[test]
        fn proptest_enumeration_agrees_with_brute_force_over_gf2(matrix in matrix_of::<Zp2>(5, 8)) {
            check_against_enumeration(&matrix);
        }

        #[test]
        fn proptest_enumeration_agrees_with_brute_force_over_gf3(matrix in matrix_of::<Zp3>(4, 5)) {
            check_against_enumeration(&matrix);
        }

        #[test]
        fn proptest_enumeration_agrees_with_brute_force_over_gf7(matrix in matrix_of::<Zp7>(3, 4)) {
            check_against_enumeration(&matrix);
        }
    }

    #[test]
    fn test_enumeration_agrees_with_brute_force_over_an_extension_field() {
        let entries: Vec<Gf16> = [1, 0, 3, 0, 1, 9].map(Gf16::new).to_vec();
        check_against_enumeration(&Matrix::new(2, 3, &entries));
        let entries: Vec<Gf16> = [0, 3, 7, 12].map(Gf16::new).to_vec();
        check_against_enumeration(&Matrix::new(1, 4, &entries));
    }

    #[test]
    fn test_the_hamming_codes_have_their_known_parameters() {
        let binary = LinearCode::<Zp2>::hamming(3).unwrap();
        assert_eq!((binary.length(), binary.dimension()), (7, 4));
        // Column j is j + 1 in binary.
        let expected: Vec<Zp2> = [
            [0, 0, 0, 1, 1, 1, 1],
            [0, 1, 1, 0, 0, 1, 1],
            [1, 0, 1, 0, 1, 0, 1],
        ]
        .concat()
        .into_iter()
        .map(Zp2::new)
        .collect();
        assert_eq!(binary.parity_check(), &Matrix::new(3, 7, &expected));
        assert_eq!(binary.minimum_distance(1_000), Ok(3));
        assert_eq!(
            binary.weight_distribution(1_000),
            Ok(vec![1, 0, 0, 7, 7, 0, 0, 1])
        );

        for r in 2..=6 {
            let code = LinearCode::<Zp2>::hamming(r).unwrap();
            let n = (1 << r) - 1;
            assert_eq!((code.length(), code.dimension()), (n, n - r));
            assert_eq!(code.minimum_distance(100_000), Ok(3));
        }

        // (q^r - 1) / (q - 1) columns: 13 over GF(3), 8 and 57 over GF(7), 17 over GF(16).
        let ternary = LinearCode::<Zp3>::hamming(3).unwrap();
        assert_eq!((ternary.length(), ternary.dimension()), (13, 10));
        assert_eq!(ternary.minimum_distance(100_000), Ok(3));
        let septenary = LinearCode::<Zp7>::hamming(2).unwrap();
        assert_eq!((septenary.length(), septenary.dimension()), (8, 6));
        assert_eq!(septenary.minimum_distance(100_000), Ok(3));
        let wide = LinearCode::<Zp7>::hamming(3).unwrap();
        assert_eq!((wide.length(), wide.dimension()), (57, 54));
        assert_eq!(wide.minimum_distance(1_000_000), Ok(3));
        let hexadecimal = LinearCode::<Gf16>::hamming(2).unwrap();
        assert_eq!((hexadecimal.length(), hexadecimal.dimension()), (17, 15));
        assert_eq!(hexadecimal.minimum_distance(100_000), Ok(3));

        // A Hamming code is perfect: the balls of radius one tile the space.
        let table = ternary.syndrome_table(10_000).unwrap();
        assert_eq!(table.coset_weight_distribution(), vec![1, 26]);
        assert_eq!(table.covering_radius(), 1);
    }

    #[test]
    fn test_the_degenerate_hamming_codes() {
        // One projective point: the parity check [1], and the zero code.
        let point = LinearCode::<Zp7>::hamming(1).unwrap();
        assert_eq!((point.length(), point.dimension()), (1, 0));
        let empty = LinearCode::<Zp7>::hamming(0).unwrap();
        assert_eq!((empty.length(), empty.dimension()), (0, 0));
        // The field is not enumerated for r < 2, so a wide field serves too.
        let wide = LinearCode::<Goldilocks>::hamming(1).unwrap();
        assert_eq!((wide.length(), wide.dimension()), (1, 0));
    }

    #[test]
    fn test_a_family_past_the_length_limit_is_refused() {
        fn too_large<F: FiniteField>(cost: Option<u128>) -> Result<LinearCode<F>, LinearCodeError> {
            Err(LinearCodeError::TooLarge {
                cost,
                budget: MAX_FAMILY_LENGTH as u64,
            })
        }
        assert_eq!(LinearCode::<Zp2>::hamming(10).unwrap().length(), 1023);
        assert_eq!(LinearCode::<Zp2>::hamming(11), too_large(Some(2047)));
        assert_eq!(LinearCode::<Zp2>::hamming(200), too_large(None));
        assert_eq!(
            LinearCode::<Goldilocks>::hamming(2),
            too_large(Some(18446744069414584322))
        );
        assert_eq!(LinearCode::<Zp2>::simplex(11), too_large(Some(2047)));
        assert_eq!(LinearCode::<Zp2>::repetition(1025), too_large(Some(1025)));
        assert_eq!(
            LinearCode::<Zp2>::cyclic(1025, &polynomial(&[1, 1])),
            too_large(Some(1025))
        );
    }

    #[test]
    fn test_the_simplex_and_repetition_codes_have_their_known_parameters() {
        let simplex = LinearCode::<Zp2>::simplex(4).unwrap();
        assert_eq!((simplex.length(), simplex.dimension()), (15, 4));
        let mut constant_weight = vec![0; 16];
        (constant_weight[0], constant_weight[8]) = (1, 15);
        assert_eq!(simplex.weight_distribution(1_000), Ok(constant_weight));
        assert_eq!(simplex.minimum_distance(1_000), Ok(8));

        let ternary = LinearCode::<Zp3>::simplex(3).unwrap();
        assert_eq!((ternary.length(), ternary.dimension()), (13, 3));
        assert_eq!(ternary.minimum_distance(1_000), Ok(9));

        for n in [1, 2, 5, 9] {
            let repetition = LinearCode::<Zp7>::repetition(n).unwrap();
            assert_eq!((repetition.length(), repetition.dimension()), (n, 1));
            assert_eq!(repetition.minimum_distance(1_000), Ok(n));
            let mut expected = vec![0; n + 1];
            (expected[0], expected[n]) = (1, 6);
            assert_eq!(repetition.weight_distribution(1_000), Ok(expected));
        }
        // Over a wide field the distance of a repetition code needs no enumeration of scalars.
        let wide = LinearCode::<Goldilocks>::repetition(12).unwrap();
        assert_eq!(wide.minimum_distance(12), Ok(12));
    }

    #[test]
    fn test_the_golay_codes_have_their_known_parameters() {
        // x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1 divides x^23 - 1 over GF(2).
        let g = polynomial::<Zp2>(&[1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1]);
        let golay = LinearCode::cyclic(23, &g).unwrap();
        assert_eq!((golay.length(), golay.dimension()), (23, 12));
        assert_eq!(golay.minimum_distance(10_000), Ok(7));
        let mut expected = vec![0u64; 24];
        for (w, count) in [(0, 1), (7, 253), (8, 506), (11, 1288), (12, 1288)] {
            expected[w] = count;
            expected[23 - w] = count;
        }
        assert_eq!(golay.weight_distribution(4096), Ok(expected));
        // Perfect, with covering radius three.
        let table = golay.syndrome_table(1 << 20).unwrap();
        assert_eq!(table.coset_weight_distribution(), vec![1, 23, 253, 1771]);

        // x^5 + x^4 + 2x^3 + x^2 + 2 divides x^11 - 1 over GF(3).
        let g = polynomial::<Zp3>(&[2, 0, 1, 2, 1, 1]);
        let ternary = LinearCode::cyclic(11, &g).unwrap();
        assert_eq!((ternary.length(), ternary.dimension()), (11, 6));
        assert_eq!(ternary.minimum_distance(10_000), Ok(5));
        let mut expected = vec![0u64; 12];
        for (w, count) in [(0, 1), (5, 132), (6, 132), (8, 330), (9, 110), (11, 24)] {
            expected[w] = count;
        }
        assert_eq!(ternary.weight_distribution(729), Ok(expected));
        let table = ternary.syndrome_table(1 << 20).unwrap();
        assert_eq!(table.coset_weight_distribution(), vec![1, 22, 220]);
    }

    #[test]
    fn test_a_cyclic_code_multiplies_by_its_generator_polynomial() {
        let g = polynomial::<Zp2>(&[1, 1, 0, 1]);
        let code = LinearCode::cyclic(7, &g).unwrap();
        assert_eq!((code.length(), code.dimension()), (7, 4));
        // (1 + x^2)(1 + x + x^3) = 1 + x + x^2 + x^5.
        let codeword = code.encode(&[1, 0, 1, 0].map(Zp2::new)).unwrap();
        assert_eq!(codeword, [1, 1, 1, 0, 0, 1, 0].map(Zp2::new).to_vec());
        // A cyclic shift of a codeword is a codeword.
        let mut shifted = codeword.clone();
        shifted.rotate_right(1);
        assert!(code.is_codeword(&shifted).unwrap());

        assert_eq!(
            LinearCode::cyclic(7, &polynomial::<Zp2>(&[1, 1, 1])),
            Err(LinearCodeError::NotCyclic)
        );
        assert_eq!(
            LinearCode::cyclic(7, &polynomial::<Zp2>(&[])),
            Err(LinearCodeError::NotCyclic)
        );
        // x^n - 1 itself generates the zero code, and 1 the whole space.
        let zero = LinearCode::cyclic(3, &polynomial::<Zp7>(&[6, 0, 0, 1])).unwrap();
        assert_eq!(zero.dimension(), 0);
        let whole = LinearCode::cyclic(3, &polynomial::<Zp7>(&[1])).unwrap();
        assert_eq!(whole.dimension(), 3);
        assert_eq!(whole.minimum_distance(100), Ok(1));
    }

    #[test]
    fn test_the_minimum_distance_budget_is_a_typed_refusal_with_proven_bounds() {
        // A [6, 4] code over a 64-bit field: its two information sets hold four and two columns,
        // so the messages of weight one prove a distance of at least 2, and settling it at 3
        // would take the 2 * 6 * (q - 1) messages of weight two.
        let entries: Vec<Goldilocks> = [
            [1, 0, 0, 0, 1, 1],
            [0, 1, 0, 0, 1, 2],
            [0, 0, 1, 0, 1, 3],
            [0, 0, 0, 1, 1, 4],
        ]
        .concat()
        .into_iter()
        .map(Goldilocks::new)
        .collect();
        let code = LinearCode::from_generator(&Matrix::new(4, 6, &entries));
        let bounds = |lower_bound, upper_bound| {
            Err(LinearCodeError::BudgetExceeded {
                lower_bound,
                upper_bound,
            })
        };
        // Nothing enumerated: a nonzero codeword has a nonzero symbol, and a row has weight 3.
        assert_eq!(code.minimum_distance(0), bounds(1, 3));
        assert_eq!(code.minimum_distance(7), bounds(1, 3));
        // Eight codewords are the weight-one messages of both generators.
        assert_eq!(code.minimum_distance(8), bounds(2, 3));
        assert_eq!(code.minimum_distance(u64::MAX), bounds(2, 3));

        // Three disjoint information sets settle an MDS code at weight one.
        let entries: Vec<Goldilocks> = [[1, 0, 1, 1, 1, 1], [0, 1, 1, 2, 3, 4]]
            .concat()
            .into_iter()
            .map(Goldilocks::new)
            .collect();
        let mds = LinearCode::from_generator(&Matrix::new(2, 6, &entries));
        assert_eq!(mds.minimum_distance(6), Ok(5));
        assert_eq!(mds.minimum_distance(5), bounds(1, 5));
    }

    #[test]
    fn test_enumeration_over_budget_is_refused_before_it_starts() {
        let code = LinearCode::<Zp2>::hamming(5).unwrap();
        // 2^26 codewords.
        assert_eq!(
            code.weight_distribution(1 << 20),
            Err(LinearCodeError::TooLarge {
                cost: Some(1 << 26),
                budget: 1 << 20
            })
        );
        // 2^5 syndromes, each extended at 31 positions.
        assert_eq!(
            code.syndrome_table(1023),
            Err(LinearCodeError::TooLarge {
                cost: Some(1024),
                budget: 1023
            })
        );
        assert_eq!(code.syndrome_table(1024).unwrap().num_cosets(), 32);

        // Over a 64-bit field one parity check already means 2^64 syndromes.
        let wide = LinearCode::<Goldilocks>::repetition(3).unwrap();
        assert!(matches!(
            wide.dual().syndrome_table(u64::MAX),
            Err(LinearCodeError::TooLarge { .. })
        ));
        // And one generator row q codewords, which a budget below q refuses.
        assert_eq!(
            wide.weight_distribution(1 << 20),
            Err(LinearCodeError::TooLarge {
                cost: Some(18446744069414584321),
                budget: 1 << 20
            })
        );
    }

    #[test]
    fn test_the_zero_code_and_the_whole_space() {
        let zero = LinearCode::<Zp7>::from_generator(&Matrix::zero(2, 3));
        assert_eq!((zero.length(), zero.dimension()), (3, 0));
        assert_eq!(zero.parity_check(), &Matrix::identity(3));
        assert_eq!(zero.encode(&[]), Ok(vec![Zp7::new(0); 3]));
        assert_eq!(zero.unencode(&[Zp7::new(0); 3]), Ok(vec![]));
        assert_eq!(
            zero.minimum_distance(100),
            Err(LinearCodeError::NoNonzeroCodeword)
        );
        assert_eq!(zero.weight_distribution(0), Ok(vec![1, 0, 0, 0]));
        let table = zero.syndrome_table(10_000).unwrap();
        assert_eq!((table.num_cosets(), table.covering_radius()), (343, 3));

        let whole = zero.dual();
        assert_eq!((whole.length(), whole.dimension()), (3, 3));
        assert_eq!(whole.parity_check().shape(), (0, 3));
        assert_eq!(whole.syndrome(&[Zp7::new(5); 3]), Ok(vec![]));
        assert_eq!(whole.minimum_distance(100), Ok(1));
        let table = whole.syndrome_table(1).unwrap();
        assert_eq!((table.num_cosets(), table.covering_radius()), (1, 0));
        let word = [3, 0, 6].map(Zp7::new);
        assert_eq!(table.decode(&word).unwrap().codeword, word.to_vec());
    }

    #[test]
    fn test_the_errors_display() {
        let errors = [
            LinearCodeError::WrongLength {
                expected: 4,
                actual: 5,
            },
            LinearCodeError::NotACodeword,
            LinearCodeError::NoNonzeroCodeword,
            LinearCodeError::NotEnumerable,
            LinearCodeError::TooLarge {
                cost: Some(9),
                budget: 8,
            },
            LinearCodeError::TooLarge {
                cost: None,
                budget: 8,
            },
            LinearCodeError::BudgetExceeded {
                lower_bound: 2,
                upper_bound: 3,
            },
            LinearCodeError::NotCyclic,
            LinearCodeError::Uncorrectable,
        ];
        for error in errors {
            assert!(!error.to_string().is_empty());
        }
    }
}
