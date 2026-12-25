//! The radical of a zero-dimensional ideal over a finite field, and whether such an ideal is
//! radical (#2354).
//!
//! For a zero-dimensional `I ⊆ k[x_1, …, x_n]`, each elimination ideal `I ∩ k[x_i]` is generated
//! by one nonzero polynomial `m_i`, the minimal polynomial of multiplication by `x_i` on `k[x]/I`.
//! With `s_i` its squarefree part,
//!
//! ```text
//! √I = I + ⟨s_1(x_1), …, s_n(x_n)⟩.
//! ```
//!
//! *The right side is inside `√I`*: `m_i` divides a power of `s_i`, so that power is in `I`.
//! *The right side is radical*: Seidenberg's Lemma 92 says a zero-dimensional ideal that holds,
//! for every variable, a univariate polynomial `g` with `gcd(g, g') = 1` is radical. A finite
//! field is perfect, and over a perfect field a squarefree polynomial has `gcd(g, g') = 1`: an
//! irreducible factor `q` of `g` divides `g'` only if it divides `q'`, so only if `q' = 0`, so
//! only if `q` is a polynomial in `x^p`, and over a perfect field such a polynomial is a `p`-th
//! power and not irreducible.
//!
//! The same lemma decides radicality without a second basis: `I` is radical exactly when every
//! `m_i` is squarefree. If each is, the lemma applies to `I` itself; if `I` is radical then
//! `s_i ∈ √I = I`, so `m_i` divides `s_i`.
//!
//! What characteristic `p` asks of the squarefree part is that it be the product of **every**
//! distinct irreducible factor. `m / gcd(m, m')` drops each factor whose multiplicity `p` divides,
//! and is the constant 1 on `x^p − a`. [`MultivariatePolynomial::squarefree_part`] takes the
//! `p`-th root of what the derivative cannot see, with each coefficient's root `c^(q/p)`, and is
//! what is called here.

use std::fmt::{Display, Formatter};

use crate::{
    grobner::{
        classify_ideal, f4_with_options, F4Error, F4Options, FglmError, FglmOptions, IdealClass,
        QuotientAlgebra, SpectralError, SpectralOptions,
    },
    KnownOrder, Monomial, MonomialOrder, MultivariatePolynomial, Polynomial,
};

const GREVLEX: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// The limits a radical computation runs under: one set for each stage.
///
/// The default is each stage's own default, which admits a quotient `k[x]/I` of dimension up to
/// [`SpectralOptions::max_dimension`] (128). Raise that, and the workspace and work limits beside
/// it, for a larger ideal: the minimal polynomials cost `O(D²)` cells and `O(D³)` field
/// operations per variable at quotient dimension `D`.
#[derive(Clone, Debug, Default)]
pub struct RadicalOptions {
    /// For the grevlex basis of the input and the basis of the result.
    pub f4: F4Options,
    /// For the multiplication operators of `k[x]/I`.
    pub fglm: FglmOptions,
    /// For each variable's minimal polynomial.
    pub spectral: SpectralOptions,
}

/// Why a radical computation returned no answer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RadicalError {
    /// The ideal is not zero-dimensional, the zero ideal included. No limit can be raised to
    /// change that; the radical of a positive-dimensional ideal is not computed by this module.
    PositiveDimensional,
    /// A Gröbner basis computation crossed a limit in [`RadicalOptions::f4`].
    Grobner(F4Error),
    /// Building the quotient algebra crossed a limit in [`RadicalOptions::fglm`].
    Fglm(FglmError),
    /// A minimal polynomial crossed a limit in [`RadicalOptions::spectral`].
    Spectral(SpectralError),
}

impl Display for RadicalError {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::PositiveDimensional => write!(
                f,
                "the ideal is not zero-dimensional, and only a zero-dimensional radical is computed"
            ),
            Self::Grobner(e) => write!(f, "the Gröbner basis could not be computed: {}", e),
            Self::Fglm(e) => write!(f, "the quotient algebra could not be built: {}", e),
            Self::Spectral(e) => write!(f, "a minimal polynomial could not be computed: {}", e),
        }
    }
}

impl std::error::Error for RadicalError {}

impl From<F4Error> for RadicalError {
    fn from(e: F4Error) -> Self {
        Self::Grobner(e)
    }
}

impl From<FglmError> for RadicalError {
    fn from(e: FglmError) -> Self {
        match e {
            FglmError::PositiveDimensional => Self::PositiveDimensional,
            e => Self::Fglm(e),
        }
    }
}

impl From<SpectralError> for RadicalError {
    fn from(e: SpectralError) -> Self {
        Self::Spectral(e)
    }
}

/// The radical `√I = {f : f^k ∈ I for some k}` of a zero-dimensional ideal, as a reduced Gröbner
/// basis under `order`.
///
/// `√I` is the ideal of every polynomial that vanishes on the points of `V(I)` over the algebraic
/// closure, so `k[x]/√I` has one dimension for each point. The radical of the unit ideal is the
/// unit ideal. An ideal that is already radical comes back as its own reduced basis.
///
/// Adjoins the squarefree part of each variable's elimination polynomial, which is exact over a
/// finite field in every characteristic; see the [module](self) for the argument.
///
/// ```
/// use zeebra::{fields::Zp2, grobner::{radical_zero_dimensional, RadicalOptions}};
/// use zeebra::{MonomialOrder, MultivariatePolynomial};
///
/// let parse = |text| MultivariatePolynomial::<2, Zp2>::parse(text, ["x", "y"]).unwrap();
/// // Over GF(2), x^2 + 1 = (x + 1)^2 has derivative zero, and y^2 + x = y^2 + 1 on x = 1.
/// let ideal = [parse("x^2+1"), parse("y^2+x")];
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let radical = radical_zero_dimensional(&ideal, order, &RadicalOptions::default()).unwrap();
/// assert_eq!(radical, vec![parse("x+1"), parse("y+1")]);
/// ```
///
/// # Errors
/// [`RadicalError::PositiveDimensional`] if the ideal is not zero-dimensional, and otherwise the
/// stage whose limit in `options` was crossed.
pub fn radical_zero_dimensional<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    order: MonomialOrder,
    options: &RadicalOptions,
) -> Result<Vec<MultivariatePolynomial<N, F>>, RadicalError> {
    let (basis, _) = f4_with_options(generators, GREVLEX, &options.f4)?;
    let repeated = squarefree_parts_of_repeated_eliminants(&basis, options)?;
    if repeated.is_empty() && order == GREVLEX {
        return Ok(basis);
    }
    let together: Vec<_> = basis.into_iter().chain(repeated).collect();
    let (radical, _) = f4_with_options(&together, order, &options.f4)?;
    Ok(radical)
}

/// Whether a zero-dimensional ideal is radical: whether it equals its radical, which is whether
/// every point of `V(I)` over the algebraic closure is a simple one.
///
/// Decided from the elimination polynomials alone: the ideal is radical exactly when each
/// variable's is squarefree, so no basis of the radical is computed. The unit ideal is radical.
///
/// ```
/// use zeebra::{fields::Zp32003, grobner::{is_radical_zero_dimensional, RadicalOptions}};
/// use zeebra::MultivariatePolynomial;
///
/// let parse = |text| MultivariatePolynomial::<2, Zp32003>::parse(text, ["x", "y"]).unwrap();
/// let options = RadicalOptions::default();
/// // Two simple points, and then one of them doubled.
/// assert!(is_radical_zero_dimensional(&[parse("x^2-1"), parse("y-x")], &options).unwrap());
/// let doubled = [parse("x^2-1"), parse("y^2-2*x*y+x^2")];
/// assert!(!is_radical_zero_dimensional(&doubled, &options).unwrap());
/// ```
///
/// # Errors
/// As [`radical_zero_dimensional`].
pub fn is_radical_zero_dimensional<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    options: &RadicalOptions,
) -> Result<bool, RadicalError> {
    let (basis, _) = f4_with_options(generators, GREVLEX, &options.f4)?;
    Ok(squarefree_parts_of_repeated_eliminants(&basis, options)?.is_empty())
}

/// For each variable whose elimination polynomial has a repeated factor, that polynomial's
/// squarefree part, in the variable. Empty exactly when the ideal `basis` generates is radical.
///
/// `basis` must be a grevlex Gröbner basis.
fn squarefree_parts_of_repeated_eliminants<const N: usize, F: KnownOrder>(
    basis: &[MultivariatePolynomial<N, F>],
    options: &RadicalOptions,
) -> Result<Vec<MultivariatePolynomial<N, F>>, RadicalError> {
    match classify_ideal(basis, GREVLEX) {
        IdealClass::Unit => return Ok(Vec::new()),
        IdealClass::PositiveDimensional => return Err(RadicalError::PositiveDimensional),
        IdealClass::ZeroDimensional => {}
    }
    let algebra = QuotientAlgebra::new(basis, GREVLEX, &options.fglm)?;
    let mut parts = Vec::new();
    for variable in 0..N {
        let (minimal, _) = algebra.variable_minimal_polynomial(variable, &options.spectral)?;
        let powers = (0u32..).zip(minimal.coefficients().iter().copied());
        let eliminant = in_variable::<1, F>(powers, 0);
        let squarefree = eliminant
            .squarefree_part()
            .expect("a minimal polynomial is not zero");
        if squarefree.degree() < eliminant.degree() {
            let powers = squarefree
                .terms()
                .iter()
                .map(|(m, c)| (m.exponents()[0], *c));
            parts.push(in_variable(powers, variable));
        }
    }
    Ok(parts)
}

/// The polynomial in `x_variable` alone with these `(power, coefficient)` terms.
fn in_variable<const N: usize, F: KnownOrder>(
    powers: impl Iterator<Item = (u32, F)>,
    variable: usize,
) -> MultivariatePolynomial<N, F> {
    let terms: Vec<(Monomial<N>, F)> = powers
        .map(|(power, c)| (Monomial::univariate(variable, power), c))
        .collect();
    MultivariatePolynomial::new(&terms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        fields::{
            Bn254Fr, ExtensionFieldElement, Gf13Pow4, Gf16, Gf256, IrreduciblePolynomial,
            PrimeFieldElement32, Zp18446744069414584321, Zp2, Zp32003, Zp7,
        },
        grobner::{f4, ideals_equal, is_subideal, radical_contains, QuotientBasis},
        FiniteField,
    };

    type Zp3 = PrimeFieldElement32<3>;

    /// x^2 + 1, irreducible over GF(3): the splitting field for the GF(3) point counts.
    struct X2Plus1;
    impl IrreduciblePolynomial<3, 2> for X2Plus1 {
        const COEFFICIENTS: [u64; 2] = [1, 0];
    }
    type Gf9 = ExtensionFieldElement<3, 2, X2Plus1>;

    const NAMES: [&str; 3] = ["x", "y", "z"];

    /// `text` as a polynomial, or as the product of its factors where it has ` * ` between them:
    /// the parser takes no parentheses.
    fn parse<const N: usize, F: FiniteField>(text: &str) -> MultivariatePolynomial<N, F> {
        let names = std::array::from_fn::<_, N, _>(|i| NAMES[i]);
        text.split(" * ")
            .map(|factor| MultivariatePolynomial::parse(factor, names).unwrap())
            .fold(MultivariatePolynomial::one(), |product, factor| {
                &product * &factor
            })
    }

    fn ideal<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, F>> {
        texts.iter().map(|t| parse(t)).collect()
    }

    fn basis<const N: usize, F: FiniteField>(texts: &[&str]) -> Vec<MultivariatePolynomial<N, F>> {
        f4(&ideal::<N, F>(texts), GREVLEX).unwrap()
    }

    /// Limits wide enough for every case here; the largest quotient has dimension 351.
    fn options() -> RadicalOptions {
        RadicalOptions {
            spectral: SpectralOptions {
                max_dimension: 512,
                ..SpectralOptions::default()
            },
            ..RadicalOptions::default()
        }
    }

    fn radical<const N: usize, F: KnownOrder>(
        generators: &[MultivariatePolynomial<N, F>],
    ) -> Vec<MultivariatePolynomial<N, F>> {
        radical_zero_dimensional(generators, GREVLEX, &options()).unwrap()
    }

    fn quotient_dimension<const N: usize, F: FiniteField>(
        basis: &[MultivariatePolynomial<N, F>],
    ) -> usize {
        QuotientBasis::new(basis, GREVLEX, usize::MAX)
            .unwrap()
            .dimension()
    }

    // Every `(N, F)` pair these tests name is one more copy of the engines in the test binary,
    // whose build is near CI's memory limit. So one-variable ideals are written in two variables
    // with `y` adjoined, three variables are used over three fields only, and the check that
    // needs a ring one variable wider is kept to the fields listed at its callers.

    /// What the definition asks of `radical` as the radical of `generators`, short of a power of
    /// each member lying in the ideal: it contains the ideal, is radical, and is its own radical.
    fn assert_contains_and_is_radical<const N: usize, F: KnownOrder>(
        generators: &[MultivariatePolynomial<N, F>],
        radical: &[MultivariatePolynomial<N, F>],
    ) {
        let contained = is_subideal(generators, radical, &F4Options::default());
        assert_eq!(contained, Ok(true), "I ⊆ √I");
        assert_eq!(is_radical_zero_dimensional(radical, &options()), Ok(true));
        assert_eq!(self::radical(radical), radical, "the radical is idempotent");
    }

    /// The rest of the definition, by the Rabinowitsch test of #2353: every element of `radical`
    /// has a power in the ideal. `M` is `N + 1`.
    fn assert_is_the_radical<const N: usize, const M: usize, F: KnownOrder>(
        generators: &[MultivariatePolynomial<N, F>],
        radical: &[MultivariatePolynomial<N, F>],
    ) {
        assert_contains_and_is_radical(generators, radical);
        for g in radical {
            let inside = radical_contains::<N, M, F>(generators, g, &F4Options::default());
            assert_eq!(inside, Ok(true), "{} has no power in the ideal", g);
        }
    }

    /// The number of common zeros of `generators` in `F^2`, by trying every point.
    fn points_in_the_plane<F: KnownOrder>(generators: &[MultivariatePolynomial<2, F>]) -> usize {
        let elements: Vec<F> = (0..).map_while(F::element_at).collect();
        elements
            .iter()
            .flat_map(|x| elements.iter().map(move |y| [*x, *y]))
            .filter(|point| generators.iter().all(|g| g.eval(point).is_zero()))
            .count()
    }

    #[test]
    fn test_x_to_the_p_minus_a_is_a_pth_power_of_a_linear_polynomial() {
        // GF(2): x^2 + 1 = (x + 1)^2. GF(3): x^3 - 2 = (x - 2)^3. Both derivatives are zero.
        assert_eq!(
            radical(&ideal::<2, Zp2>(&["x^2+1", "y"])),
            basis(&["x+1", "y"])
        );
        assert_eq!(
            radical(&ideal::<2, Zp3>(&["x^3-2", "y"])),
            basis(&["x-2", "y"])
        );
        assert_eq!(
            radical(&ideal::<2, Zp7>(&["x^7-3", "y"])),
            basis(&["x-3", "y"])
        );
        assert_eq!(
            radical(&ideal::<2, Zp2>(&["x^8+1", "y"])),
            basis(&["x+1", "y"])
        );
    }

    /// Over an extension the root of `x^p - a` is `a^(q/p)`, which is not `a`.
    #[test]
    fn test_x_to_the_p_minus_a_takes_the_pth_root_of_a_in_an_extension() {
        fn check<F: KnownOrder>(a: &str, p: u128) {
            let (x, y) = (parse::<2, F>("x"), parse::<2, F>("y"));
            let a = parse::<2, F>(a);
            let power = (1..p).fold(x.clone(), |acc, _| &acc * &x);
            let found = radical(&[power - a.clone(), y.clone()]);
            assert_eq!(found.len(), 2, "{:?}", found);
            assert_eq!(found[1], y);
            let root = x.clone() - found[0].clone();
            assert!(root.is_constant(), "the radical is x - r, y: {}", found[0]);
            assert_ne!(
                root, a,
                "a root that is a itself proves nothing about the p-th root"
            );
            assert_eq!((1..p).fold(root.clone(), |acc, _| &acc * &root), a);
        }
        check::<Gf256>("87", 2);
        check::<Gf13Pow4>("170", 13);
        check::<Gf9>("5", 3);
    }

    #[test]
    fn test_inseparable_looking_inputs_in_small_characteristic() {
        // (x^2 + x + 1)^2 over GF(2), and (x - 1)^6 over GF(3) written in x^3.
        assert_eq!(
            radical(&ideal::<2, Zp2>(&["x^4+x^2+1", "y"])),
            basis(&["x^2+x+1", "y"])
        );
        assert_eq!(
            radical(&ideal::<2, Zp3>(&["x^6+x^3+1", "y"])),
            basis(&["x-1", "y"])
        );
        // x^2*(x + 1)^3 over GF(2): the derivative sees one factor and not the other.
        assert_eq!(
            radical(&ideal::<2, Zp2>(&["x^5+x^4+x^3+x^2", "y"])),
            basis(&["x^2+x", "y"])
        );
        // Frobenius in every generator: (x + y)^2, (y + 1)^4 over GF(2); (x - y)^3, y^3 - 1.
        let two = ideal::<2, Zp2>(&["x^2+y^2", "y^4+1"]);
        assert_eq!(radical(&two), basis(&["x+1", "y+1"]));
        assert_is_the_radical::<2, 3, _>(&two, &radical(&two));
        let three = ideal::<2, Zp3>(&["x^3-y^3", "y^3-1"]);
        assert_eq!(radical(&three), basis(&["x-1", "y-1"]));
        assert_is_the_radical::<2, 3, _>(&three, &radical(&three));
        // The field equations look inseparable and are not: x^p - x has derivative -1.
        let every_point = ideal::<2, Zp3>(&["x^3-x", "y^3-y"]);
        assert_eq!(
            is_radical_zero_dimensional(&every_point, &options()),
            Ok(true)
        );
        assert_eq!(radical(&every_point), basis(&["x^3-x", "y^3-y"]));
    }

    #[test]
    fn test_a_radical_ideal_comes_back_as_the_same_ideal() {
        fn check<const N: usize, F: KnownOrder>(texts: &[&str]) {
            let generators = ideal::<N, F>(texts);
            assert_eq!(
                is_radical_zero_dimensional(&generators, &options()),
                Ok(true),
                "{:?}",
                texts
            );
            let found = radical(&generators);
            assert_eq!(found, basis::<N, F>(texts));
            assert_eq!(
                ideals_equal(&found, &generators, &F4Options::default()),
                Ok(true)
            );
        }
        check::<2, Zp2>(&["x^2+x+1", "y^2+y+x"]);
        check::<2, Zp3>(&["x^2+1", "y^2-x"]);
        check::<3, Zp32003>(&["x^2-2", "y^2-x*y+3", "z-x*y"]);
        check::<2, Zp18446744069414584321>(&["x^3-x-1", "y^2-x"]);
        check::<2, Bn254Fr>(&["x^2-5", "y^3-x*y-7"]);
        check::<2, Gf256>(&["x^2+x+87", "y^3+131*x"]);
        check::<2, Gf13Pow4>(&["x^2-170", "y^2-x-14"]);
    }

    #[test]
    fn test_the_result_is_the_reduced_basis_under_the_order_asked_for() {
        let lex = MonomialOrder::Lexicographic;
        for texts in [&["x^2-y", "y^2-1"][..], &["x-y * x-y * x+y", "y^3-y^2"][..]] {
            let generators = ideal::<2, Zp32003>(texts);
            let under_lex = radical_zero_dimensional(&generators, lex, &options()).unwrap();
            assert_eq!(under_lex, f4(&radical(&generators), lex).unwrap());
        }
    }

    /// The quotient by the radical has one dimension for each point over the algebraic closure,
    /// counted here by enumerating a field every coordinate lies in.
    #[test]
    fn test_the_quotient_dimension_is_the_number_of_points_over_a_splitting_field() {
        fn check<F: KnownOrder, E: KnownOrder>(
            texts: &[&str],
            points: usize,
        ) -> [Vec<MultivariatePolynomial<2, F>>; 2] {
            let generators = ideal::<2, F>(texts);
            let found = radical(&generators);
            assert_eq!(points_in_the_plane(&ideal::<2, E>(texts)), points);
            assert_eq!(quotient_dimension(&found), points, "{:?}", texts);
            assert!(quotient_dimension(&basis::<2, F>(texts)) > points);
            assert_contains_and_is_radical(&generators, &found);
            [generators, found]
        }
        let with_powers = |[generators, found]: [Vec<_>; 2]| {
            assert_is_the_radical::<2, 3, Zp2>(&generators, &found)
        };
        // x in {0, w, w^2} in GF(4); y^2 + y = x has two roots each, in GF(4) or GF(16).
        with_powers(check::<Zp2, Gf16>(
            &["x * x^2+x+1 * x^2+x+1", "y^2+y+x * y^2+y+x"],
            6,
        ));
        // x in {0, 1}; y^4 + y splits over GF(4) and y^4 + y + 1 is irreducible, with roots in GF(16).
        with_powers(check::<Zp2, Gf16>(&["x^4+x^2", "y^8+y^2+x^2"], 8));
        // x in {1, i, -i}; each is a square in GF(9).
        check::<Zp3, Gf9>(&["x-1 * x^6+1", "y^2-x * y^2-x"], 6);
        // (x^3 - x)^3 and (y^2 + y + x)^3: two, one and two roots in y over x = 0, 1, 2.
        check::<Zp3, Gf9>(&["x^9-x^3", "y^6+y^3+x^3"], 5);
        // Coefficients outside the prime field, where the p-th root of a coefficient moves it.
        let [generators, found] = check::<Gf256, Gf256>(&["x^2+87 * x^2+5", "y^2+x * y^2+1"], 4);
        assert_is_the_radical::<2, 3, _>(&generators, &found);
        check::<Gf9, Gf9>(&["x^3-5 * x-1 * x-1", "y^3-x"], 2);
    }

    #[test]
    fn test_a_positive_dimensional_ideal_is_refused() {
        let curve = ideal::<2, Zp32003>(&["x*y", "x^2"]);
        let zero: [MultivariatePolynomial<2, Zp32003>; 0] = [];
        for generators in [&curve[..], &zero[..], &ideal(&["0"])[..]] {
            assert_eq!(
                radical_zero_dimensional(generators, GREVLEX, &options()),
                Err(RadicalError::PositiveDimensional)
            );
            assert_eq!(
                is_radical_zero_dimensional(generators, &options()),
                Err(RadicalError::PositiveDimensional)
            );
        }
    }

    #[test]
    fn test_the_unit_ideal_is_its_own_radical() {
        let unit = ideal::<2, Zp2>(&["x^2+1", "x+y^2", "y"]);
        assert_eq!(radical(&unit), basis(&["1"]));
        assert_eq!(is_radical_zero_dimensional(&unit, &options()), Ok(true));
    }

    #[test]
    fn test_a_limit_stops_with_the_stage_that_crossed_it() {
        let generators = ideal::<2, Zp32003>(&["x^3", "y^2"]);
        let spectral = SpectralOptions {
            max_dimension: 5,
            ..SpectralOptions::default()
        };
        let narrow = RadicalOptions {
            spectral,
            ..RadicalOptions::default()
        };
        let refused = Err(RadicalError::Spectral(SpectralError::DimensionExceeded {
            dimension: 6,
            limit: 5,
        }));
        assert_eq!(
            radical_zero_dimensional(&generators, GREVLEX, &narrow),
            refused
        );
        assert_eq!(
            is_radical_zero_dimensional(&generators, &narrow),
            refused.map(|_| false)
        );

        let fglm = FglmOptions {
            max_quotient_dimension: 5,
            ..FglmOptions::default()
        };
        let narrow = RadicalOptions {
            fglm,
            ..RadicalOptions::default()
        };
        assert_eq!(
            radical_zero_dimensional(&generators, GREVLEX, &narrow),
            Err(RadicalError::Fglm(FglmError::QuotientDimensionExceeded {
                limit: 5
            }))
        );
    }

    /// One case of `radical_reference.txt`.
    #[derive(Default)]
    struct Case {
        field: String,
        variables: usize,
        ideal: Vec<String>,
        radical: Vec<String>,
        is_radical: bool,
        dimension: usize,
        radical_dimension: usize,
    }

    fn cases() -> Vec<Case> {
        let list = |value: &str| value.split(", ").map(str::to_owned).collect::<Vec<_>>();
        let mut cases = Vec::new();
        for block in include_str!("radical_reference.txt").split("\n\n").skip(1) {
            let mut case = Case::default();
            for line in block.lines() {
                let (key, value) = line.split_once(" = ").expect("key = value");
                match key {
                    "field" => case.field = value.to_owned(),
                    "variables" => case.variables = list(value).len(),
                    "ideal" => case.ideal = list(value),
                    "radical" => case.radical = list(value),
                    "is-radical" => case.is_radical = value == "1",
                    "dimension" => case.dimension = value.parse().unwrap(),
                    "radical-dimension" => case.radical_dimension = value.parse().unwrap(),
                    "shape" | "oracle" => {}
                    other => panic!("unknown key {}", other),
                }
            }
            cases.push(case);
        }
        cases
    }

    fn replay<const N: usize, F: KnownOrder>(
        case: &Case,
    ) -> [Vec<MultivariatePolynomial<N, F>>; 2] {
        let texts = |list: &[String]| list.iter().map(|t| parse::<N, F>(t)).collect::<Vec<_>>();
        let generators = texts(&case.ideal);
        let expected = f4(&texts(&case.radical), GREVLEX).unwrap();
        let found = radical(&generators);
        assert_eq!(found, expected, "{} {:?}", case.field, case.ideal);
        assert_eq!(
            is_radical_zero_dimensional(&generators, &options()),
            Ok(case.is_radical)
        );
        let grevlex = f4(&generators, GREVLEX).unwrap();
        assert_eq!(quotient_dimension(&grevlex), case.dimension);
        assert_eq!(quotient_dimension(&found), case.radical_dimension);
        assert_contains_and_is_radical(&generators, &found);
        [generators, found]
    }

    /// [`replay`], and the Rabinowitsch test on what it found. `M` is `N + 1`.
    fn replay_with_powers<const N: usize, const M: usize, F: KnownOrder>(case: &Case) {
        let [generators, found] = replay::<N, F>(case);
        assert_is_the_radical::<N, M, F>(&generators, &found);
    }

    /// Singular's `radical` through Sage 10.10, and Sage's own elimination and squarefree parts
    /// over the two primes `primdec.lib` refuses; `tools/reference/2354-radical.sage` wrote the
    /// file.
    #[test]
    fn test_radicals_agree_with_singular_and_sage() {
        let cases = cases();
        assert_eq!(cases.len(), 40);
        let mut fields = std::collections::BTreeSet::new();
        for case in &cases {
            fields.insert(case.field.as_str());
            match (case.field.as_str(), case.variables) {
                ("2", 2) => replay_with_powers::<2, 3, Zp2>(case),
                ("2", 3) => drop(replay::<3, Zp2>(case)),
                ("3", 2) => replay_with_powers::<2, 3, Zp3>(case),
                ("3", 3) => drop(replay::<3, Zp3>(case)),
                ("7", 2) => drop(replay::<2, Zp7>(case)),
                ("32003", 2) => replay_with_powers::<2, 3, Zp32003>(case),
                ("32003", 3) => replay_with_powers::<3, 4, Zp32003>(case),
                ("18446744069414584321", 2) => drop(replay::<2, Zp18446744069414584321>(case)),
                ("2^8", 2) => replay_with_powers::<2, 3, Gf256>(case),
                ("13^4", 2) => drop(replay::<2, Gf13Pow4>(case)),
                (bn254, 2) if bn254.len() == 77 => drop(replay::<2, Bn254Fr>(case)),
                other => panic!("no ring for {:?}", other),
            }
        }
        assert_eq!(fields.len(), 8);
        assert!(cases.iter().any(|case| case.is_radical));
        assert!(cases.iter().any(|case| !case.is_radical));
    }
}
