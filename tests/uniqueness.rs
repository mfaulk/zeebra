//! Witness uniqueness over ACIR, R1CS and CCS, against exhaustive search over a small field.

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    acir::Acir,
    ccs::{Ccs, SparseMatrix, Term},
    fields::{BabyBear, Bn254Fr, PrimeFieldElement32, Zp7},
    grobner::{F4Options, SolveOptions},
    r1cs::{Expansion, ImportLimits, R1cs},
    uniqueness::{forced_wires, unique_at, unique_everywhere, Uniqueness, UniquenessError},
    FiniteField, KnownOrder, Monomial, MultivariatePolynomial, One, Zero,
};

type Zp11 = PrimeFieldElement32<11>;

const IS_ZERO: &str = include_str!("fixtures/acir/is_zero.acir");
const IS_ZERO_BUG: &str = include_str!("fixtures/acir/is_zero_bug.acir");

fn acir<const N: usize, F: KnownOrder>(text: &str) -> Expansion<N, F> {
    let circuit = Acir::<F>::parse(text, &ImportLimits::default()).unwrap();
    circuit.ccs().expand::<N>().unwrap()
}

fn at<const N: usize, const M: usize, F: KnownOrder>(
    expansion: &Expansion<N, F>,
    inputs: &[u32],
    wire: u32,
    witness: &[F; N],
) -> Uniqueness<N, F> {
    let mut rng = StdRng::seed_from_u64(1368);
    let options = SolveOptions::default();
    unique_at::<N, M, F, _>(expansion, inputs, wire, witness, &options, &mut rng).unwrap()
}

/// The one-row system `p = 0` in `N` variables, as an expansion.
fn one_row<const N: usize>(text: &str, names: [&str; N]) -> Expansion<N, Zp7> {
    // An empty system, for its variable map.
    let ccs = Ccs::<Zp7>::new(0, N + 1, vec![], vec![]).unwrap();
    let mut expansion = ccs.expand::<N>().unwrap();
    expansion.polynomials = vec![MultivariatePolynomial::parse(text, names).unwrap()];
    expansion
}

fn points<const N: usize>(expansion: &Expansion<N, Zp7>) -> Vec<[Zp7; N]> {
    (0..7u64.pow(N as u32))
        .map(|index| std::array::from_fn(|i| Zp7::new(index / 7u64.pow(i as u32) % 7)))
        .filter(|point| {
            expansion
                .polynomials
                .iter()
                .all(|p| p.eval(point).is_zero())
        })
        .collect()
}

/// Every verdict at every solution, against the solutions that agree with it on the inputs.
fn agrees_with_search<const N: usize, const M: usize>(expansion: &Expansion<N, Zp7>, input: u32) {
    let solutions = points(expansion);
    let fixed = input as usize - 1;
    for witness in &solutions {
        for wire in 1..=N as u32 {
            let w = wire as usize - 1;
            let another = |p: &&[Zp7; N]| p[fixed] == witness[fixed] && p[w] != witness[w];
            let exists = solutions.iter().any(|p| another(&p));
            match at::<N, M, _>(expansion, &[input], wire, witness) {
                Uniqueness::Forced | Uniqueness::ForcedOverField => assert!(!exists),
                Uniqueness::Another(point) => {
                    assert!(solutions.contains(&point) && another(&&point))
                }
                // Allowed when no solution exists over the field, or the slices missed it.
                Uniqueness::Undecided => {}
            }
        }
    }
}

#[test]
fn test_verdicts_agree_with_exhaustive_search() {
    agrees_with_search::<4, 5>(&acir(IS_ZERO), 1);
    agrees_with_search::<3, 4>(&acir(IS_ZERO_BUG), 1);
    agrees_with_search::<2, 3>(&one_row("y^2-x", ["x", "y"]), 1);
    agrees_with_search::<2, 3>(&one_row("y^3-x*y", ["x", "y"]), 1);
}

#[test]
fn test_the_missing_constraint_gives_another_output() {
    let seven = Bn254Fr::new(7);
    let inverse = seven.inverse();
    let (zero, one) = (Bn254Fr::zero(), Bn254Fr::one());

    // x, out, inverse, t.
    let sound = acir::<4, Bn254Fr>(IS_ZERO);
    let witness = [seven, zero, inverse, zero];
    assert_eq!(at::<4, 5, _>(&sound, &[1], 2, &witness), Uniqueness::Forced);
    // At zero the output is still forced, and the hint is free.
    let witness = [zero, one, zero, one];
    assert_eq!(at::<4, 5, _>(&sound, &[1], 2, &witness), Uniqueness::Forced);
    assert!(matches!(
        at::<4, 5, _>(&sound, &[1], 3, &witness),
        Uniqueness::Another(_)
    ));

    let bug = acir::<3, Bn254Fr>(IS_ZERO_BUG);
    let witness = [seven, zero, inverse];
    let Uniqueness::Another(point) = at::<3, 4, _>(&bug, &[1], 2, &witness) else {
        panic!("the output is free");
    };
    assert_eq!(point[0], seven);
    assert_ne!(point[1], zero);
    assert!(bug.polynomials.iter().all(|p| p.eval(&point).is_zero()));
}

#[test]
fn test_every_input_at_once() {
    let options = F4Options::default();
    let sound = acir::<4, Bn254Fr>(IS_ZERO);
    let bug = acir::<3, Bn254Fr>(IS_ZERO_BUG);
    assert_eq!(
        unique_everywhere::<4, 8, _>(&sound, &[1], 2, &options),
        Ok(true)
    );
    // The hint is free at x = 0.
    assert_eq!(
        unique_everywhere::<4, 8, _>(&sound, &[1], 3, &options),
        Ok(false)
    );
    assert_eq!(
        unique_everywhere::<3, 6, _>(&bug, &[1], 2, &options),
        Ok(false)
    );
    // Extra capacity changes nothing.
    assert_eq!(
        unique_everywhere::<4, 10, _>(&sound, &[1], 2, &options),
        Ok(true)
    );
    assert_eq!(
        unique_everywhere::<4, 7, _>(&sound, &[1], 2, &options),
        Err(UniquenessError::Arity {
            needed: 8,
            capacity: 7
        })
    );
}

#[test]
fn test_another_value_over_an_extension_only() {
    // At x = 1, y*(y^2+1) = 0, and -1 is not a square in GF(7).
    let system = one_row("y^3+x*y", ["x", "y"]);
    let witness = [Zp7::one(), Zp7::zero()];
    assert_eq!(
        at::<2, 3, _>(&system, &[1], 2, &witness),
        Uniqueness::ForcedOverField
    );
    // A double root is one value: the certificate is about solutions, not about the ideal.
    let system = one_row("y^2-2*x*y+x^2", ["x", "y"]);
    let witness = [Zp7::new(3), Zp7::new(3)];
    assert_eq!(
        at::<2, 3, _>(&system, &[1], 2, &witness),
        Uniqueness::Forced
    );
}

#[test]
fn test_r1cs_and_ccs_expansions_are_served() {
    let bytes = include_bytes!("fixtures/r1cs/multiplier.r1cs");
    let r1cs = R1cs::<Bn254Fr>::parse(bytes, &ImportLimits::default()).unwrap();
    let options = F4Options::default();
    // Wire 1 is the product of wires 2 and 3.
    let expansion = r1cs.expand::<3>().unwrap();
    assert_eq!(
        unique_everywhere::<3, 5, _>(&expansion, &[2, 3], 1, &options),
        Ok(true)
    );
    assert_eq!(
        unique_everywhere::<3, 6, _>(&expansion, &[2], 1, &options),
        Ok(false)
    );

    // x^3 = y: y follows from x, and x does not follow from y.
    let one = Zp7::one();
    let matrix = |column| SparseMatrix::new(3, vec![vec![(column, one)]]).unwrap();
    let term = |coefficient, matrices: &[usize]| Term {
        coefficient,
        matrices: matrices.to_vec(),
    };
    let terms = vec![term(one, &[0, 0, 0]), term(-one, &[1])];
    let ccs = Ccs::new(1, 3, vec![matrix(1), matrix(2)], terms).unwrap();
    let expansion = ccs.expand::<2>().unwrap();
    assert_eq!(
        unique_everywhere::<2, 4, _>(&expansion, &[1], 2, &options),
        Ok(true)
    );
    assert!(matches!(
        at::<2, 3, _>(&expansion, &[2], 1, &[one, one]),
        Uniqueness::Another([x, _]) if x != one
    ));
}

#[test]
fn test_bad_questions_are_refused() {
    let mut rng = StdRng::seed_from_u64(1);
    let options = SolveOptions::default();
    let system = one_row("y-x", ["x", "y"]);
    let one = Zp7::one();
    let mut ask = |inputs: &[u32], wire, witness: &[Zp7; 2]| {
        unique_at::<2, 3, _, _>(&system, inputs, wire, witness, &options, &mut rng)
    };
    let solution = [one, one];
    assert_eq!(
        ask(&[9], 2, &solution),
        Err(UniquenessError::UnknownWire(9))
    );
    // Wire 0 is the constant one.
    assert_eq!(
        ask(&[1], 0, &solution),
        Err(UniquenessError::UnknownWire(0))
    );
    assert_eq!(
        ask(&[1], 2, &[one, Zp7::zero()]),
        Err(UniquenessError::NotASolution { polynomial: 0 })
    );
    let padded = acir::<5, Zp7>(IS_ZERO);
    let witness = [Zp7::zero(); 5];
    assert_eq!(
        unique_at::<5, 6, _, _>(&padded, &[1], 2, &witness, &options, &mut rng),
        Err(UniquenessError::Padding {
            variables: 4,
            capacity: 5
        })
    );
    // A crossed budget is an error and not an answer.
    let mut tight = F4Options::default();
    tight.limits.max_batches = Some(0);
    let sound = acir::<4, Bn254Fr>(IS_ZERO);
    assert!(matches!(
        unique_everywhere::<4, 8, _>(&sound, &[1], 2, &tight),
        Err(UniquenessError::F4(_))
    ));
}

/// `x = Σ 2^i b_i` in the variables `x, b_0, …, b_{N-2}`, with `b_i² = b_i` for every bit but those
/// in `free`.
fn bits<const N: usize, F: KnownOrder>(free: &[usize]) -> Expansion<N, F> {
    let ccs = Ccs::<F>::new(0, N + 1, vec![], vec![]).unwrap();
    let mut expansion = ccs.expand::<N>().unwrap();
    let variable = |i, e| Monomial::univariate(i, e);
    let mut polynomials: Vec<MultivariatePolynomial<N, F>> = (1..N)
        .filter(|i| !free.contains(&(i - 1)))
        .map(|i| {
            MultivariatePolynomial::new(&[(variable(i, 2), F::one()), (variable(i, 1), -F::one())])
        })
        .collect();
    let mut sum = vec![(variable(0, 1), -F::one())];
    let mut power = F::one();
    for i in 1..N {
        sum.push((variable(i, 1), power));
        power = power + power;
    }
    polynomials.push(MultivariatePolynomial::new(&sum));
    expansion.polynomials = polynomials;
    expansion
}

/// The witness of `x` in [`bits`].
fn decomposed<const N: usize, F: KnownOrder>(x: u64) -> [F; N] {
    std::array::from_fn(|i| F::new(if i == 0 { x } else { x >> (i - 1) & 1 }))
}

#[test]
fn test_a_bit_sum_that_cannot_wrap_forces_its_bits() {
    // 2^30 - 1 is below BabyBear's modulus: a single basis of this question stops on its budget.
    let system = bits::<31, BabyBear>(&[]);
    let witness = decomposed::<31, BabyBear>(46_005);
    let mut rng = StdRng::seed_from_u64(2745);
    let options = SolveOptions::default();
    let found = unique_at::<31, 32, _, _>(&system, &[1], 2, &witness, &options, &mut rng);
    assert_eq!(found, Ok(Uniqueness::Forced));
    let everywhere = unique_everywhere::<31, 62, _>(&system, &[1], 31, &F4Options::default());
    assert_eq!(everywhere, Ok(true));
    assert_eq!(forced_wires(&system, &[1]), Ok((1..=31).collect()));
}

#[test]
fn test_a_bit_sum_that_can_wrap_forces_nothing() {
    // 2^2 - 1 < 11 and 2^3 - 1 < 11, but 2^3 - 1 = 7: over GF(7), x = 0 is 000 and 111.
    let options = F4Options::default();
    assert_eq!(
        unique_everywhere::<4, 8, _>(&bits::<4, Zp11>(&[]), &[1], 2, &options),
        Ok(true)
    );
    assert_eq!(
        unique_everywhere::<3, 6, _>(&bits::<3, Zp7>(&[]), &[1], 2, &options),
        Ok(true)
    );
    let wraps = bits::<4, Zp7>(&[]);
    assert_eq!(
        unique_everywhere::<4, 8, _>(&wraps, &[1], 2, &options),
        Ok(false)
    );
    assert_eq!(forced_wires(&wraps, &[1]), Ok(vec![1]));
    agrees_with_search::<4, 5>(&wraps, 1);
    agrees_with_search::<3, 4>(&bits(&[]), 1);
    // A variable without its own bit constraint is not a bit, and its neighbour can flip.
    let free = bits::<4, Zp11>(&[1]);
    assert_eq!(forced_wires(&free, &[1]), Ok(vec![1]));
    assert_eq!(
        unique_everywhere::<4, 8, _>(&free, &[1], 2, &options),
        Ok(false)
    );
}

#[test]
fn test_forced_wires_follow_definitions() {
    // x^3 = y: y follows from x and nothing follows from y.
    let system = one_row("y-x^3", ["x", "y"]);
    assert_eq!(forced_wires(&system, &[1]), Ok(vec![1, 2]));
    assert_eq!(forced_wires(&system, &[2]), Ok(vec![2]));
    // The hint of the sound is-zero circuit is free at x = 0, so only x is forced by propagation.
    let sound = acir::<4, Bn254Fr>(IS_ZERO);
    assert_eq!(forced_wires(&sound, &[1]), Ok(vec![1]));
    assert_eq!(
        forced_wires(&sound, &[9]),
        Err(UniquenessError::UnknownWire(9))
    );
}

/// The system `rows = 0` in `N` variables, as an expansion.
fn rows<const N: usize>(texts: &[&str], names: [&str; N]) -> Expansion<N, Zp7> {
    let ccs = Ccs::<Zp7>::new(0, N + 1, vec![], vec![]).unwrap();
    let mut expansion = ccs.expand::<N>().unwrap();
    let parse = |text: &&str| MultivariatePolynomial::parse(text, names).unwrap();
    expansion.polynomials = texts.iter().map(parse).collect();
    expansion
}

#[test]
fn test_linear_rows_solved_together_force_their_wires() {
    // Neither row has one unknown, the two together fix y and z.
    let system = rows(&["y+z-x^2", "y-z-x"], ["x", "y", "z"]);
    assert_eq!(forced_wires(&system, &[1]), Ok(vec![1, 2, 3]));
    assert_eq!(
        unique_everywhere::<3, 6, _>(&system, &[1], 3, &F4Options::default()),
        Ok(true)
    );
    agrees_with_search::<3, 4>(&system, 1);
    // What the block forces feeds the single-row rules.
    let chain = rows(&["y+z-x^2", "y-z-x", "w-y*z"], ["x", "y", "z", "w"]);
    assert_eq!(forced_wires(&chain, &[1]), Ok(vec![1, 2, 3, 4]));
}

#[test]
fn test_rank_deficient_linear_rows_force_only_what_they_fix() {
    // One relation between y and z, twice: neither is forced, x is held to 0 or 1.
    let deficient = rows(&["y+z-x", "2*y+2*z-2*x^2"], ["x", "y", "z"]);
    assert_eq!(forced_wires(&deficient, &[1]), Ok(vec![1]));
    assert_eq!(
        unique_everywhere::<3, 6, _>(&deficient, &[1], 2, &F4Options::default()),
        Ok(false)
    );
    agrees_with_search::<3, 4>(&deficient, 1);
    // w is fixed, y and z only in their sum.
    let partial = rows(&["y+z+w-x", "y+z-x^2"], ["x", "y", "z", "w"]);
    assert_eq!(forced_wires(&partial, &[1]), Ok(vec![1, 4]));
    agrees_with_search::<4, 5>(&partial, 1);
}

#[test]
fn test_a_forced_coefficient_is_not_a_constant() {
    // At x = 1 the rows are one relation, so y and z are free there.
    let system = rows(&["x*y+z", "y+z"], ["x", "y", "z"]);
    assert_eq!(forced_wires(&system, &[1]), Ok(vec![1]));
    assert_eq!(
        unique_everywhere::<3, 6, _>(&system, &[1], 2, &F4Options::default()),
        Ok(false)
    );
    agrees_with_search::<3, 4>(&system, 1);
}
