//! The operations on ideals, compared with Singular (#1356, #2353).
//!
//! Singular answers by a different route from [`saturate`] and its neighbours: its kernel
//! `quotient` and `intersect` compute syzygies, and the saturation here is the chain `I : g`,
//! `(I : g) : g`, ... run until it stops growing. Zeebra eliminates an added variable. An agreement
//! is therefore between two constructions and not two copies of one. The same holds for radical
//! membership: [`radical_contains`] asks whether `I + ⟨1 − t·f⟩` is the unit ideal, and Singular is
//! asked whether that quotient chain by `f` reaches it. Elimination, sums, products, powers and
//! membership are Singular's `eliminate`, `+`, `*`, `^` and `reduce`.
//!
//! # What a case asks
//! A random ideal is usually coprime to a random `g`, and then `I : g = I` checks nothing. The
//! ideal drawn here is `⟨g²·f₁, g·f₂, ...⟩` for a nonconstant `g`, which vanishes on `g = 0`.
//! [`saturate_by_variable`] needs a homogeneous ideal, so it is asked about `⟨x·h₁, h₂, ...⟩`,
//! where `hᵢ` is `fᵢ` with each term padded by powers of the variable `x` it saturates by. Both
//! take fewer equations than variables where they can: a square homogeneous system usually
//! saturates to the unit ideal.
//!
//! Membership is asked of four probes: `g·f₁`, which is in the radical of `I` and usually not in
//! `I`; a combination of `I`'s generators; `g`; and a generator of `J`.
//!
//! The products are formed by Zeebra, which does not weaken the check: both sides are then given
//! the same text, and what Singular read is compared before any answer is.
//!
//! # CI does not need Singular
//! The cases of a sweep are written to `ideal_operations.txt` and replayed by an ordinary test. The
//! file's header is the command that wrote it.
//!
//! # Primes past 2^31
//! Singular's `ring` takes a characteristic below 2^31. `ideal_operations_large_fields.txt` holds
//! cases in the same layout over a 64-bit and a 254-bit prime, written by
//! `tools/reference/2353-ideal-operations.sage`: Sage reaches libSingular through coefficient
//! domains with no such bound. A test here replays them.

use std::fmt::{Display, Formatter};

use crate::{
    fields::{Gf256, Gf256Mq, PrimeFieldElement64},
    grobner::{
        eliminate, ideal_contains, ideal_power, ideal_product, ideal_quotient, ideal_sum,
        ideals_equal, intersect, is_proper, is_subideal, radical_contains, saturate,
        saturate_by_variable, F4Options, IdealOperationError,
    },
    KnownOrder, Monomial, MultivariatePolynomial,
};

use super::{
    check::{GF256MQ_MODULUS, GF256_MODULUS},
    comparison::SOURCE_ORDER,
    field::CaseField,
    generator::{GeneratedSystem, SystemShape},
    singular::{
        check_minpoly, collect, marker, markers, OracleError, SingularOracle, MAX_CHARACTERISTIC,
    },
    text::polynomial_to_string,
};

/// Variable counts the ideal-operation sweep can check. Each elimination runs one wider.
pub const OPERATION_VARIABLES: &[usize] = &[2, 3, 4];

/// One question about the ideal operations, and Singular's answers once it has been asked.
///
/// Every polynomial is in Zeebra's syntax. An answer that is an ideal is a reduced grevlex basis up
/// to a scalar on each element, in any order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct IdealOperationCase {
    /// The field, modulus included.
    pub field: CaseField,
    /// Variable names, in the order both sides declare them.
    pub variables: Vec<String>,
    /// `I`, the ideal saturated, divided and intersected.
    pub ideal: Vec<String>,
    /// `J`, the ideal `I` is intersected with.
    pub other: Vec<String>,
    /// `g`, the polynomial saturated by and divided by.
    pub divisor: String,
    /// The homogeneous ideal saturated by `variable`.
    pub homogeneous: Vec<String>,
    /// The index of the variable `homogeneous` is saturated by.
    pub variable: usize,
    /// `I : g^∞`.
    pub saturation: Vec<String>,
    /// `I : g`.
    pub quotient: Vec<String>,
    /// `I ∩ J`.
    pub intersection: Vec<String>,
    /// `homogeneous : x_variable^∞`.
    pub variable_saturation: Vec<String>,
    /// The power `J` is raised to.
    pub exponent: u32,
    /// The polynomials whose membership in `I` and in its radical is asked.
    pub probes: Vec<String>,
    /// `J ∩ k[every variable but x_variable]`.
    pub elimination: Vec<String>,
    /// `(I + J) ∩ k[every variable but x_variable and the next, cyclically]`.
    pub pair_elimination: Vec<String>,
    /// `I + J`.
    pub sum: Vec<String>,
    /// `I·J`.
    pub product: Vec<String>,
    /// `J^exponent`.
    pub power: Vec<String>,
    /// Whether each probe is in `I`.
    pub membership: Vec<bool>,
    /// Whether each probe is in the radical of `I`.
    pub radical_membership: Vec<bool>,
    /// Whether `I : g^∞ = I : g`, whether `I ∩ J ⊆ I·J`, and whether `I + J` is proper.
    pub relations: Vec<bool>,
}

/// How many probes a case carries.
const PROBES: usize = 4;

/// How many entries [`IdealOperationCase::relations`] has.
const RELATIONS: usize = 3;

/// Why a case is not an agreement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IdealOperationFailure {
    /// The two sides gave different bases, or read different inputs.
    Disagreed {
        /// Which operation, or `input`.
        operation: &'static str,
        /// Both answers.
        detail: String,
    },
    /// Singular did not answer. **Not agreement.**
    Oracle(OracleError),
    /// A budget stopped Zeebra, so nothing was compared.
    Zeebra(IdealOperationError),
    /// The case names a ring the harness does not instantiate, or text that does not parse.
    Unusable(String),
}

impl Display for IdealOperationFailure {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Disagreed { operation, detail } => {
                write!(f, "DISAGREED on {}: {}", operation, detail)
            }
            Self::Oracle(error) => write!(f, "oracle failed: {}", error),
            Self::Zeebra(error) => write!(f, "Zeebra failed: {}", error),
            Self::Unusable(detail) => write!(f, "unusable case: {}", detail),
        }
    }
}

impl std::error::Error for IdealOperationFailure {}

/// Call `$body::<N, N + 1, F>` for a runtime variable count and field.
macro_rules! dispatch {
    ($variables:expr, $field:expr, $body:ident, $($argument:expr),*) => {
        match $variables {
            2 => by_field!(2, 3, $field, $body, $($argument),*),
            3 => by_field!(3, 4, $field, $body, $($argument),*),
            4 => by_field!(4, 5, $field, $body, $($argument),*),
            other => Err(IdealOperationFailure::Unusable(format!(
                "{} variables is not one of {:?}",
                other, OPERATION_VARIABLES
            ))),
        }
    };
}

macro_rules! by_field {
    ($n:literal, $m:literal, $field:expr, $body:ident, $($argument:expr),*) => {
        match $field {
            CaseField::Prime { characteristic: 2 } => {
                $body::<$n, $m, PrimeFieldElement64<2>>($($argument),*)
            }
            CaseField::Prime { characteristic: 3 } => {
                $body::<$n, $m, PrimeFieldElement64<3>>($($argument),*)
            }
            CaseField::Prime { characteristic: 7 } => {
                $body::<$n, $m, PrimeFieldElement64<7>>($($argument),*)
            }
            CaseField::Prime { characteristic: 13 } => {
                $body::<$n, $m, PrimeFieldElement64<13>>($($argument),*)
            }
            CaseField::Prime { characteristic: 65537 } => {
                $body::<$n, $m, PrimeFieldElement64<65537>>($($argument),*)
            }
            CaseField::Prime { characteristic: 2147483647 } => {
                $body::<$n, $m, PrimeFieldElement64<2147483647>>($($argument),*)
            }
            CaseField::Binary { modulus: GF256_MODULUS } => {
                $body::<$n, $m, Gf256>($($argument),*)
            }
            CaseField::Binary { modulus: GF256MQ_MODULUS } => {
                $body::<$n, $m, Gf256Mq>($($argument),*)
            }
            other => Err(IdealOperationFailure::Unusable(format!(
                "GF({}) is not instantiated",
                other
            ))),
        }
    };
}

impl IdealOperationCase {
    /// The question `seed` determines, with no answers yet.
    ///
    /// # Errors
    /// [`IdealOperationFailure::Unusable`] for a variable count outside [`OPERATION_VARIABLES`] or
    /// a field the harness does not instantiate.
    pub fn draw(
        seed: u64,
        variables: usize,
        field: CaseField,
    ) -> Result<Self, IdealOperationFailure> {
        dispatch!(variables, field, draw, seed, field)
    }

    /// Zeebra's answers under `f4`, compared with the recorded ones.
    ///
    /// # Errors
    /// [`IdealOperationFailure::Disagreed`] for the first operation that differs.
    pub fn verify(&self, f4: &F4Options) -> Result<(), IdealOperationFailure> {
        dispatch!(self.variables.len(), self.field, verify, self, f4)
    }
}

/// Draw the question `seed` determines, put it to Singular, and compare.
///
/// # Errors
/// Any [`IdealOperationFailure`]; only `Ok` is an agreement.
pub fn check_ideal_operations(
    seed: u64,
    variables: usize,
    field: CaseField,
    oracle: &mut SingularOracle,
    f4: &F4Options,
) -> Result<IdealOperationCase, IdealOperationFailure> {
    let question = IdealOperationCase::draw(seed, variables, field)?;
    let case = dispatch!(variables, field, interrogate, question, oracle)?;
    case.verify(f4)?;
    Ok(case)
}

fn draw<const N: usize, const M: usize, F: KnownOrder>(
    seed: u64,
    field: CaseField,
) -> Result<IdealOperationCase, IdealOperationFailure> {
    // Three disjoint streams per seed, so neighbouring seeds share no polynomial.
    let generate = |stream: u64, max_degree: u32, max_terms: usize| {
        let shape = SystemShape {
            variables: N,
            max_degree,
            max_terms,
        };
        GeneratedSystem::generate(3 * seed + stream, shape, field)
    };
    let (first, second, divisor) = (generate(0, 2, 4), generate(1, 2, 3), generate(2, 1, 3));

    let names = first.variable_names();
    let factors = parse_all::<N, F>(&first.render(), &names)?;
    let mut other = parse_all::<N, F>(&second.render(), &names)?;
    other.truncate(2);
    let variable = (seed % N as u64) as usize;
    let x = MultivariatePolynomial::new(&[(Monomial::univariate(variable, 1), F::one())]);
    let mut g = parse_all::<N, F>(&divisor.render(), &names)?.swap_remove(0);
    if g.is_zero() || g.leading_monomial(SOURCE_ORDER).is_one() {
        g += x.clone();
    }

    let mut ideal: Vec<_> = factors
        .iter()
        .take(2.max(N - 1))
        .map(|f| g.clone() * f.clone())
        .collect();
    ideal[0] = g.clone() * ideal[0].clone();
    let mut homogeneous: Vec<_> = factors
        .iter()
        .take(N - 1)
        .map(|f| homogenize(f, variable))
        .collect();
    homogeneous[0] = x * homogeneous[0].clone();
    let probes = [
        g.clone() * factors[0].clone(),
        ideal[0].clone() * other[0].clone() + ideal[1].clone(),
        g.clone(),
        other[0].clone(),
    ];

    Ok(IdealOperationCase {
        field,
        variables: first.variables.clone(),
        ideal: render_all(&ideal, &names),
        other: render_all(&other, &names),
        divisor: polynomial_to_string(&g, &names, SOURCE_ORDER),
        homogeneous: render_all(&homogeneous, &names),
        variable,
        saturation: Vec::new(),
        quotient: Vec::new(),
        intersection: Vec::new(),
        variable_saturation: Vec::new(),
        exponent: 2 + (seed % 2) as u32,
        probes: render_all(&probes, &names),
        elimination: Vec::new(),
        pair_elimination: Vec::new(),
        sum: Vec::new(),
        product: Vec::new(),
        power: Vec::new(),
        membership: Vec::new(),
        radical_membership: Vec::new(),
        relations: Vec::new(),
    })
}

/// `p` with each term raised to the total degree of `p` by a power of one variable.
///
/// The variable is already in the ring, so terms can merge and this is not a homogenization that
/// setting the variable to one undoes. It only has to produce a homogeneous polynomial.
fn homogenize<const N: usize, F: KnownOrder>(
    p: &MultivariatePolynomial<N, F>,
    variable: usize,
) -> MultivariatePolynomial<N, F> {
    let total = |m: &Monomial<N>| m.exponents().iter().sum::<u32>();
    let degree = p.terms().keys().map(total).max().unwrap_or(0);
    p.terms()
        .iter()
        .map(|(m, c)| {
            let mut exponents = m.exponents().to_vec();
            exponents[variable] += degree - total(m);
            MultivariatePolynomial::new(&[(Monomial::new(&exponents), *c)])
        })
        .fold(MultivariatePolynomial::zero(), |sum, term| sum + term)
}

/// Ask Singular, check that it read what was sent, and record its answers.
fn interrogate<const N: usize, const M: usize, F: KnownOrder>(
    question: IdealOperationCase,
    oracle: &mut SingularOracle,
) -> Result<IdealOperationCase, IdealOperationFailure> {
    let field = question.field;
    if field.characteristic() >= MAX_CHARACTERISTIC {
        return Err(IdealOperationFailure::Oracle(
            OracleError::UnsupportedField {
                characteristic: field.characteristic(),
            },
        ));
    }
    let output = script(&question)
        .and_then(|script| oracle.run_measured(&script))
        .map_err(IdealOperationFailure::Oracle)?
        .0;
    check_minpoly(field, &output).map_err(IdealOperationFailure::Oracle)?;

    let list =
        |name: &'static str| read_list(&output, name, field).map_err(IdealOperationFailure::Oracle);

    let names: Vec<&str> = question.variables.iter().map(String::as_str).collect();
    let divisor = vec![question.divisor.clone()];
    for (name, sent) in [
        ("@I", &question.ideal),
        ("@J", &question.other),
        ("@g", &divisor),
        ("@H", &question.homogeneous),
    ] {
        compare::<N, F>("input", sent, &list(name)?, &names)?;
    }
    let read: Vec<String> = markers(&output, "@P")
        .into_iter()
        .map(|value| field.from_singular(value).map_err(OracleError::from))
        .collect::<Result<_, _>>()
        .map_err(IdealOperationFailure::Oracle)?;
    compare::<N, F>("input", &question.probes, &read, &names)?;
    let flags = |name: &'static str, expected: usize| {
        read_flags(&output, name, expected).map_err(IdealOperationFailure::Oracle)
    };
    Ok(IdealOperationCase {
        saturation: list("@sat")?,
        quotient: list("@quo")?,
        intersection: list("@cap")?,
        variable_saturation: list("@var")?,
        elimination: list("@elim")?,
        pair_elimination: list("@pel")?,
        sum: list("@sum")?,
        product: list("@prod")?,
        power: list("@pow")?,
        membership: flags("@mem", question.probes.len())?,
        radical_membership: flags("@rad", question.probes.len())?,
        relations: flags("@rel", RELATIONS)?,
        ..question
    })
}

/// The `expected` lines of a marker that prints `1` or `0`.
fn read_flags(output: &str, name: &'static str, expected: usize) -> Result<Vec<bool>, OracleError> {
    let values = markers(output, name);
    let flags: Option<Vec<bool>> = values.iter().map(|value| read_flag(value)).collect();
    match flags {
        Some(flags) if flags.len() == expected => Ok(flags),
        _ => Err(OracleError::Unparsable {
            marker: name,
            value: values.join(", "),
        }),
    }
}

fn read_flag(text: &str) -> Option<bool> {
    match text {
        "1" => Some(true),
        "0" => Some(false),
        _ => None,
    }
}

/// One printed ideal, in Zeebra's syntax.
fn read_list(
    output: &str,
    name: &'static str,
    field: CaseField,
) -> Result<Vec<String>, OracleError> {
    let size = marker(output, &format!("{}size", name))
        .ok_or(OracleError::MissingMarker { marker: name })?;
    let size = size.parse().map_err(|_| OracleError::Unparsable {
        marker: name,
        value: size.to_string(),
    })?;
    collect(output, name, size, name)?
        .iter()
        .map(|value| field.from_singular(value).map_err(OracleError::from))
        .collect()
}

/// The script for one question.
///
/// Kernel commands only: `elim.lib`'s `sat` returns an ideal in some Singular releases and a list
/// in others.
fn script(case: &IdealOperationCase) -> Result<String, OracleError> {
    let write = |polynomials: &[String]| -> Result<String, OracleError> {
        Ok(polynomials
            .iter()
            .map(|p| case.field.to_singular(p))
            .collect::<Result<Vec<String>, _>>()?
            .join(","))
    };
    let mut script = String::from("option(redSB);\nint k;\n");
    script.push_str(&format!(
        "ring R = {},({}),dp;\n",
        case.field.singular_coefficients(),
        case.variables.join(",")
    ));
    if let Some(minpoly) = case.field.singular_minpoly() {
        script.push_str(&format!(
            "minpoly = {};\nprintf(\"@minpoly %s\", minpoly);\n",
            minpoly
        ));
    }
    script.push_str("short = 0;\n");
    script.push_str(
        "proc saturated(ideal a, ideal b)\n{\n  ideal now = std(a);\n  \
         ideal larger = std(quotient(now, b));\n  \
         while (size(reduce(larger, now)) > 0)\n  \
         { now = larger; larger = std(quotient(now, b)); }\n  return(now);\n}\n",
    );
    // Prefixed because `var` and its like are Singular commands.
    for (name, value) in [
        ("I", write(&case.ideal)?),
        ("J", write(&case.other)?),
        ("g", case.field.to_singular(&case.divisor)?),
        ("H", write(&case.homogeneous)?),
        ("sat", "saturated(opI, opg)".to_string()),
        ("quo", "std(quotient(std(opI), opg))".to_string()),
        ("cap", "std(intersect(opI, opJ))".to_string()),
        (
            "var",
            format!("saturated(opH, {})", case.variables[case.variable]),
        ),
        (
            "elim",
            format!("std(eliminate(opJ, {}))", case.variables[case.variable]),
        ),
        (
            "pel",
            format!(
                "std(eliminate(opI + opJ, {}*{}))",
                case.variables[case.variable],
                case.variables[(case.variable + 1) % case.variables.len()]
            ),
        ),
        ("sum", "std(opI + opJ)".to_string()),
        ("prod", "std(opI * opJ)".to_string()),
        ("pow", format!("std(opJ^{})", case.exponent)),
    ] {
        script.push_str(&format!(
            "ideal op{0} = {1};\nprintf(\"@{0}size %s\", ncols(op{0}));\n\
             for (k = 1; k <= ncols(op{0}); k++) {{ printf(\"@{0} %s\", op{0}[k]); }}\n",
            name, value
        ));
    }
    // One statement per probe: an ideal would drop a trailing zero and lose the positions.
    script.push_str("ideal stdI = std(opI);\npoly probe;\n");
    for probe in &case.probes {
        script.push_str(&format!(
            "probe = {};\nprintf(\"@P %s\", probe);\n\
             printf(\"@mem %s\", reduce(probe, stdI) == 0);\n\
             printf(\"@rad %s\", reduce(poly(1), saturated(opI, probe)) == 0);\n",
            case.field.to_singular(probe)?
        ));
    }
    for relation in [
        "size(reduce(opsat, opquo)) == 0",
        "size(reduce(opcap, opprod)) == 0",
        "reduce(poly(1), opsum) != 0",
    ] {
        script.push_str(&format!("printf(\"@rel %s\", {});\n", relation));
    }
    script.push_str("printf(\"@done\");\nexit;\n");
    Ok(script)
}

fn verify<const N: usize, const M: usize, F: KnownOrder>(
    case: &IdealOperationCase,
    f4: &F4Options,
) -> Result<(), IdealOperationFailure> {
    let names: Vec<&str> = case.variables.iter().map(String::as_str).collect();
    let ideal = parse_all::<N, F>(&case.ideal, &names)?;
    let other = parse_all::<N, F>(&case.other, &names)?;
    let g = parse_all::<N, F>(std::slice::from_ref(&case.divisor), &names)?.swap_remove(0);
    let homogeneous = parse_all::<N, F>(&case.homogeneous, &names)?;

    let probes = parse_all::<N, F>(&case.probes, &names)?;
    let together: Vec<_> = ideal.iter().chain(&other).cloned().collect();
    let pair = [case.variable, (case.variable + 1) % N];
    let stopped = IdealOperationFailure::Zeebra;

    for (operation, recorded, answer) in [
        (
            "saturate",
            &case.saturation,
            saturate::<N, M, F>(&ideal, &g, SOURCE_ORDER, f4),
        ),
        (
            "ideal_quotient",
            &case.quotient,
            ideal_quotient::<N, M, F>(&ideal, &g, SOURCE_ORDER, f4),
        ),
        (
            "intersect",
            &case.intersection,
            intersect::<N, M, F>(&ideal, &other, SOURCE_ORDER, f4),
        ),
        (
            "saturate_by_variable",
            &case.variable_saturation,
            saturate_by_variable(&homogeneous, case.variable, SOURCE_ORDER, f4),
        ),
        (
            "ideal_sum",
            &case.sum,
            ideal_sum(&ideal, &other, SOURCE_ORDER, f4),
        ),
        (
            "ideal_product",
            &case.product,
            ideal_product(&ideal, &other, SOURCE_ORDER, f4),
        ),
        (
            "ideal_power",
            &case.power,
            ideal_power(&other, case.exponent, SOURCE_ORDER, f4),
        ),
    ] {
        let answer = answer.map_err(stopped)?;
        compare::<N, F>(operation, &render_all(&answer, &names), recorded, &names)?;
    }
    for (operation, recorded, generators, eliminated) in [
        ("eliminate", &case.elimination, &other, &pair[..1]),
        (
            "eliminate a pair",
            &case.pair_elimination,
            &together,
            &pair[..],
        ),
    ] {
        let answer = eliminated_text(generators, eliminated, &names, f4).map_err(stopped)?;
        compare::<N, F>(operation, &answer, recorded, &names)?;
    }

    let contained: Vec<bool> = probes
        .iter()
        .map(|probe| ideal_contains(&ideal, probe, f4))
        .collect::<Result<_, _>>()
        .map_err(stopped)?;
    let in_radical: Vec<bool> = probes
        .iter()
        .map(|probe| radical_contains::<N, M, F>(&ideal, probe, f4))
        .collect::<Result<_, _>>()
        .map_err(stopped)?;
    let recorded = |answer: &[String]| parse_all::<N, F>(answer, &names);
    let relations = [
        ideals_equal(&recorded(&case.saturation)?, &recorded(&case.quotient)?, f4),
        is_subideal(
            &recorded(&case.intersection)?,
            &recorded(&case.product)?,
            f4,
        ),
        is_proper(&together, f4),
    ]
    .into_iter()
    .collect::<Result<Vec<bool>, _>>()
    .map_err(stopped)?;
    let all_contained = is_subideal(&probes, &ideal, f4).map_err(stopped)?;
    let every = [case.membership.iter().all(|&member| member)];
    for (operation, ours, recorded) in [
        ("ideal_contains", &contained[..], &case.membership[..]),
        (
            "radical_contains",
            &in_radical[..],
            &case.radical_membership[..],
        ),
        (
            "ideals_equal, is_subideal, is_proper",
            &relations[..],
            &case.relations[..],
        ),
        (
            "is_subideal of the probes",
            &[all_contained][..],
            &every[..],
        ),
    ] {
        if ours != recorded {
            return Err(IdealOperationFailure::Disagreed {
                operation,
                detail: format!("Zeebra has {:?} and Singular {:?}", ours, recorded),
            });
        }
    }
    Ok(())
}

/// `⟨generators⟩` with the `eliminated` variables eliminated, in the names of those that remain.
///
/// The arity of the answer is a type, so each number of variables left is its own call.
fn eliminated_text<const N: usize, F: KnownOrder>(
    generators: &[MultivariatePolynomial<N, F>],
    eliminated: &[usize],
    names: &[&str],
    f4: &F4Options,
) -> Result<Vec<String>, IdealOperationError> {
    fn run<const N: usize, const K: usize, F: KnownOrder>(
        generators: &[MultivariatePolynomial<N, F>],
        eliminated: &[usize],
        names: &[&str],
        f4: &F4Options,
    ) -> Result<Vec<String>, IdealOperationError> {
        let remaining: Vec<&str> = (0..N)
            .filter(|variable| !eliminated.contains(variable))
            .map(|variable| names[variable])
            .collect();
        let basis = eliminate::<N, K, F>(generators, eliminated, SOURCE_ORDER, f4)?;
        Ok(render_all(&basis, &remaining))
    }
    match N.saturating_sub(eliminated.len()) {
        0 => run::<N, 0, F>(generators, eliminated, names, f4),
        1 => run::<N, 1, F>(generators, eliminated, names, f4),
        2 => run::<N, 2, F>(generators, eliminated, names, f4),
        _ => run::<N, 3, F>(generators, eliminated, names, f4),
    }
}

/// Compare two lists as sets of monic polynomials, zeros dropped.
///
/// Two reduced bases of one ideal are equal as sets once each element is monic, and scaling a
/// generator changes no ideal.
fn compare<const N: usize, F: KnownOrder>(
    operation: &'static str,
    zeebra: &[String],
    singular: &[String],
    names: &[&str],
) -> Result<(), IdealOperationFailure> {
    let canonical = |texts: &[String]| -> Result<Vec<String>, IdealOperationFailure> {
        let monic: Vec<_> = parse_all::<N, F>(texts, names)?
            .into_iter()
            .filter(|p| !p.is_zero())
            .map(|p| p.scale(&p.leading_coefficient(SOURCE_ORDER).inverse()))
            .collect();
        let mut rendered = render_all(&monic, names);
        rendered.sort();
        Ok(rendered)
    };
    let (ours, theirs) = (canonical(zeebra)?, canonical(singular)?);
    if ours == theirs {
        return Ok(());
    }
    Err(IdealOperationFailure::Disagreed {
        operation,
        detail: format!(
            "Zeebra has [{}] and Singular [{}]",
            ours.join(", "),
            theirs.join(", ")
        ),
    })
}

fn render_all<const N: usize, F: KnownOrder>(
    polynomials: &[MultivariatePolynomial<N, F>],
    names: &[&str],
) -> Vec<String> {
    polynomials
        .iter()
        .map(|p| polynomial_to_string(p, names, SOURCE_ORDER))
        .collect()
}

fn parse_all<const N: usize, F: KnownOrder>(
    texts: &[String],
    names: &[&str],
) -> Result<Vec<MultivariatePolynomial<N, F>>, IdealOperationFailure> {
    let array = <[&str; N]>::try_from(names).map_err(|_| {
        IdealOperationFailure::Unusable(format!("{} names for {} variables", names.len(), N))
    })?;
    texts
        .iter()
        .map(|text| {
            MultivariatePolynomial::parse(text, array).map_err(|e| {
                IdealOperationFailure::Unusable(format!("cannot parse {:?}: {}", text, e))
            })
        })
        .collect()
}

/// The recorded form: one `key = value` line per member, lists separated by `, `.
///
/// Text and not a Rust literal, so a regenerated table needs no formatting.
impl Display for IdealOperationCase {
    fn fmt(&self, f: &mut Formatter<'_>) -> std::fmt::Result {
        writeln!(f, "field = {}", self.field)?;
        writeln!(f, "variable = {}", self.variable)?;
        writeln!(f, "divisor = {}", self.divisor)?;
        for (key, list) in [
            ("variables", &self.variables),
            ("ideal", &self.ideal),
            ("other", &self.other),
            ("homogeneous", &self.homogeneous),
            ("saturation", &self.saturation),
            ("quotient", &self.quotient),
            ("intersection", &self.intersection),
            ("variable-saturation", &self.variable_saturation),
            ("probes", &self.probes),
            ("elimination", &self.elimination),
            ("pair-elimination", &self.pair_elimination),
            ("sum", &self.sum),
            ("product", &self.product),
            ("power", &self.power),
        ] {
            writeln!(f, "{} = {}", key, list.join(", "))?;
        }
        writeln!(f, "exponent = {}", self.exponent)?;
        for (key, flags) in [
            ("membership", &self.membership),
            ("radical-membership", &self.radical_membership),
            ("relations", &self.relations),
        ] {
            let flags: Vec<&str> = flags.iter().map(|&f| if f { "1" } else { "0" }).collect();
            writeln!(f, "{} = {}", key, flags.join(", "))?;
        }
        Ok(())
    }
}

/// Read a recorded table back: cases separated by blank lines, `#` lines skipped.
///
/// # Errors
/// A message naming the missing or malformed member.
pub fn read_ideal_operation_cases(text: &str) -> Result<Vec<IdealOperationCase>, String> {
    let body: Vec<&str> = text.lines().filter(|l| !l.starts_with('#')).collect();
    body.split(|line| line.trim().is_empty())
        .filter(|lines| !lines.is_empty())
        .map(|lines| read_case(lines, member(lines, "field")?.parse()?))
        .collect()
}

/// The value of one `key = value` line of a recorded case.
fn member<'a>(lines: &[&'a str], key: &str) -> Result<&'a str, String> {
    lines
        .iter()
        .find_map(|line| line.strip_prefix(key)?.strip_prefix(" ="))
        .map(str::trim)
        .ok_or_else(|| format!("no {:?} in {:?}", key, lines))
}

/// One recorded case over `field`, which the caller has read from the case's `field` line.
fn read_case(lines: &[&str], field: CaseField) -> Result<IdealOperationCase, String> {
    let value = |key: &str| member(lines, key);
    let flags = |key: &str, expected: usize| -> Result<Vec<bool>, String> {
        let flags: Option<Vec<bool>> = value(key)?.split(", ").map(read_flag).collect();
        flags
            .filter(|flags| flags.len() == expected)
            .ok_or_else(|| format!("{:?} is not {} flags", key, expected))
    };
    let list = |key: &str| -> Result<Vec<String>, String> {
        Ok(match value(key)? {
            "" => Vec::new(),
            value => value.split(", ").map(str::to_string).collect(),
        })
    };
    Ok(IdealOperationCase {
        field,
        variables: list("variables")?,
        ideal: list("ideal")?,
        other: list("other")?,
        divisor: value("divisor")?.to_string(),
        homogeneous: list("homogeneous")?,
        variable: value("variable")?
            .parse()
            .map_err(|e| format!("variable: {}", e))?,
        saturation: list("saturation")?,
        quotient: list("quotient")?,
        intersection: list("intersection")?,
        variable_saturation: list("variable-saturation")?,
        exponent: value("exponent")?
            .parse()
            .map_err(|e| format!("exponent: {}", e))?,
        probes: list("probes")?,
        elimination: list("elimination")?,
        pair_elimination: list("pair-elimination")?,
        sum: list("sum")?,
        product: list("product")?,
        power: list("power")?,
        membership: flags("membership", PROBES)?,
        radical_membership: flags("radical-membership", PROBES)?,
        relations: flags("relations", RELATIONS)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::differential::check::SUPPORTED_FIELDS;

    fn recorded() -> Vec<IdealOperationCase> {
        read_ideal_operation_cases(include_str!("ideal_operations.txt")).expect("a readable table")
    }

    /// Every operation agrees with every answer Singular recorded.
    #[test]
    fn test_every_recorded_case_agrees_with_singular() {
        for case in recorded() {
            if let Err(failure) = case.verify(&F4Options::default()) {
                panic!("{}\n{}", failure, case);
            }
        }
    }

    /// The 64-bit prime, as Sage's header line and `CaseField` both write it.
    const GOLDILOCKS: &str = "18446744069414584321";
    /// BN254's scalar field, which `CaseField` cannot hold.
    const BN254_FR: &str =
        "21888242871839275222246405745257275088548364400416034343698204186575808495617";

    /// Sage's cases over a 64-bit and a 4-limb prime, each beside the modulus on its `field` line.
    ///
    /// `CaseField` holds a characteristic in a `u64`, so a case's `field` member is the 64-bit
    /// prime throughout, and [`verify_large_field`] goes by the modulus and never reads it.
    fn large_field_cases() -> Vec<(&'static str, IdealOperationCase)> {
        let text = include_str!("ideal_operations_large_fields.txt");
        let body: Vec<&str> = text.lines().filter(|l| !l.starts_with('#')).collect();
        let stand_in = CaseField::prime(GOLDILOCKS.parse().unwrap());
        body.split(|line| line.trim().is_empty())
            .filter(|lines| !lines.is_empty())
            .map(|lines| {
                let modulus = member(lines, "field").unwrap();
                (modulus, read_case(lines, stand_in).unwrap())
            })
            .collect()
    }

    fn verify_large_field(
        modulus: &str,
        case: &IdealOperationCase,
    ) -> Result<(), IdealOperationFailure> {
        use crate::fields::{Bn254Fr, Zp18446744069414584321};
        let f4 = F4Options::default();
        match (modulus, case.variables.len()) {
            (GOLDILOCKS, 2) => verify::<2, 3, Zp18446744069414584321>(case, &f4),
            (GOLDILOCKS, 3) => verify::<3, 4, Zp18446744069414584321>(case, &f4),
            (BN254_FR, 2) => verify::<2, 3, Bn254Fr>(case, &f4),
            (BN254_FR, 3) => verify::<3, 4, Bn254Fr>(case, &f4),
            other => panic!("no ring for {:?}", other),
        }
    }

    /// #2353: every operation agrees with Sage over a 64-bit prime and BN254's scalar field.
    #[test]
    fn test_every_recorded_large_field_case_agrees_with_sage() {
        let cases = large_field_cases();
        for (modulus, variables) in [
            (GOLDILOCKS, 2),
            (GOLDILOCKS, 3),
            (BN254_FR, 2),
            (BN254_FR, 3),
        ] {
            let covered = |(field, case): &(&str, IdealOperationCase)| {
                *field == modulus && case.variables.len() == variables
            };
            assert!(cases.iter().any(covered), "GF({}), {}", modulus, variables);
        }
        for (modulus, case) in &cases {
            if let Err(failure) = verify_large_field(modulus, case) {
                panic!("over GF({}): {}\n{}", modulus, failure, case);
            }
        }
    }

    /// The replay of Sage's table is a check: a changed answer is a disagreement.
    #[test]
    fn test_a_corrupted_large_field_answer_is_detected() {
        let cases = large_field_cases();
        for modulus in [GOLDILOCKS, BN254_FR] {
            let (_, case) = cases.iter().find(|(field, _)| *field == modulus).unwrap();
            let mut wrong_basis = case.clone();
            wrong_basis.elimination.push("x1^7".to_string());
            let mut wrong_flag = case.clone();
            wrong_flag.radical_membership[0] ^= true;
            for (corrupted, name) in [(wrong_basis, "eliminate"), (wrong_flag, "radical_contains")]
            {
                match verify_large_field(modulus, &corrupted) {
                    Err(IdealOperationFailure::Disagreed { operation, .. }) => {
                        assert_eq!(operation, name)
                    }
                    other => panic!("{} corrupted and the result is {:?}", name, other),
                }
            }
        }
    }

    /// Every field and variable count appears.
    #[test]
    fn test_the_recorded_cases_cover_every_ring() {
        let cases = recorded();
        for field in SUPPORTED_FIELDS {
            for variables in OPERATION_VARIABLES {
                assert!(
                    cases
                        .iter()
                        .any(|c| c.field == *field && c.variables.len() == *variables),
                    "no case over GF({}) in {} variables",
                    field,
                    variables
                );
            }
        }
    }

    /// The saturation differs from the quotient often enough that the two are tested apart, and
    /// neither is mostly the unit ideal.
    #[test]
    fn test_the_recorded_answers_are_not_degenerate() {
        let cases = recorded();
        let deeper = cases.iter().filter(|c| c.saturation != c.quotient).count();
        assert!(4 * deeper > cases.len(), "{} of {}", deeper, cases.len());
        for (name, proper) in [
            (
                "saturation",
                cases.iter().filter(|c| c.saturation != ["1"]).count(),
            ),
            (
                "variable saturation",
                cases
                    .iter()
                    .filter(|c| c.variable_saturation != ["1"])
                    .count(),
            ),
        ] {
            assert!(
                4 * proper > cases.len(),
                "{}: {} of {}",
                name,
                proper,
                cases.len()
            );
        }
    }

    /// The questions of #2353 have both answers often enough that each is tested.
    #[test]
    fn test_the_recorded_questions_have_both_answers() {
        let cases = recorded();
        let share = |name: &str, holds: &dyn Fn(&IdealOperationCase) -> bool| {
            let count = cases.iter().filter(|c| holds(c)).count();
            assert!(
                8 * count >= cases.len(),
                "{}: {} of {}",
                name,
                count,
                cases.len()
            );
        };
        share("in the radical only", &|c| {
            c.membership != c.radical_membership
        });
        share("the first probe is a member", &|c| c.membership[0]);
        share("a probe outside the radical", &|c| {
            c.radical_membership.contains(&false)
        });
        for relation in 0..RELATIONS {
            share("a relation holds", &|c| c.relations[relation]);
            share("a relation fails", &|c| !c.relations[relation]);
        }
        let proper = |basis: &[String]| !basis.is_empty() && basis != ["1"];
        share("a proper elimination ideal", &|c| proper(&c.elimination));
        share("a proper pair elimination", &|c| {
            proper(&c.pair_elimination)
        });
        share("a proper sum", &|c| proper(&c.sum));
    }

    /// A wrong answer in any member is reported against its operation.
    #[test]
    fn test_a_corrupted_answer_is_detected() {
        type Flags = fn(&mut IdealOperationCase) -> &mut Vec<bool>;
        let flags: [(&str, Flags); 3] = [
            ("ideal_contains", |c| &mut c.membership),
            ("radical_contains", |c| &mut c.radical_membership),
            ("ideals_equal, is_subideal, is_proper", |c| &mut c.relations),
        ];
        for (name, member) in flags {
            for position in 0..RELATIONS {
                let mut case = recorded().swap_remove(0);
                let flag = &mut member(&mut case)[position];
                *flag = !*flag;
                match case.verify(&F4Options::default()) {
                    Err(IdealOperationFailure::Disagreed { operation, .. }) => {
                        assert_eq!(operation, name)
                    }
                    other => panic!("{} corrupted and the result is {:?}", name, other),
                }
            }
        }

        type Member = fn(&mut IdealOperationCase) -> &mut Vec<String>;
        let members: [(&str, Member); 9] = [
            ("saturate", |c| &mut c.saturation),
            ("ideal_quotient", |c| &mut c.quotient),
            ("intersect", |c| &mut c.intersection),
            ("saturate_by_variable", |c| &mut c.variable_saturation),
            ("eliminate", |c| &mut c.elimination),
            ("eliminate a pair", |c| &mut c.pair_elimination),
            ("ideal_sum", |c| &mut c.sum),
            ("ideal_product", |c| &mut c.product),
            ("ideal_power", |c| &mut c.power),
        ];
        for (name, member) in members {
            let mut case = recorded().swap_remove(0);
            member(&mut case).push("x1^7".to_string());
            match case.verify(&F4Options::default()) {
                Err(IdealOperationFailure::Disagreed { operation, .. }) => {
                    assert_eq!(operation, name)
                }
                other => panic!("{} corrupted and the result is {:?}", name, other),
            }
        }
    }

    #[test]
    fn test_a_case_round_trips_through_its_text() {
        let cases = recorded();
        let text: Vec<String> = cases.iter().map(|c| c.to_string()).collect();
        assert_eq!(read_ideal_operation_cases(&text.join("\n")), Ok(cases));
        assert!(read_ideal_operation_cases("field = 2\n").is_err());
    }

    #[test]
    fn test_an_uninstantiated_ring_is_refused() {
        for (variables, field) in [(5, CaseField::prime(7)), (2, CaseField::prime(11))] {
            assert!(matches!(
                IdealOperationCase::draw(1, variables, field),
                Err(IdealOperationFailure::Unusable(_))
            ));
        }
    }
}
