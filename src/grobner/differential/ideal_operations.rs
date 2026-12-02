//! Saturation, ideal quotients and intersections, compared with Singular (#1356).
//!
//! Singular answers by a different route from [`saturate`] and its neighbours: its kernel
//! `quotient` and `intersect` compute syzygies, and the saturation here is the chain `I : g`,
//! `(I : g) : g`, ... run until it stops growing. Zeebra eliminates an added variable. An agreement
//! is therefore between two constructions and not two copies of one.
//!
//! # What a case asks
//! A random ideal is usually coprime to a random `g`, and then `I : g = I` checks nothing. The
//! ideal drawn here is `⟨g²·f₁, g·f₂, ...⟩` for a nonconstant `g`, which vanishes on `g = 0`.
//! [`saturate_by_variable`] needs a homogeneous ideal, so it is asked about `⟨x·h₁, h₂, ...⟩`,
//! where `hᵢ` is `fᵢ` with each term padded by powers of the variable `x` it saturates by. Both
//! take fewer equations than variables where they can: a square homogeneous system usually
//! saturates to the unit ideal.
//!
//! The products are formed by Zeebra, which does not weaken the check: both sides are then given
//! the same text, and what Singular read is compared before any answer is.
//!
//! # CI does not need Singular
//! The cases of a sweep are written to `ideal_operations.txt` and replayed by an ordinary test. The
//! file's header is the command that wrote it.

use std::fmt::{Display, Formatter};

use crate::{
    fields::{Gf256, Gf256Mq, PrimeFieldElement64},
    grobner::{
        ideal_quotient, intersect, saturate, saturate_by_variable, F4Options, IdealOperationError,
    },
    KnownOrder, Monomial, MultivariatePolynomial,
};

use super::{
    check::{GF256MQ_MODULUS, GF256_MODULUS},
    comparison::SOURCE_ORDER,
    field::CaseField,
    generator::{GeneratedSystem, SystemShape},
    singular::{check_minpoly, collect, marker, OracleError, SingularOracle, MAX_CHARACTERISTIC},
    text::polynomial_to_string,
};

/// Variable counts the ideal-operation sweep can check. Each elimination runs one wider.
pub const OPERATION_VARIABLES: &[usize] = &[2, 3, 4];

/// One question about four ideal operations, and Singular's answers once it has been asked.
///
/// Every polynomial is in Zeebra's syntax. The four answers are reduced grevlex bases up to a
/// scalar on each element, in any order.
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
}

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

    /// Zeebra's four answers under `f4`, compared with the recorded ones.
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
    Ok(IdealOperationCase {
        saturation: list("@sat")?,
        quotient: list("@quo")?,
        intersection: list("@cap")?,
        variable_saturation: list("@var")?,
        ..question
    })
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
    ] {
        script.push_str(&format!(
            "ideal op{0} = {1};\nprintf(\"@{0}size %s\", ncols(op{0}));\n\
             for (k = 1; k <= ncols(op{0}); k++) {{ printf(\"@{0} %s\", op{0}[k]); }}\n",
            name, value
        ));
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
    ] {
        let answer = answer.map_err(IdealOperationFailure::Zeebra)?;
        compare::<N, F>(operation, &render_all(&answer, &names), recorded, &names)?;
    }
    Ok(())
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
        ] {
            writeln!(f, "{} = {}", key, list.join(", "))?;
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
        .map(read_case)
        .collect()
}

fn read_case(lines: &[&str]) -> Result<IdealOperationCase, String> {
    let value = |key: &str| -> Result<&str, String> {
        lines
            .iter()
            .find_map(|line| line.strip_prefix(key)?.strip_prefix(" ="))
            .map(str::trim)
            .ok_or_else(|| format!("no {:?} in {:?}", key, lines))
    };
    let list = |key: &str| -> Result<Vec<String>, String> {
        Ok(match value(key)? {
            "" => Vec::new(),
            value => value.split(", ").map(str::to_string).collect(),
        })
    };
    Ok(IdealOperationCase {
        field: value("field")?.parse()?,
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
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::grobner::differential::check::SUPPORTED_FIELDS;

    fn recorded() -> Vec<IdealOperationCase> {
        read_ideal_operation_cases(include_str!("ideal_operations.txt")).expect("a readable table")
    }

    /// The four operations agree with every answer Singular recorded.
    #[test]
    fn test_every_recorded_case_agrees_with_singular() {
        for case in recorded() {
            if let Err(failure) = case.verify(&F4Options::default()) {
                panic!("{}\n{}", failure, case);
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

    /// A wrong answer in any of the four members is reported against that operation.
    #[test]
    fn test_a_corrupted_answer_is_detected() {
        type Member = fn(&mut IdealOperationCase) -> &mut Vec<String>;
        let members: [(&str, Member); 4] = [
            ("saturate", |c| &mut c.saturation),
            ("ideal_quotient", |c| &mut c.quotient),
            ("intersect", |c| &mut c.intersection),
            ("saturate_by_variable", |c| &mut c.variable_saturation),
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
