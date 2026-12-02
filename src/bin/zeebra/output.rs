//! Answers in msolve's `-g 2` layout, with every coefficient and exponent written out.

use std::cmp::Ordering;

use zeebra::grobner::{ProbabilisticGuarantee, SeedSource};
use zeebra::MonomialOrder;

/// One term of a polynomial printed by Zeebra: its coefficient and exponent vector.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Term {
    coefficient: String,
    exponents: Vec<u64>,
}

/// The terms of `text`, as `polynomial_to_string` prints it: `+`-joined `c*x^e*y`, `x*y` or `c`.
fn terms(text: &str, variables: &[String]) -> Result<Vec<Term>, String> {
    text.split('+')
        .map(|term| {
            let mut coefficient = "1".to_string();
            let mut exponents = vec![0; variables.len()];
            for factor in term.trim().split('*') {
                if factor.chars().all(|c| c.is_ascii_digit()) && !factor.is_empty() {
                    coefficient = factor.to_string();
                    continue;
                }
                let (name, exponent) = factor.split_once('^').unwrap_or((factor, "1"));
                let at = variables
                    .iter()
                    .position(|variable| variable == name)
                    .ok_or_else(|| format!("unknown variable {:?} in {:?}", name, text))?;
                exponents[at] += exponent
                    .parse::<u64>()
                    .map_err(|_| format!("bad exponent in {:?}", text))?;
            }
            Ok(Term {
                coefficient,
                exponents,
            })
        })
        .collect()
}

/// `a` against `b` under `order`.
fn compare(a: &[u64], b: &[u64], order: MonomialOrder) -> Ordering {
    match order {
        MonomialOrder::Lexicographic => a.cmp(b),
        // Degree first, then the smaller exponent in the last variable that differs is larger.
        _ => {
            let degree = |e: &[u64]| e.iter().sum::<u64>();
            degree(a).cmp(&degree(b)).then_with(|| {
                a.iter()
                    .zip(b)
                    .rev()
                    .find(|(x, y)| x != y)
                    .map_or(Ordering::Equal, |(x, y)| y.cmp(x))
            })
        }
    }
}

/// One polynomial as msolve prints it: `1*x^1*y^2+3*y^1+5`.
fn render(terms: &[Term], variables: &[String]) -> String {
    terms
        .iter()
        .map(|term| {
            let mut text = term.coefficient.clone();
            for (name, &exponent) in variables.iter().zip(&term.exponents) {
                if exponent > 0 {
                    text.push_str(&format!("*{}^{}", name, exponent));
                }
            }
            text
        })
        .collect::<Vec<_>>()
        .join("+")
}

/// A bracketed list, one element per line, closed by `]:`.
fn list(elements: &[String]) -> String {
    format!("[{}]:\n", elements.join(",\n"))
}

/// The `#key: value` header block, values aligned in one column as msolve aligns them.
fn header(title: &str, fields: &[(&str, String)]) -> String {
    let mut text = format!("#{}\n#---\n", title);
    for (key, value) in fields {
        text.push_str(&format!("{:<23}{}\n", format!("#{}:", key), value));
    }
    text.push_str("#---\n");
    text
}

/// The header lines a probabilistic answer adds (#1336): that it is one, the probability it is
/// wrong, and the seed that reproduces it. An exact answer adds none, so it stays msolve's.
fn guarantee_fields(guarantee: Option<&ProbabilisticGuarantee>) -> Vec<(&'static str, String)> {
    let Some(guarantee) = guarantee else {
        return Vec::new();
    };
    if guarantee.is_exact() {
        return vec![("answer", "exact, after a probabilistic attempt".to_string())];
    }
    let bound = guarantee.wrong_output_bound();
    let bits = -bound.log2();
    let bound = if bits.fract() == 0.0 {
        format!("2^-{}", bits)
    } else {
        format!("{:e}", bound)
    };
    let source = match guarantee.seed_source {
        SeedSource::Fixed => "given",
        SeedSource::Entropy => "drawn",
    };
    vec![
        ("answer", "probabilistic".to_string()),
        ("error bound", bound),
        ("seed", format!("{} ({})", guarantee.seed, source)),
    ]
}

/// A basis under `order`, sorted by increasing leading monomial as msolve sorts it.
///
/// `title` and `order_name` are msolve's for grevlex. msolve has no lex-basis output, so the lex
/// basis uses the same layout with `lexicographical` in the order line.
pub fn basis(
    elements: &[String],
    variables: &[String],
    characteristic: &str,
    order: MonomialOrder,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    basis_with(
        elements,
        variables,
        characteristic,
        order,
        Vec::new(),
        guarantee,
    )
}

/// The elimination ideal `I ∩ k[retained]` (#1357): its reduced grevlex basis in the retained
/// variables, in the `gb` layout with an `#eliminated variables` line.
pub fn elimination(
    elements: &[String],
    retained: &[String],
    eliminated: &[String],
    characteristic: &str,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    basis_with(
        elements,
        retained,
        characteristic,
        MonomialOrder::GradedReverseLexicographic,
        vec![("eliminated variables", eliminated.join(", "))],
        guarantee,
    )
}

/// The saturation `I : g^∞` (#1357): its reduced grevlex basis, in the `gb` layout with a
/// `#saturated by` line.
pub fn saturation(
    elements: &[String],
    variables: &[String],
    by: &str,
    characteristic: &str,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    basis_with(
        elements,
        variables,
        characteristic,
        MonomialOrder::GradedReverseLexicographic,
        vec![("saturated by", by.trim().to_string())],
        guarantee,
    )
}

/// Whether no term of `element` involves any of the first `count` variables.
pub fn free_of_first(element: &str, variables: &[String], count: usize) -> Result<bool, String> {
    Ok(terms(element, variables)?
        .iter()
        .all(|term| term.exponents[..count].iter().all(|&e| e == 0)))
}

/// The exponent vector of a monomial as `monomial_to_string` prints it, such as `x^2*y` or `1`.
pub fn exponents(monomial: &str, variables: &[String]) -> Result<Vec<u64>, String> {
    match terms(monomial, variables)?.as_slice() {
        [term] => Ok(term.exponents.clone()),
        _ => Err(format!("{:?} is not a monomial", monomial)),
    }
}

/// What `--task dimension` reports, from the Hilbert series `numerator / (1 − t)^n` of the
/// leading-term ideal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Dimension {
    /// The Krull dimension of `R/I`; `None` for the unit ideal.
    pub krull: Option<usize>,
    /// The degree: `h(1)` once the series is written `h(t) / (1 − t)^krull`.
    pub degree: i128,
    /// `h`, lowest degree first.
    pub numerator: Vec<i128>,
}

impl Dimension {
    /// The pole order at `t = 1` is the Krull dimension; dividing `(1 − t)` out of the numerator
    /// until `t = 1` is no longer a root leaves `h`, and `h(1)` is the degree.
    pub fn from_series(numerator: &[i128], variables: usize) -> Self {
        let mut h: Vec<i128> = numerator.to_vec();
        while h.len() > 1 && h.last() == Some(&0) {
            h.pop();
        }
        if h.iter().all(|&c| c == 0) {
            return Self {
                krull: None,
                degree: 0,
                numerator: vec![0],
            };
        }
        let mut divided = 0;
        while divided < variables && h.iter().sum::<i128>() == 0 {
            // h = (1 − t) q, so q_j = h_0 + ... + h_j, and the last partial sum is h(1) = 0.
            let mut sum = 0;
            h = h[..h.len() - 1]
                .iter()
                .map(|c| {
                    sum += c;
                    sum
                })
                .collect();
            divided += 1;
        }
        Self {
            krull: Some(variables - divided),
            degree: h.iter().sum(),
            numerator: h,
        }
    }
}

/// `--task dimension`'s answer: the dimension and degree in the header and as the data list
/// `[dimension, degree]`, with `-1` the dimension of the unit ideal.
pub fn dimension(
    answer: &Dimension,
    variables: &[String],
    characteristic: &str,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> String {
    let krull = answer.krull.map_or(-1, |d| d as i64);
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable order", variables.join(", ")),
        (
            "monomial order",
            "graded reverse lexicographical".to_string(),
        ),
        (
            "krull dimension",
            match answer.krull {
                Some(d) => d.to_string(),
                None => "-1 (the unit ideal)".to_string(),
            },
        ),
        ("degree", answer.degree.to_string()),
    ];
    if answer.krull == Some(0) {
        fields.push(("quotient dimension", answer.degree.to_string()));
    }
    let numerator: Vec<String> = answer.numerator.iter().map(i128::to_string).collect();
    fields.push(("hilbert numerator", format!("[{}]", numerator.join(", "))));
    fields.push((
        "hilbert denominator",
        format!("(1-t)^{}", answer.krull.unwrap_or(0)),
    ));
    fields.extend(guarantee_fields(guarantee));
    header("Dimension data", &fields) + &list(&[format!("{}, {}", krull, answer.degree)])
}

/// [`basis`], with `extra` header lines after the monomial order.
fn basis_with(
    elements: &[String],
    variables: &[String],
    characteristic: &str,
    order: MonomialOrder,
    extra: Vec<(&'static str, String)>,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    let mut parsed = elements
        .iter()
        .map(|element| {
            let mut terms = terms(element, variables)?;
            terms.sort_by(|a, b| compare(&b.exponents, &a.exponents, order));
            Ok(terms)
        })
        .collect::<Result<Vec<_>, String>>()?;
    parsed.sort_by(|a, b| compare(&a[0].exponents, &b[0].exponents, order));

    let (title, order_name) = match order {
        MonomialOrder::Lexicographic => (
            "Reduced lexicographical Groebner basis data",
            "lexicographical",
        ),
        _ => (
            "Reduced Groebner basis data",
            "graded reverse lexicographical",
        ),
    };
    let length = match parsed.len() {
        0 => "0 elements".to_string(),
        1 => "1 element".to_string(),
        n => format!("{} elements sorted by increasing leading monomials", n),
    };
    let rendered: Vec<String> = parsed.iter().map(|t| render(t, variables)).collect();
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable order", variables.join(", ")),
        ("monomial order", order_name.to_string()),
    ];
    fields.extend(extra);
    fields.push(("length of basis", length));
    fields.extend(guarantee_fields(guarantee));
    Ok(header(title, &fields) + &list(&rendered))
}

/// The univariate eliminant in the last variable.
pub fn eliminant(
    element: &str,
    variables: &[String],
    characteristic: &str,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    let mut terms = terms(element, variables)?;
    terms.sort_by(|a, b| b.exponents.cmp(&a.exponents));
    let degree = terms.first().map_or(0, |t| t.exponents.iter().sum::<u64>());
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable", variables.last().cloned().unwrap_or_default()),
        ("degree", degree.to_string()),
    ];
    fields.extend(guarantee_fields(guarantee));
    Ok(header("Univariate eliminant data", &fields) + &list(&[render(&terms, variables)]))
}

/// Points over the base field, each in the declared variable order.
pub fn solutions(points: &[Vec<String>], variables: &[String], characteristic: &str) -> String {
    let rendered: Vec<String> = points
        .iter()
        .map(|point| format!("[{}]", point.join(", ")))
        .collect();
    header(
        "Solutions over the base field",
        &[
            ("field characteristic", characteristic.to_string()),
            ("variable order", variables.join(", ")),
            ("number of solutions", points.len().to_string()),
        ],
    ) + &list(&rendered)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(list: &[&str]) -> Vec<String> {
        list.iter().map(|s| s.to_string()).collect()
    }

    // The layout and rendering of msolve's own `-g 2` output, sorted as msolve sorts it.
    #[test]
    fn test_basis_matches_msolves_layout() {
        let variables = names(&["x", "y"]);
        let out = basis(
            &["y^3+6".into(), "x*y+2*y".into(), "x^2+6*y+1".into()],
            &variables,
            "7",
            MonomialOrder::GradedReverseLexicographic,
            None,
        )
        .unwrap();
        assert_eq!(
            out,
            "\
#Reduced Groebner basis data
#---
#field characteristic: 7
#variable order:       x, y
#monomial order:       graded reverse lexicographical
#length of basis:      3 elements sorted by increasing leading monomials
#---
[1*x^1*y^1+2*y^1,
1*x^2+6*y^1+1,
1*y^3+6]:
"
        );
    }

    #[test]
    fn test_grevlex_breaks_degree_ties_from_the_last_variable() {
        let order = MonomialOrder::GradedReverseLexicographic;
        // x*z < y^2 in grevlex with x > y > z.
        assert_eq!(compare(&[1, 0, 1], &[0, 2, 0], order), Ordering::Less);
        assert_eq!(compare(&[2, 0, 0], &[1, 1, 0], order), Ordering::Greater);
        assert_eq!(compare(&[0, 0, 3], &[1, 0, 0], order), Ordering::Greater);
        assert_eq!(
            compare(&[0, 0, 3], &[1, 0, 0], MonomialOrder::Lexicographic),
            Ordering::Less
        );
    }

    #[test]
    fn test_a_single_element_basis_says_so() {
        let out = basis(
            &["1".into()],
            &names(&["x"]),
            "5",
            MonomialOrder::Lexicographic,
            None,
        )
        .unwrap();
        assert!(out.contains("#length of basis:      1 element\n"));
        assert!(out.contains("#monomial order:       lexicographical\n"));
        assert!(out.ends_with("[1]:\n"));
    }

    #[test]
    fn test_solutions_list_and_empty_list() {
        let variables = names(&["x", "y"]);
        let out = solutions(&[vec!["1".into(), "2".into()]], &variables, "7");
        assert!(out.ends_with("#---\n[[1, 2]]:\n"));
        assert!(solutions(&[], &variables, "7").ends_with("#number of solutions:  0\n#---\n[]:\n"));
    }

    // #1357: the pole order at t = 1 is the dimension and h(1) the degree.
    #[test]
    fn test_dimension_reads_the_hilbert_series() {
        // R/(x^2-1, y^2-1): (1 - t^2)^2 / (1 - t)^2, four points.
        let points = Dimension::from_series(&[1, 0, -2, 0, 1], 2);
        assert_eq!(points.krull, Some(0));
        assert_eq!(
            (points.degree, points.numerator.clone()),
            (4, vec![1, 2, 1])
        );
        // R/(x*y): (1 - t^2) / (1 - t)^2 = (1 + t) / (1 - t), two lines.
        let lines = Dimension::from_series(&[1, 0, -1], 2);
        assert_eq!((lines.krull, lines.degree), (Some(1), 2));
        // The zero ideal and the unit ideal.
        assert_eq!(Dimension::from_series(&[1], 3).krull, Some(3));
        let unit = Dimension::from_series(&[0], 2);
        assert_eq!((unit.krull, unit.degree), (None, 0));
        let out = dimension(&points, &names(&["x", "y"]), "7", None);
        assert!(out.starts_with("#Dimension data\n#---\n"), "{}", out);
        assert!(out.contains("#krull dimension:      0\n"), "{}", out);
        assert!(out.contains("#quotient dimension:   4\n"), "{}", out);
        assert!(out.ends_with("#---\n[0, 4]:\n"), "{}", out);
        let unit = dimension(&unit, &names(&["x", "y"]), "7", None);
        assert!(unit.ends_with("[-1, 0]:\n"), "{}", unit);
        assert!(!unit.contains("quotient dimension"));
    }

    #[test]
    fn test_elimination_names_what_it_eliminated() {
        let out = elimination(
            &["y^2*z+32002".into()],
            &names(&["y", "z"]),
            &names(&["x"]),
            "32003",
            None,
        )
        .unwrap();
        assert!(out.contains("#variable order:       y, z\n"), "{}", out);
        assert!(out.contains("#eliminated variables: x\n"), "{}", out);
        assert!(out.ends_with("[1*y^2*z^1+32002]:\n"), "{}", out);
        let variables = names(&["x", "y", "z"]);
        assert!(free_of_first("y^2*z+32002", &variables, 1).unwrap());
        assert!(!free_of_first("x*z+1", &variables, 1).unwrap());
        assert_eq!(exponents("x^2*z", &variables).unwrap(), vec![2, 0, 1]);
        assert_eq!(exponents("1", &variables).unwrap(), vec![0, 0, 0]);
    }
}
