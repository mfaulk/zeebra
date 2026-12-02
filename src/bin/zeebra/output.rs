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
    characteristic: u64,
    order: MonomialOrder,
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
        1 => "1 element".to_string(),
        n => format!("{} elements sorted by increasing leading monomials", n),
    };
    let rendered: Vec<String> = parsed.iter().map(|t| render(t, variables)).collect();
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable order", variables.join(", ")),
        ("monomial order", order_name.to_string()),
        ("length of basis", length),
    ];
    fields.extend(guarantee_fields(guarantee));
    Ok(header(title, &fields) + &list(&rendered))
}

/// The univariate eliminant in the last variable.
pub fn eliminant(
    element: &str,
    variables: &[String],
    characteristic: u64,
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
pub fn solutions(points: &[Vec<String>], variables: &[String], characteristic: u64) -> String {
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
            7,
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
            5,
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
        let out = solutions(&[vec!["1".into(), "2".into()]], &variables, 7);
        assert!(out.ends_with("#---\n[[1, 2]]:\n"));
        assert!(solutions(&[], &variables, 7).ends_with("#number of solutions:  0\n#---\n[]:\n"));
    }
}
