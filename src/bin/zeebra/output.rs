//! Answers in msolve's `-g 2` layout, with every coefficient and exponent written out.

use std::{cmp::Ordering, ops::Range};

use zeebra::grobner::{ProbabilisticGuarantee, SeedSource};
use zeebra::MonomialOrder;

/// Terms of polynomials printed by Zeebra: coefficients borrowed from the text, and every
/// exponent vector in one flat vector, `width` to a term, with its total degree beside it.
///
/// A basis can run to millions of terms, so nothing here allocates per term or per factor
/// (#1800).
struct Terms<'a> {
    width: usize,
    variables: &'a [String],
    /// Each variable's [`name_key`].
    keys: Vec<Option<u128>>,
    coefficients: Vec<&'a str>,
    exponents: Vec<u64>,
    degrees: Vec<u64>,
}

/// A name of at most 15 bytes as one integer, its length in the top byte, so two names are
/// equal exactly when their keys are. `None` for a longer name, which compares as text.
fn name_key(name: &[u8]) -> Option<u128> {
    (name.len() < 16).then(|| {
        name.iter().fold(0u128, |key, &b| key << 8 | u128::from(b)) | (name.len() as u128) << 120
    })
}

/// The decimal number `text` is, if it is one: ASCII digits only, at least one, below `2^64`.
fn decimal(text: &[u8]) -> Option<u64> {
    if text.is_empty() {
        return None;
    }
    text.iter().try_fold(0u64, |value, &b| {
        b.is_ascii_digit()
            .then(|| value.checked_mul(10)?.checked_add(u64::from(b - b'0')))
            .flatten()
    })
}

impl<'a> Terms<'a> {
    fn new(variables: &'a [String]) -> Self {
        Self {
            width: variables.len(),
            variables,
            keys: variables.iter().map(|v| name_key(v.as_bytes())).collect(),
            coefficients: Vec::new(),
            exponents: Vec::new(),
            degrees: Vec::new(),
        }
    }

    fn exponents(&self, term: usize) -> &[u64] {
        &self.exponents[term * self.width..(term + 1) * self.width]
    }

    /// The index of the variable `name`, looked for from `next` on: factors come in variable
    /// order, so the next name is usually the next variable.
    fn variable(&self, name: &str, next: usize) -> Option<usize> {
        let key = name_key(name.as_bytes());
        (next..self.width)
            .chain(0..next)
            .find(|&at| match (key, self.keys[at]) {
                (Some(key), Some(theirs)) => key == theirs,
                _ => self.variables[at] == name,
            })
    }

    /// Append the terms of `text`, as `polynomial_to_string` prints it: `+`-joined `c*x^e*y`,
    /// `x*y` or `c`. Returns the range of the new terms.
    fn push(&mut self, text: &'a str) -> Result<Range<usize>, String> {
        let first = self.coefficients.len();
        for term in text.split('+') {
            let term = term.trim();
            let mut coefficient = "1";
            let base = self.exponents.len();
            self.exponents.resize(base + self.width, 0);
            let mut next = 0;
            // The `*`-separated factors, as `split('*')` gives them, empty ones included.
            // One pass over each: where it ends, whether it is all digits, and its first `^`.
            let bytes = term.as_bytes();
            let mut start = 0;
            while start <= bytes.len() {
                let (mut end, mut digits, mut caret) = (start, true, None);
                while end < bytes.len() && bytes[end] != b'*' {
                    digits &= bytes[end].is_ascii_digit();
                    if bytes[end] == b'^' && caret.is_none() {
                        caret = Some(end);
                    }
                    end += 1;
                }
                let factor = &term[start..end];
                if digits && end > start {
                    coefficient = factor;
                    start = end + 1;
                    continue;
                }
                let (name, exponent) = match caret {
                    Some(at) => (&term[start..at], &term[at + 1..end]),
                    None => (factor, "1"),
                };
                start = end + 1;
                let at = self
                    .variable(name, next)
                    .ok_or_else(|| format!("unknown variable {:?} in {:?}", name, text))?;
                next = at + 1;
                self.exponents[base + at] += decimal(exponent.as_bytes())
                    .ok_or_else(|| format!("bad exponent in {:?}", text))?;
            }
            self.coefficients.push(coefficient);
            self.degrees.push(self.exponents[base..].iter().sum());
        }
        Ok(first..self.coefficients.len())
    }

    /// Term `a` against term `b` under `order`: lex, or degree first and then the smaller
    /// exponent in the last variable that differs is larger.
    fn compare(&self, a: usize, b: usize, order: MonomialOrder) -> Ordering {
        compare_monomials(
            (self.exponents(a), self.degrees[a]),
            (self.exponents(b), self.degrees[b]),
            order,
        )
    }

    /// `range`'s term indices, descending under `order`. Zeebra's text is usually in that order
    /// already, and then nothing is sorted.
    fn descending(&self, range: Range<usize>, order: MonomialOrder) -> Vec<usize> {
        let mut indices: Vec<usize> = range.collect();
        let sorted = indices
            .windows(2)
            .all(|pair| self.compare(pair[1], pair[0], order) != Ordering::Greater);
        if !sorted {
            indices.sort_by(|&a, &b| self.compare(b, a, order));
        }
        indices
    }

    /// Append the polynomial of these terms as msolve prints it: `1*x^1*y^2+3*y^1+5`.
    fn render(&self, text: &mut String, terms: &[usize]) {
        for (at, &term) in terms.iter().enumerate() {
            if at > 0 {
                text.push('+');
            }
            text.push_str(self.coefficients[term]);
            for (name, &exponent) in self.variables.iter().zip(self.exponents(term)) {
                if exponent > 0 {
                    text.push('*');
                    text.push_str(name);
                    text.push('^');
                    push_decimal(text, exponent);
                }
            }
        }
    }
}

/// The grevlex tie-break between equal degrees: the smaller exponent in the last variable that
/// differs is the larger monomial.
fn reverse_tie(a: &[u64], b: &[u64]) -> Ordering {
    a.iter()
        .zip(b)
        .rev()
        .find(|(x, y)| x != y)
        .map_or(Ordering::Equal, |(x, y)| y.cmp(x))
}

/// Monomial `a` against `b` under `order`, each an exponent vector with its total degree.
fn compare_monomials(a: (&[u64], u64), b: (&[u64], u64), order: MonomialOrder) -> Ordering {
    match order {
        MonomialOrder::Lexicographic => a.0.cmp(b.0),
        _ => a.1.cmp(&b.1).then_with(|| reverse_tie(a.0, b.0)),
    }
}

/// `a` against `b` under `order`.
#[cfg(test)]
fn compare(a: &[u64], b: &[u64], order: MonomialOrder) -> Ordering {
    let degree = |e: &[u64]| e.iter().sum::<u64>();
    compare_monomials((a, degree(a)), (b, degree(b)), order)
}

/// One basis element as msolve prints it, with its leading monomial to sort the basis by.
struct Element {
    text: String,
    leading: Vec<u64>,
    degree: u64,
}

impl Element {
    /// Parse `text`, put its terms in descending order and render them.
    fn render(text: &str, variables: &[String], order: MonomialOrder) -> Result<Self, String> {
        let mut terms = Terms::new(variables);
        let range = terms.push(text)?;
        let sorted = terms.descending(range, order);
        let mut rendered = String::with_capacity(2 * text.len() + 2);
        terms.render(&mut rendered, &sorted);
        let leading = sorted[0];
        Ok(Self {
            text: rendered,
            leading: terms.exponents(leading).to_vec(),
            degree: terms.degrees[leading],
        })
    }
}

/// Below this many bytes of basis text a single thread renders it: a worker costs more to start.
const PARALLEL_RENDER_BYTES: usize = 1 << 20;

/// [`Element::render`] on every element, on up to `threads` workers (#1800): elements render
/// independently, and each worker takes the next unclaimed one.
fn render_elements(
    elements: &[String],
    variables: &[String],
    order: MonomialOrder,
    threads: usize,
) -> Result<Vec<Element>, String> {
    let bytes: usize = elements.iter().map(String::len).sum();
    let workers = threads.min(elements.len());
    if workers <= 1 || bytes < PARALLEL_RENDER_BYTES {
        return elements
            .iter()
            .map(|element| Element::render(element, variables, order))
            .collect();
    }
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut done: Vec<(usize, Result<Element, String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut mine = Vec::new();
                    loop {
                        let at = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                        let Some(element) = elements.get(at) else {
                            return mine;
                        };
                        mine.push((at, Element::render(element, variables, order)));
                    }
                })
            })
            .collect();
        handles
            .into_iter()
            .flat_map(|handle| handle.join().expect("a render worker panicked"))
            .collect()
    });
    done.sort_unstable_by_key(|(at, _)| *at);
    done.into_iter().map(|(_, element)| element).collect()
}

/// Append `value` in decimal, without the formatting machinery.
fn push_decimal(text: &mut String, mut value: u64) {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    loop {
        at -= 1;
        digits[at] = b'0' + (value % 10) as u8;
        value /= 10;
        if value == 0 {
            break;
        }
    }
    text.push_str(std::str::from_utf8(&digits[at..]).expect("ASCII digits"));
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
    threads: usize,
) -> Result<String, String> {
    basis_with(
        elements,
        variables,
        characteristic,
        order,
        Vec::new(),
        guarantee,
        threads,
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
    threads: usize,
) -> Result<String, String> {
    basis_with(
        elements,
        retained,
        characteristic,
        MonomialOrder::GradedReverseLexicographic,
        vec![("eliminated variables", eliminated.join(", "))],
        guarantee,
        threads,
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
    threads: usize,
) -> Result<String, String> {
    basis_with(
        elements,
        variables,
        characteristic,
        MonomialOrder::GradedReverseLexicographic,
        vec![("saturated by", by.trim().to_string())],
        guarantee,
        threads,
    )
}

/// Whether no term of `element` involves any of the first `count` variables.
pub fn free_of_first(element: &str, variables: &[String], count: usize) -> Result<bool, String> {
    let mut terms = Terms::new(variables);
    let range = terms.push(element)?;
    Ok(range
        .into_iter()
        .all(|term| terms.exponents(term)[..count].iter().all(|&e| e == 0)))
}

/// The exponent vector of a monomial as `monomial_to_string` prints it, such as `x^2*y` or `1`.
pub fn exponents(monomial: &str, variables: &[String]) -> Result<Vec<u64>, String> {
    let mut terms = Terms::new(variables);
    match terms.push(monomial)?.len() {
        1 => Ok(terms.exponents(0).to_vec()),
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
    threads: usize,
) -> Result<String, String> {
    let mut parsed = render_elements(elements, variables, order, threads)?;
    parsed.sort_by(|a, b| compare_monomials((&a.leading, a.degree), (&b.leading, b.degree), order));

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
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable order", variables.join(", ")),
        ("monomial order", order_name.to_string()),
    ];
    fields.extend(extra);
    fields.push(("length of basis", length));
    fields.extend(guarantee_fields(guarantee));
    // `list`'s layout, written straight into the answer: one buffer for the whole basis.
    let mut text = header(title, &fields);
    text.reserve(parsed.iter().map(|e| e.text.len() + 2).sum::<usize>() + 4);
    text.push('[');
    for (at, element) in parsed.iter().enumerate() {
        if at > 0 {
            text.push_str(",\n");
        }
        text.push_str(&element.text);
    }
    text.push_str("]:\n");
    Ok(text)
}

/// The univariate eliminant in the last variable.
pub fn eliminant(
    element: &str,
    variables: &[String],
    characteristic: &str,
    guarantee: Option<&ProbabilisticGuarantee>,
) -> Result<String, String> {
    let mut terms = Terms::new(variables);
    let range = terms.push(element)?;
    let sorted = terms.descending(range, MonomialOrder::Lexicographic);
    let degree = sorted.first().map_or(0, |&t| terms.degrees[t]);
    let mut rendered = String::new();
    terms.render(&mut rendered, &sorted);
    let mut fields = vec![
        ("field characteristic", characteristic.to_string()),
        ("variable", variables.last().cloned().unwrap_or_default()),
        ("degree", degree.to_string()),
    ];
    fields.extend(guarantee_fields(guarantee));
    Ok(header("Univariate eliminant data", &fields) + &list(&[rendered]))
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
            1,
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
            1,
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

    // #1800: a basis past the parallel threshold prints the same bytes on one worker or four,
    // its terms given out of order and its elements out of leading-monomial order.
    #[test]
    fn test_parallel_rendering_prints_the_serial_bytes() {
        let variables = names(&["x", "y", "z"]);
        let elements: Vec<String> = (0..300u64)
            .rev()
            .map(|k| {
                let mut terms = vec![format!("x^{}", 40 + k)];
                for at in 0..300u64 {
                    let (a, b, c) = ((at * 7 + k) % 13, (at * 5) % 11, at % 17);
                    terms.push(format!("{}*x^{}*y^{}*z^{}", 1 + (at * k) % 97, a, b, c));
                }
                terms.reverse();
                terms.join("+")
            })
            .collect();
        assert!(elements.iter().map(String::len).sum::<usize>() > PARALLEL_RENDER_BYTES);
        for order in [
            MonomialOrder::GradedReverseLexicographic,
            MonomialOrder::Lexicographic,
        ] {
            let serial = basis(&elements, &variables, "101", order, None, 1).unwrap();
            let parallel = basis(&elements, &variables, "101", order, None, 4).unwrap();
            assert!(serial == parallel, "{:?}", order);
        }
    }

    // #1800: the one-pass parser reads what `split` did: names that prefix one another, factors
    // out of variable order, a repeated variable, and the two errors.
    #[test]
    fn test_terms_parse_every_factor_shape() {
        let variables = names(&["x1", "x10", "x11", "y"]);
        let mut terms = Terms::new(&variables);
        let range = terms.push("7*x10^12*x1+x11*y^3*x1+x10*x10+5").unwrap();
        let read: Vec<(&str, &[u64])> = range
            .map(|t| (terms.coefficients[t], terms.exponents(t)))
            .collect();
        assert_eq!(
            read,
            vec![
                ("7", &[1, 12, 0, 0][..]),
                ("1", &[1, 0, 1, 3][..]),
                ("1", &[0, 2, 0, 0][..]),
                ("5", &[0, 0, 0, 0][..]),
            ]
        );
        assert_eq!(terms.degrees, vec![13, 5, 2, 0]);
        let long = names(&["a_very_long_variable_name", "b"]);
        assert_eq!(
            exponents("b*a_very_long_variable_name^2", &long).unwrap(),
            vec![2, 1]
        );
        for bad in ["z", "x1^", "x1^a", "x1*", "x1^99999999999999999999"] {
            assert!(Terms::new(&variables).push(bad).is_err(), "{:?}", bad);
        }
    }

    #[test]
    fn test_elimination_names_what_it_eliminated() {
        let out = elimination(
            &["y^2*z+32002".into()],
            &names(&["y", "z"]),
            &names(&["x"]),
            "32003",
            None,
            1,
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
