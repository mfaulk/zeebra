//! What the constraint-system importers share: the JSON their producers write, and polynomials over a
//! system's columns, expanded and written as a [`Ccs`] (#1368).

use std::{collections::BTreeMap, str::FromStr};

use crate::{
    ccs::{Ccs, CcsError, SparseMatrix, Term},
    KnownOrder,
};

/// Monomials as sorted columns, with repeats.
pub(crate) type Expanded<F> = BTreeMap<Vec<u32>, F>;

pub(crate) fn constant<F: KnownOrder>(value: F) -> Expanded<F> {
    let mut polynomial = Expanded::new();
    accumulate(&mut polynomial, Vec::new(), value);
    polynomial
}

/// `x + scale·y`.
pub(crate) fn add<F: KnownOrder>(mut x: Expanded<F>, y: &Expanded<F>, scale: F) -> Expanded<F> {
    for (monomial, c) in y {
        accumulate(&mut x, monomial.clone(), scale * *c);
    }
    x
}

/// `x·y`.
pub(crate) fn multiply<F: KnownOrder>(x: &Expanded<F>, y: &Expanded<F>) -> Expanded<F> {
    let mut product = Expanded::new();
    for (a, c) in x {
        for (b, d) in y {
            let mut monomial = [a.as_slice(), b].concat();
            monomial.sort_unstable();
            accumulate(&mut product, monomial, *c * *d);
        }
    }
    product
}

pub(crate) fn accumulate<F: KnownOrder>(
    polynomial: &mut Expanded<F>,
    monomial: Vec<u32>,
    value: F,
) {
    let sum = polynomial.get(&monomial).map_or(value, |c| *c + value);
    if sum.is_zero() {
        polynomial.remove(&monomial);
    } else {
        polynomial.insert(monomial, sum);
    }
}

/// One matrix for every row's linear part, then one group of `degree` matrices for each nonlinear
/// monomial a row can have, whose product is that monomial. A row with fewer monomials leaves a
/// group empty, and a shorter monomial fills up with the constant column.
pub(crate) fn to_ccs<F: KnownOrder>(
    polynomials: &[Expanded<F>],
    columns: usize,
) -> Result<Ccs<F>, CcsError> {
    let nonlinear = |p: &Expanded<F>| p.keys().filter(|m| m.len() > 1).count();
    let degree = polynomials
        .iter()
        .flat_map(BTreeMap::keys)
        .map(Vec::len)
        .max();
    let degree = degree.unwrap_or(0);
    let groups = polynomials.iter().map(nonlinear).max().unwrap_or(0);
    let mut matrices = vec![vec![Vec::new(); polynomials.len()]; 1 + groups * degree];
    for (row, polynomial) in polynomials.iter().enumerate() {
        let mut group = 0;
        for (monomial, c) in polynomial {
            if monomial.len() <= 1 {
                // The empty monomial sorts first, so the columns stay in order.
                matrices[0][row].push((monomial.first().copied().unwrap_or(0), *c));
                continue;
            }
            for k in 0..degree {
                let column = monomial.get(k).copied().unwrap_or(0);
                let value = if k == 0 { *c } else { F::one() };
                matrices[1 + group * degree + k][row].push((column, value));
            }
            group += 1;
        }
    }
    let matrices = matrices
        .into_iter()
        .map(|rows| SparseMatrix::new(columns, rows));
    let matrices = matrices.collect::<Result<Vec<_>, _>>()?;
    let term = |matrices| Term {
        coefficient: F::one(),
        matrices,
    };
    let products = (0..groups).map(|g| term((1 + g * degree..=(g + 1) * degree).collect()));
    let terms = std::iter::once(term(vec![0])).chain(products).collect();
    Ccs::new(polynomials.len(), columns, matrices, terms)
}

// === the JSON ===

/// The JSON the producers write: no fractions, exponents, booleans or nulls. Escapes stay as written.
#[derive(Debug)]
pub(crate) enum Json<'a> {
    /// Digits, after a sign if there is one.
    Number(&'a str),
    String(&'a str),
    Array(Vec<Json<'a>>),
    Object(Vec<(&'a str, Json<'a>)>),
}

impl<'a> Json<'a> {
    pub(crate) fn field(&self, name: &str) -> Option<&Json<'a>> {
        match self {
            Json::Object(fields) => fields.iter().find(|(n, _)| *n == name).map(|(_, v)| v),
            _ => None,
        }
    }

    pub(crate) fn as_number<T: FromStr>(&self) -> Option<T> {
        match self {
            Json::Number(digits) => digits.parse().ok(),
            _ => None,
        }
    }

    pub(crate) fn number(&self, name: &str) -> Option<u64> {
        self.field(name)?.as_number()
    }

    /// An enum variant with data: an object of one field.
    pub(crate) fn variant(&self) -> Option<(&'a str, &Json<'a>)> {
        match self {
            Json::Object(fields) => match fields.as_slice() {
                [(name, value)] => Some((name, value)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// Bounds the recursion here and over what is read.
const MAX_DEPTH: usize = 256;

/// The byte offset, and what was expected there.
pub(crate) type SyntaxError = (usize, &'static str);

pub(crate) fn read_json(text: &str) -> Result<Json<'_>, SyntaxError> {
    let mut reader = Reader { text, offset: 0 };
    let root = reader.value(0)?;
    match reader.peek() {
        None => Ok(root),
        Some(_) => reader.fail("the end of the file"),
    }
}

struct Reader<'a> {
    text: &'a str,
    offset: usize,
}

impl<'a> Reader<'a> {
    fn fail<T>(&self, expected: &'static str) -> Result<T, SyntaxError> {
        Err((self.offset, expected))
    }

    fn peek(&mut self) -> Option<u8> {
        let rest = &self.text[self.offset..];
        self.offset += rest.len() - rest.trim_start_matches([' ', '\t', '\r', '\n']).len();
        self.text.as_bytes().get(self.offset).copied()
    }

    fn eat(&mut self, byte: u8) -> bool {
        let found = self.peek() == Some(byte);
        self.offset += usize::from(found);
        found
    }

    fn string(&mut self) -> Result<&'a str, SyntaxError> {
        if !self.eat(b'"') {
            return self.fail("a string");
        }
        let rest = &self.text[self.offset..];
        let mut escaped = false;
        let end = rest.bytes().position(|byte| {
            let ends = byte == b'"' && !escaped;
            escaped = byte == b'\\' && !escaped;
            ends
        });
        match end {
            Some(end) => {
                self.offset += end + 1;
                Ok(&rest[..end])
            }
            None => self.fail("the end of a string"),
        }
    }

    /// Items up to `close`, separated by commas.
    fn list<T>(
        &mut self,
        close: u8,
        mut item: impl FnMut(&mut Self) -> Result<T, SyntaxError>,
    ) -> Result<Vec<T>, SyntaxError> {
        let mut items = Vec::new();
        if self.eat(close) {
            return Ok(items);
        }
        loop {
            items.push(item(self)?);
            if self.eat(close) {
                return Ok(items);
            }
            if !self.eat(b',') {
                return self.fail("a comma or a closing bracket");
            }
        }
    }

    fn value(&mut self, depth: usize) -> Result<Json<'a>, SyntaxError> {
        if depth > MAX_DEPTH {
            return self.fail("shallower nesting");
        }
        match self.peek() {
            Some(b'[') => {
                self.offset += 1;
                let items = self.list(b']', |reader| reader.value(depth + 1))?;
                Ok(Json::Array(items))
            }
            Some(b'{') => {
                self.offset += 1;
                let fields = self.list(b'}', |reader| {
                    let name = reader.string()?;
                    if !reader.eat(b':') {
                        return reader.fail("a colon");
                    }
                    Ok((name, reader.value(depth + 1)?))
                })?;
                Ok(Json::Object(fields))
            }
            Some(b'"') => Ok(Json::String(self.string()?)),
            Some(b'-' | b'0'..=b'9') => {
                let rest = &self.text[self.offset..];
                let sign = usize::from(rest.starts_with('-'));
                let digits = rest[sign..].bytes().take_while(u8::is_ascii_digit).count();
                if digits == 0 {
                    return self.fail("a digit");
                }
                self.offset += sign + digits;
                Ok(Json::Number(&rest[..sign + digits]))
            }
            _ => self.fail("a value"),
        }
    }
}
