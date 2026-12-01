// The count behind #1421: what grobx's input preprocessing would find in a system. Generators are
// maps from exponent vectors to residues of a prime below 2^64, so one routine serves every field
// the corpora use and no engine type is involved.
//
// Two conventions are fixed here because the counts depend on them. Linear generators are reduced
// with the variables as columns in their declared order and the constant last, so the earliest
// declared variable of a row is the one it leads. And a substitute replaces its generator only where
// its final term count is strictly smaller: grobx also abandons a substitution whose intermediate
// sum reaches the generator's length, so this is an upper bound on what grobx adopts.

use std::collections::BTreeMap;

pub type Poly = BTreeMap<Vec<u32>, u64>;

/// A substitution that grows past this many terms is abandoned and the generator kept as read.
pub const TERM_CAP: usize = 1 << 21;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LinearCount {
    pub variables: usize,
    pub generators: usize,
    /// Nonzero generators whose every term has degree at most 1.
    pub linear: usize,
    /// Variables led by a row of the linear generators' reduced row echelon form, by index.
    pub led: Vec<usize>,
    /// The linear generators' echelon form has a constant row, so the ideal is the whole ring.
    pub inconsistent: bool,
    /// Generators that become zero when all generators are row-reduced over their monomials,
    /// generators that are zero as read included.
    pub reduce_to_zero: usize,
    /// Generators of degree 2 or more that hold a led variable.
    pub holders: usize,
    /// Holders whose substitute has strictly fewer terms.
    pub adopted: usize,
    /// Holders whose substitution passed `TERM_CAP` and was abandoned.
    pub capped: usize,
    pub terms_before: usize,
    pub terms_after: usize,
}

fn add(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 + b as u128) % p as u128) as u64
}

fn mul(a: u64, b: u64, p: u64) -> u64 {
    ((a as u128 * b as u128) % p as u128) as u64
}

fn neg(a: u64, p: u64) -> u64 {
    (p - a % p) % p
}

fn inverse(a: u64, p: u64) -> u64 {
    let (mut result, mut base, mut exponent) = (1 % p, a % p, p - 2);
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = mul(result, base, p);
        }
        base = mul(base, base, p);
        exponent >>= 1;
    }
    result
}

/// `into += scale * monomial * from`, dropping terms that cancel.
fn add_scaled(into: &mut Poly, from: &Poly, scale: u64, monomial: &[u32], p: u64) {
    for (exponents, coefficient) in from {
        let key: Vec<u32> = exponents.iter().zip(monomial).map(|(a, b)| a + b).collect();
        let value = mul(*coefficient, scale, p);
        let sum = add(into.get(&key).copied().unwrap_or(0), value, p);
        if sum == 0 {
            into.remove(&key);
        } else {
            into.insert(key, sum);
        }
    }
}

/// A polynomial from `(coefficient, exponents)` terms, reduced mod `p` with like terms combined.
pub fn poly(terms: &[(u64, Vec<u32>)], p: u64) -> Poly {
    let mut out = Poly::new();
    for (coefficient, exponents) in terms {
        let one = Poly::from([(exponents.clone(), 1)]);
        add_scaled(
            &mut out,
            &one,
            coefficient % p,
            &vec![0; exponents.len()],
            p,
        );
    }
    out
}

/// A generator from text such as `x1*x10^2-3*x2+1`, variable names matched whole.
pub fn parse(text: &str, variables: &[String], p: u64) -> Result<Poly, String> {
    let compact: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    let mut chunks: Vec<(bool, String)> = Vec::new();
    let (mut negative, mut current) = (false, String::new());
    for character in compact.chars() {
        match character {
            '+' | '-' if !current.is_empty() => {
                chunks.push((negative, std::mem::take(&mut current)));
                negative = character == '-';
            }
            '+' => {}
            '-' => negative = !negative,
            _ => current.push(character),
        }
    }
    if !current.is_empty() {
        chunks.push((negative, current));
    }
    let mut terms = Vec::new();
    for (negative, chunk) in chunks {
        let mut coefficient = 1 % p;
        let mut exponents = vec![0u32; variables.len()];
        for factor in chunk.split('*').filter(|f| !f.is_empty()) {
            let (base, exponent) = match factor.split_once('^') {
                Some((base, e)) => (
                    base,
                    e.parse::<u32>().map_err(|e| format!("{factor}: {e}"))?,
                ),
                None => (factor, 1),
            };
            if let Ok(value) = base.parse::<u128>() {
                for _ in 0..exponent {
                    coefficient = mul(coefficient, (value % p as u128) as u64, p);
                }
            } else {
                let index = variables
                    .iter()
                    .position(|v| v == base)
                    .ok_or(format!("unknown factor {base} in {text}"))?;
                exponents[index] += exponent;
            }
        }
        terms.push((
            if negative {
                neg(coefficient, p)
            } else {
                coefficient
            },
            exponents,
        ));
    }
    Ok(poly(&terms, p))
}

fn degree(exponents: &[u32]) -> u32 {
    exponents.iter().sum()
}

fn is_linear(g: &Poly) -> bool {
    !g.is_empty() && g.keys().all(|e| degree(e) <= 1)
}

/// The reduced row echelon form of the linear generators, as `(led column, row)` pairs over the
/// columns `x_0, …, x_{n-1}, 1`.
fn linear_echelon(linear: &[&Poly], n: usize, p: u64) -> Vec<(usize, Vec<u64>)> {
    let mut rows: Vec<Vec<u64>> = linear
        .iter()
        .map(|g| {
            let mut row = vec![0u64; n + 1];
            for (exponents, coefficient) in g.iter() {
                let column = exponents.iter().position(|e| *e == 1).unwrap_or(n);
                row[column] = *coefficient;
            }
            row
        })
        .collect();
    let mut pivots = Vec::new();
    let mut next = 0;
    for column in 0..=n {
        let Some(found) = (next..rows.len()).find(|r| rows[*r][column] != 0) else {
            continue;
        };
        rows.swap(next, found);
        let scale = inverse(rows[next][column], p);
        rows[next].iter_mut().for_each(|c| *c = mul(*c, scale, p));
        let pivot = rows[next].clone();
        for (r, row) in rows.iter_mut().enumerate() {
            if r != next && row[column] != 0 {
                let factor = neg(row[column], p);
                for (c, entry) in row.iter_mut().enumerate() {
                    *entry = add(*entry, mul(factor, pivot[c], p), p);
                }
            }
        }
        pivots.push((column, pivot));
        next += 1;
    }
    pivots
}

/// How many generators become zero when all of them are row-reduced as vectors over their
/// monomials: the generator count less the rank.
fn dependent(generators: &[Poly], p: u64) -> usize {
    let mut pivots: BTreeMap<Vec<u32>, Poly> = BTreeMap::new();
    let mut zero = 0;
    for g in generators {
        let mut row = g.clone();
        loop {
            let Some((lead, coefficient)) = row.iter().next().map(|(k, c)| (k.clone(), *c)) else {
                zero += 1;
                break;
            };
            match pivots.get(&lead) {
                Some(pivot) => add_scaled(
                    &mut row,
                    pivot,
                    neg(coefficient, p),
                    &vec![0; lead.len()],
                    p,
                ),
                None => {
                    let scale = inverse(coefficient, p);
                    row.values_mut().for_each(|c| *c = mul(*c, scale, p));
                    pivots.insert(lead, row);
                    break;
                }
            }
        }
    }
    zero
}

/// `g` with the variable `v` replaced by `value`, or `None` past `TERM_CAP` terms.
fn replace(g: &Poly, v: usize, value: &Poly, n: usize, p: u64) -> Option<Poly> {
    let highest = g.keys().map(|e| e[v]).max().unwrap_or(0) as usize;
    let mut powers = vec![Poly::from([(vec![0u32; n], 1 % p)])];
    for k in 1..=highest {
        let mut next = Poly::new();
        for (exponents, coefficient) in value {
            add_scaled(&mut next, &powers[k - 1], *coefficient, exponents, p);
        }
        powers.push(next);
    }
    let mut out = Poly::new();
    for (exponents, coefficient) in g {
        let mut rest = exponents.clone();
        let power = std::mem::take(&mut rest[v]) as usize;
        add_scaled(&mut out, &powers[power], *coefficient, &rest, p);
        if out.len() > TERM_CAP {
            return None;
        }
    }
    Some(out)
}

/// The generators after the substitution under the keep-if-shorter rule, and its counts.
pub fn substitute(generators: &[Poly], n: usize, p: u64) -> (Vec<Poly>, LinearCount) {
    let linear: Vec<&Poly> = generators.iter().filter(|g| is_linear(g)).collect();
    let echelon = linear_echelon(&linear, n, p);
    let values: Vec<(usize, Poly)> = echelon
        .iter()
        .filter(|(column, _)| *column < n)
        .map(|(column, row)| {
            let mut value = Poly::new();
            for (c, entry) in row
                .iter()
                .enumerate()
                .filter(|(c, e)| c != column && **e != 0)
            {
                let mut exponents = vec![0u32; n];
                if c < n {
                    exponents[c] = 1;
                }
                value.insert(exponents, neg(*entry, p));
            }
            (*column, value)
        })
        .collect();
    let mut count = LinearCount {
        variables: n,
        generators: generators.len(),
        linear: linear.len(),
        led: values.iter().map(|(v, _)| *v).collect(),
        inconsistent: echelon.iter().any(|(column, _)| *column == n),
        reduce_to_zero: dependent(generators, p),
        terms_before: generators.iter().map(Poly::len).sum(),
        ..LinearCount::default()
    };
    let mut out = Vec::with_capacity(generators.len());
    for g in generators {
        let holds = |g: &Poly, v: usize| g.keys().any(|e| e[v] > 0);
        if is_linear(g) || !values.iter().any(|(v, _)| holds(g, *v)) {
            out.push(g.clone());
            continue;
        }
        count.holders += 1;
        let mut current = Some(g.clone());
        for (v, value) in &values {
            current = match current {
                Some(c) if holds(&c, *v) => replace(&c, *v, value, n, p),
                other => other,
            };
        }
        match current {
            Some(substitute) if substitute.len() < g.len() => {
                count.adopted += 1;
                out.push(substitute);
            }
            Some(_) => out.push(g.clone()),
            None => {
                count.capped += 1;
                out.push(g.clone());
            }
        }
    }
    count.terms_after = out.iter().map(Poly::len).sum();
    (out, count)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn names(n: usize) -> Vec<String> {
        ["x", "y", "z"][..n].iter().map(|s| s.to_string()).collect()
    }

    fn system(texts: &[&str], n: usize, p: u64) -> Vec<Poly> {
        texts
            .iter()
            .map(|t| parse(t, &names(n), p).unwrap())
            .collect()
    }

    // A hand-checked system: x is led, one linear generator is dependent, xz+yz-3 shortens to z-3 and x^2+z does not shorten.
    #[test]
    fn counts_a_hand_checked_system() {
        let g = system(
            &["x+y-1", "2*x+2*y-2", "x*z+y*z-3", "x^2+z", "z^2-1"],
            3,
            101,
        );
        let (out, count) = substitute(&g, 3, 101);
        let expected = LinearCount {
            variables: 3,
            generators: 5,
            linear: 2,
            led: vec![0],
            inconsistent: false,
            reduce_to_zero: 1,
            holders: 2,
            adopted: 1,
            capped: 0,
            terms_before: 13,
            terms_after: 12,
        };
        assert_eq!(count, expected);
        assert_eq!(out[2], parse("z-3", &names(3), 101).unwrap());
        assert_eq!(out[3], g[3]);
        assert_eq!(out[0], g[0]);
    }

    // Two linear generators lead two variables, and each value is free of the other led variable.
    #[test]
    fn substitutes_through_a_reduced_echelon_form() {
        let g = system(&["x+y+z", "y-z+1", "x*y+x+y+1"], 3, 101);
        let (out, count) = substitute(&g, 3, 101);
        assert_eq!(count.led, vec![0, 1]);
        // x = -2z+1 and y = z-1, so xy+x+y+1 = -2z^2+2z.
        assert_eq!(out[2], parse("-2*z^2+2*z", &names(3), 101).unwrap());
        assert_eq!(
            (count.adopted, count.terms_before, count.terms_after),
            (1, 10, 8)
        );
    }

    // A generator that is a bare variable gives it the value zero, and every term holding it goes.
    #[test]
    fn a_bare_variable_takes_the_value_zero() {
        let g = system(&["x", "x*y+x^2+y^2+z"], 3, 101);
        let (out, count) = substitute(&g, 3, 101);
        assert_eq!(out[1], parse("y^2+z", &names(3), 101).unwrap());
        assert_eq!(
            (count.adopted, count.terms_before, count.terms_after),
            (1, 5, 3)
        );
    }

    // A constant row in the echelon form leads no variable and marks the system inconsistent.
    #[test]
    fn a_constant_row_leads_no_variable() {
        let (_, count) = substitute(&system(&["x+1", "x+2", "x*y"], 2, 101), 2, 101);
        assert_eq!((count.led.clone(), count.inconsistent), (vec![0], true));
        assert_eq!(count.reduce_to_zero, 0);
    }

    // A system with no linear generator is returned as read with nothing led.
    #[test]
    fn no_linear_generator_changes_nothing() {
        let g = system(&["x^2+y", "x*y-1", "x*y-1"], 2, 101);
        let (out, count) = substitute(&g, 2, 101);
        assert_eq!(out, g);
        assert_eq!(
            (count.linear, count.led.len(), count.reduce_to_zero),
            (0, 0, 1)
        );
        assert_eq!(count.terms_after, count.terms_before);
    }

    // Variable names are matched whole, so x1 and x10 are different variables, and coefficients reduce mod p.
    #[test]
    fn parses_whole_names_and_reduces_coefficients() {
        let variables: Vec<String> = (1..=10).map(|i| format!("x{i}")).collect();
        let g = parse("x1*x10^2 - 104*x10 + 2*3", &variables, 101).unwrap();
        let mut e = vec![0u32; 10];
        (e[0], e[9]) = (1, 2);
        let mut linear = vec![0u32; 10];
        linear[9] = 1;
        let expected = poly(&[(1, e), (98, linear), (6, vec![0; 10])], 101);
        assert_eq!(g, expected);
        assert!(parse("q+1", &variables, 101).is_err());
    }

    // The arithmetic holds at a 64-bit prime, where a product needs 128 bits.
    #[test]
    fn leads_a_variable_at_a_64_bit_prime() {
        let p = 18_446_744_073_709_551_557;
        let g = system(&["3*x+y", "x*y+x+y^2"], 2, p);
        let (out, count) = substitute(&g, 2, p);
        assert_eq!(count.led, vec![0]);
        // x = -y/3, so 3*(xy+x+y^2) = 2y^2-y.
        let scaled: Poly = out[1]
            .iter()
            .map(|(k, c)| (k.clone(), mul(*c, 3, p)))
            .collect();
        assert_eq!(scaled, parse("2*y^2-y", &names(2), p).unwrap());
    }
}
