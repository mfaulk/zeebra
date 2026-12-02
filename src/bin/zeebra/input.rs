//! The msolve input format: variables on line 1, the field on line 2, then the generators.

use zeebra::integers::big_uint::BigUInt;

/// The field line, before any question of whether this build serves it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Field {
    /// `0`: the rationals, which Zeebra does not compute over.
    Zero,
    /// `p`: the prime field of that characteristic.
    Prime(u64),
    /// `p` at or above `2^64`, in canonical decimal.
    WidePrime(String),
    /// `p^k/m`: `GF(p^k)` modulo the polynomial whose base-`p` digits are `m`, as in the
    /// differential tool's `2^8/283`.
    Extension {
        characteristic: u64,
        degree: u32,
        modulus: u64,
    },
}

impl Field {
    fn parse(line: &str) -> Result<Self, String> {
        let number = |text: &str, what: &str| {
            text.trim().parse::<u64>().map_err(|_| {
                format!(
                    "the {} {:?} is not a non-negative integer below 2^64",
                    what,
                    text.trim()
                )
            })
        };
        let Some((power, modulus)) = line.split_once('/') else {
            let line = line.trim();
            if line.bytes().all(|b| b.is_ascii_digit()) && line.parse::<u64>().is_err() {
                let p = BigUInt::from_dec_str(line)
                    .map_err(|error| format!("the characteristic {:?}: {:?}", line, error))?;
                return Ok(Self::WidePrime(p.to_dec_str()));
            }
            return match number(line, "characteristic")? {
                0 => Ok(Self::Zero),
                1 => Err("characteristic 1 is not a field".to_string()),
                p => Ok(Self::Prime(p)),
            };
        };
        let (characteristic, degree) = power
            .split_once('^')
            .ok_or_else(|| format!("an extension field is written p^k/modulus, not {:?}", line))?;
        let degree = number(degree, "extension degree")?;
        Ok(Self::Extension {
            characteristic: number(characteristic, "characteristic")?,
            degree: u32::try_from(degree).map_err(|_| "the extension degree is too large")?,
            modulus: number(modulus, "modulus")?,
        })
    }
}

/// A parsed input file.
#[derive(Clone, Debug)]
pub struct Input {
    pub field: Field,
    /// The variables, greatest first.
    pub variables: Vec<String>,
    /// The generators, their coefficients reduced modulo a prime characteristic.
    pub system: Vec<String>,
}

/// Read an msolve input file.
///
/// Integer coefficients are reduced modulo a prime characteristic before they reach the
/// polynomial parser, which accepts only canonical residues; msolve reduces them the same way.
pub fn parse(text: &str) -> Result<Input, String> {
    let mut lines = text.lines().filter(|line| !line.trim().is_empty());
    let variables: Vec<String> = lines
        .next()
        .ok_or("the file is empty; line 1 must list the variables")?
        .split(',')
        .map(|variable| variable.trim().to_string())
        .collect();
    if let Some(at) = variables.iter().position(String::is_empty) {
        return Err(format!("variable {} on line 1 is empty", at + 1));
    }
    for (at, variable) in variables.iter().enumerate() {
        if variables[..at].contains(variable) {
            return Err(format!("variable {:?} is declared twice", variable));
        }
    }
    let field = Field::parse(lines.next().ok_or("line 2 must give the characteristic")?)?;

    let body: String = lines.collect::<Vec<_>>().join(" ");
    let generators: Vec<String> = body.split(',').map(|g| g.trim().to_string()).collect();
    if generators.iter().all(String::is_empty) {
        return Err("the file has no generators after the characteristic line".to_string());
    }
    if let Some(at) = generators.iter().position(String::is_empty) {
        return Err(format!(
            "generator {} is empty (a doubled or trailing comma)",
            at + 1
        ));
    }
    let modulus = match &field {
        Field::Prime(p) => Some(BigUInt::new_from_u64(*p)),
        Field::WidePrime(p) => BigUInt::from_dec_str(p).ok(),
        _ => None,
    };
    let system = match modulus {
        Some(p) => generators
            .iter()
            .map(|g| reduce_coefficients(g, &p))
            .collect(),
        None => generators,
    };

    Ok(Input {
        field,
        variables,
        system,
    })
}

/// `generator` with each integer coefficient replaced by its residue modulo `p`.
///
/// A digit run is a coefficient unless it follows `^` (an exponent) or continues an identifier
/// (`x10`).
pub fn reduce_coefficients(generator: &str, p: &BigUInt) -> String {
    let mut out = String::with_capacity(generator.len());
    let mut chars = generator.chars().peekable();
    let mut previous: Option<char> = None;
    while let Some(c) = chars.next() {
        let in_word = previous.is_some_and(|p| p.is_ascii_alphanumeric() || p == '_');
        if c.is_ascii_digit() && !in_word && previous != Some('^') {
            let mut digits = c.to_string();
            while let Some(&d) = chars.peek().filter(|d| d.is_ascii_digit()) {
                digits.push(d);
                chars.next();
            }
            let coefficient = BigUInt::from_dec_str(&digits).expect("a run of decimal digits");
            out.push_str(&(&coefficient % p).to_dec_str());
            previous = Some('0');
            continue;
        }
        if !c.is_whitespace() {
            previous = Some(c);
        }
        out.push(c);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_reads_the_three_part_layout_across_lines() {
        let input = parse("x,y\n7\nx^2 + 9*y,\n  x*y\n - 1\n").unwrap();
        assert_eq!(input.field, Field::Prime(7));
        assert_eq!(input.variables, vec!["x", "y"]);
        assert_eq!(input.system, vec!["x^2 + 2*y", "x*y  - 1"]);
    }

    #[test]
    fn test_reduces_coefficients_but_not_exponents_or_names() {
        assert_eq!(
            reduce_coefficients("12*x10^12 - 15", &BigUInt::new_from_u64(7)),
            "5*x10^12 - 1"
        );
        // 10^40 does not fit in u128; reduced digit by digit it still has a residue.
        let mut residue = 1u128;
        for _ in 0..40 {
            residue = residue * 10 % 2147483647;
        }
        assert_eq!(
            reduce_coefficients(
                &format!("1{}*x", "0".repeat(40)),
                &BigUInt::new_from_u64(2147483647)
            ),
            format!("{}*x", residue)
        );
    }

    #[test]
    fn test_field_lines() {
        assert_eq!(Field::parse("0").unwrap(), Field::Zero);
        assert_eq!(
            Field::parse("2^8/283").unwrap(),
            Field::Extension {
                characteristic: 2,
                degree: 8,
                modulus: 283
            }
        );
        assert_eq!(
            Field::parse("18446744073709551616").unwrap(),
            Field::WidePrime("18446744073709551616".to_string())
        );
        assert!(Field::parse("1").is_err());
        assert!(Field::parse("-5").is_err());
        assert!(Field::parse("2^8").is_err());
    }

    #[test]
    fn test_malformed_files_are_errors() {
        assert!(parse("").is_err());
        assert!(parse("x,y\n").is_err());
        assert!(parse("x,y\n7\n").is_err());
        assert!(parse("x,x\n7\nx\n").is_err());
        assert!(parse("x,,y\n7\nx\n").is_err());
        assert!(parse("x,y\n7\nx,\n").is_err());
        assert!(parse("x,y\n7\nx,,y\n").is_err());
    }
}
