// Research instrument for #2003: the last multiplication operator of a quotient algebra, written
// with its projections in a text format another engine reads, and Zeebra's own evaluations of the
// products and sequences that engine is to reproduce. Nothing here is called by the library;
// `docs/research/2003-linbox-block-krylov.md` holds the method and the results, and
// `tools/external/linbox-driver/README.md` the two formats.
use std::{env, fmt::Write as _, process::ExitCode, time::Instant};

use rand::{rngs::StdRng, SeedableRng};
use zeebra::{
    berlekamp_massey,
    fields::{KoalaBear, Zp18446744069414584321 as Goldilocks, Zp18446744073709551557 as Wide59},
    grobner::fglm::{
        fglm_to_lex_with_options, BorderBatch, ConversionRoute, ConversionStrategy, FglmOptions,
        QuotientAlgebra,
    },
    util::{sha256_hex, Json},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;

/// Columns in each projection block.
pub const BLOCK: usize = 8;

/// The seed of the scalar route's projections (`try_conversion` in `src/grobner/fglm/wiedemann.rs`):
/// column 0 of the left block is that route's first projection.
pub const SCALAR_SEED: u64 = 0x368_f61a;

/// The seed of the other block columns: left columns 1 to 7, then right columns 1 to 7.
pub const BLOCK_SEED: u64 = 2003;

/// The block widths a reference carries sequences for.
pub const WIDTHS: [usize; 4] = [1, 2, 4, 8];

/// Terms a reference carries beyond `2 ceil(D / w)` at each width.
pub const SLACK: usize = 32;

/// One exported operator: multiplication by the last variable, with the two projection blocks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Export<F> {
    pub row: String,
    pub input_digest: String,
    pub modulus: String,
    pub variables: Vec<String>,
    /// The standard monomials, ascending in grevlex: the basis the coordinates are in.
    pub staircase: Vec<Vec<u32>>,
    /// Column `j` as `(i, c)`, ascending by `i`: `x_last * b_j` has coefficient `c` at `b_i`.
    pub columns: Vec<Vec<(usize, F)>>,
    /// `BLOCK` columns of length `D`. Column 0 is the scalar route's first projection.
    pub left: Vec<Vec<F>>,
    /// `BLOCK` columns of length `D`. Column 0 is the class of 1.
    pub right: Vec<Vec<F>>,
}

fn options(workers: usize) -> FglmOptions {
    FglmOptions {
        conversion_strategy: ConversionStrategy::Wiedemann,
        max_quotient_dimension: 100_000,
        max_span_entries: usize::MAX,
        max_span_bytes: usize::MAX,
        max_operator_entries: usize::MAX,
        max_operator_bytes: usize::MAX,
        ..FglmOptions::recommended()
    }
    .with_border_batch(BorderBatch::recommended().with_workers(workers))
    .with_wiedemann_workers(workers)
}

/// The export of `basis`, a grevlex Gröbner basis of a zero-dimensional ideal. `workers` is the
/// team the operators are built on; the export does not depend on it.
pub fn export<const N: usize, F: FiniteField>(
    row: &str,
    input_digest: &str,
    modulus: &str,
    variables: &[String],
    basis: &[MultivariatePolynomial<N, F>],
    workers: usize,
) -> Result<(Export<F>, QuotientAlgebra<N, F>), String> {
    if N == 0 || variables.len() != N {
        return Err(format!(
            "{} variable names for {N} variables",
            variables.len()
        ));
    }
    let algebra = QuotientAlgebra::new(basis, ORDER, &options(workers))
        .map_err(|e| format!("{row}: no quotient algebra: {e:?}"))?;
    let d = algebra.dimension();
    let operator = algebra.operator(N - 1);
    let columns = (0..d).map(|j| operator.column_entries(j)).collect();
    let staircase = algebra
        .quotient_basis()
        .monomials()
        .iter()
        .map(|m| m.exponents().to_vec())
        .collect();
    let mut scalar = StdRng::seed_from_u64(SCALAR_SEED);
    let mut block = StdRng::seed_from_u64(BLOCK_SEED);
    let draw = |rng: &mut StdRng| -> Vec<F> { (0..d).map(|_| F::random(rng)).collect() };
    let mut left = vec![draw(&mut scalar)];
    left.extend((1..BLOCK).map(|_| draw(&mut block)));
    let mut right = vec![algebra.one()];
    right.extend((1..BLOCK).map(|_| draw(&mut block)));
    let export = Export {
        row: row.to_string(),
        input_digest: input_digest.to_string(),
        modulus: modulus.to_string(),
        variables: variables.to_vec(),
        staircase,
        columns,
        left,
        right,
    };
    Ok((export, algebra))
}

/// `D` lines of [`BLOCK`] values: row `i` holds entry `i` of every column.
fn render_block<F: FiniteField>(out: &mut String, name: &str, block: &[Vec<F>], d: usize) {
    writeln!(out, "{name} {d} {}", block.len()).unwrap();
    for i in 0..d {
        let row: Vec<String> = block.iter().map(|column| column[i].to_string()).collect();
        writeln!(out, "{}", row.join(" ")).unwrap();
    }
}

/// The lines of a file, each demanded in turn.
struct Lines<'a> {
    lines: std::str::Lines<'a>,
}

impl<'a> Lines<'a> {
    fn next(&mut self) -> Result<&'a str, String> {
        self.lines
            .next()
            .ok_or_else(|| "the file ends early".to_string())
    }

    /// The rest of the next line, which must start with `key`.
    fn key(&mut self, key: &str) -> Result<&'a str, String> {
        let line = self.next()?;
        match line.strip_prefix(key) {
            Some("") => Ok(""),
            Some(rest) if rest.starts_with(' ') => Ok(&rest[1..]),
            _ => Err(format!("expected `{key}`, found `{line}`")),
        }
    }

    fn count(&mut self, key: &str) -> Result<usize, String> {
        let rest = self.key(key)?;
        let first = rest.split(' ').next().unwrap_or("");
        first
            .parse()
            .map_err(|_| format!("`{key} {rest}`: not a count"))
    }
}

fn element<F: FiniteField>(text: &str) -> Result<F, String> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err(format!("not a residue: `{text}`"));
    }
    F::from_str(text).map_err(|_| format!("not a residue: `{text}`"))
}

fn parse_block<F: FiniteField>(
    lines: &mut Lines<'_>,
    name: &str,
    d: usize,
) -> Result<Vec<Vec<F>>, String> {
    if lines.key(name)? != format!("{d} {BLOCK}") {
        return Err(format!("`{name}` is not {d} x {BLOCK}"));
    }
    let mut block: Vec<Vec<F>> = (0..BLOCK).map(|_| Vec::with_capacity(d)).collect();
    for _ in 0..d {
        let row: Vec<&str> = lines.next()?.split(' ').collect();
        if row.len() != BLOCK {
            return Err(format!("a `{name}` row of {} values", row.len()));
        }
        for (column, value) in block.iter_mut().zip(row) {
            column.push(element(value)?);
        }
    }
    Ok(block)
}

impl<F: FiniteField> Export<F> {
    pub fn dimension(&self) -> usize {
        self.columns.len()
    }

    pub fn entries(&self) -> usize {
        self.columns.iter().map(Vec::len).sum()
    }

    /// The file, byte for byte.
    pub fn render(&self) -> String {
        let d = self.dimension();
        let last = self.variables.len() - 1;
        let mut out = String::new();
        writeln!(out, "zeebra-fglm-operator v1").unwrap();
        writeln!(out, "row {}", self.row).unwrap();
        writeln!(out, "input_digest {}", self.input_digest).unwrap();
        writeln!(out, "modulus {}", self.modulus).unwrap();
        writeln!(
            out,
            "variables {} {}",
            self.variables.len(),
            self.variables.join(" ")
        )
        .unwrap();
        writeln!(out, "variable {last} {}", self.variables[last]).unwrap();
        writeln!(out, "dimension {d}").unwrap();
        writeln!(out, "orientation column").unwrap();
        writeln!(out, "order grevlex ascending").unwrap();
        writeln!(out, "block {BLOCK}").unwrap();
        writeln!(
            out,
            "seed_scalar {SCALAR_SEED} left column 0: StdRng (rand 0.8), D draws"
        )
        .unwrap();
        writeln!(
            out,
            "seed_block {BLOCK_SEED} left columns 1.., then right columns 1..: StdRng (rand 0.8), D draws each"
        )
        .unwrap();
        writeln!(out, "staircase {d}").unwrap();
        for monomial in &self.staircase {
            let exponents: Vec<String> = monomial.iter().map(ToString::to_string).collect();
            writeln!(out, "{}", exponents.join(" ")).unwrap();
        }
        writeln!(out, "entries {}", self.entries()).unwrap();
        for (j, column) in self.columns.iter().enumerate() {
            for (i, c) in column {
                writeln!(out, "{i} {j} {c}").unwrap();
            }
        }
        render_block(&mut out, "left", &self.left, d);
        render_block(&mut out, "right", &self.right, d);
        writeln!(out, "end").unwrap();
        out
    }

    /// An export read back from [`Self::render`]'s text.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut lines = Lines {
            lines: text.lines(),
        };
        if lines.next()? != "zeebra-fglm-operator v1" {
            return Err("not a zeebra-fglm-operator v1 file".into());
        }
        let row = lines.key("row")?.to_string();
        let input_digest = lines.key("input_digest")?.to_string();
        let modulus = lines.key("modulus")?.to_string();
        let variables: Vec<String> = lines
            .key("variables")?
            .split(' ')
            .skip(1)
            .map(str::to_string)
            .collect();
        let last = variables.len().checked_sub(1).ok_or("no variables")?;
        if lines.key("variable")? != format!("{last} {}", variables[last]) {
            return Err("the operator is not the last variable's".into());
        }
        let d = lines.count("dimension")?;
        if lines.key("orientation")? != "column" || lines.key("order")? != "grevlex ascending" {
            return Err("another orientation or order".into());
        }
        if lines.count("block")? != BLOCK {
            return Err(format!("blocks are not {BLOCK} wide"));
        }
        lines.key("seed_scalar")?;
        lines.key("seed_block")?;
        if lines.count("staircase")? != d {
            return Err("the staircase is not the dimension".into());
        }
        let mut staircase = Vec::with_capacity(d);
        for _ in 0..d {
            let exponents = lines
                .next()?
                .split(' ')
                .map(|e| {
                    e.parse::<u32>()
                        .map_err(|_| format!("not an exponent: `{e}`"))
                })
                .collect::<Result<Vec<u32>, String>>()?;
            if exponents.len() != variables.len() {
                return Err("an exponent vector of the wrong length".into());
            }
            staircase.push(exponents);
        }
        let entries = lines.count("entries")?;
        let mut columns: Vec<Vec<(usize, F)>> = vec![Vec::new(); d];
        let mut previous = None;
        for _ in 0..entries {
            let line = lines.next()?;
            let fields: Vec<&str> = line.split(' ').collect();
            let [i, j, c] = fields[..] else {
                return Err(format!("not an entry: `{line}`"));
            };
            let index = |t: &str| t.parse::<usize>().ok().filter(|k| *k < d);
            let (Some(i), Some(j)) = (index(i), index(j)) else {
                return Err(format!("an entry outside the operator: `{line}`"));
            };
            if previous.is_some_and(|p| p >= (j, i)) {
                return Err(format!("entries out of order at `{line}`"));
            }
            previous = Some((j, i));
            columns[j].push((i, element(c)?));
        }
        let left = parse_block(&mut lines, "left", d)?;
        let right = parse_block(&mut lines, "right", d)?;
        if lines.next()? != "end" || lines.lines.next().is_some() {
            return Err("the file does not end at `end`".into());
        }
        Ok(Self {
            row,
            input_digest,
            modulus,
            variables,
            staircase,
            columns,
            left,
            right,
        })
    }

    /// `T v`, from the exported triples alone.
    pub fn apply(&self, v: &[F]) -> Vec<F> {
        let mut out = vec![F::zero(); self.dimension()];
        for (column, x) in self.columns.iter().zip(v) {
            for (i, c) in column {
                out[*i] += *c * *x;
            }
        }
        out
    }

    /// `T^t v`, from the exported triples alone.
    pub fn transpose(&self, v: &[F]) -> Vec<F> {
        self.columns
            .iter()
            .map(|column| {
                column
                    .iter()
                    .fold(F::zero(), |sum, (i, c)| sum + *c * v[*i])
            })
            .collect()
    }
}

/// Terms of the block sequence a reference carries at width `w`.
pub fn reference_terms(dimension: usize, w: usize) -> usize {
    2 * dimension.div_ceil(w) + SLACK
}

/// Zeebra's direct evaluations on one export.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Reference<F> {
    /// `T x` and `T^t x` for `x` = column 1 of the left block.
    pub forward: Vec<F>,
    pub transpose: Vec<F>,
    /// `left_0^t T^k right_0` for `k < 2 D + 2`: the scalar route's sequence, and two more terms.
    pub scalar: Vec<F>,
    /// Term `k` of `left^t T^k right` as `(w, row-major w x w)`, at the widest `w` of [`WIDTHS`]
    /// with `k < reference_terms(D, w)`.
    pub block: Vec<(usize, Vec<F>)>,
    /// The monic minimal recurrence of the first `2 D` scalar terms, ascending.
    pub minpoly: Vec<F>,
}

/// The reference of `export`, whose forward products are `apply`'s.
pub fn reference<F: FiniteField>(
    export: &Export<F>,
    apply: impl Fn(&[F]) -> Vec<F>,
) -> Reference<F> {
    let d = export.dimension();
    let dot = |a: &[F], b: &[F]| a.iter().zip(b).fold(F::zero(), |sum, (x, y)| sum + *x * *y);
    let x = &export.left[1];
    // Column c is needed for as many terms as the narrowest width that holds it.
    let terms = |c: usize| {
        let narrowest = WIDTHS.iter().find(|w| c < **w).copied().unwrap_or(BLOCK);
        reference_terms(d, narrowest).max(if c == 0 { 2 * d + 2 } else { 0 })
    };
    let mut powers: Vec<Vec<F>> = export.right.clone();
    let mut block = Vec::new();
    let mut scalar = Vec::new();
    for k in 0..terms(0) {
        let w = WIDTHS
            .iter()
            .rev()
            .find(|w| k < reference_terms(d, **w))
            .copied();
        if k < 2 * d + 2 {
            scalar.push(dot(&export.left[0], &powers[0]));
        }
        if let Some(w) = w {
            let mut term = Vec::with_capacity(w * w);
            for row in &export.left[..w] {
                term.extend(powers[..w].iter().map(|column| dot(row, column)));
            }
            block.push((w, term));
        }
        for (c, column) in powers.iter_mut().enumerate() {
            if k + 1 < terms(c) {
                *column = apply(column);
            }
        }
    }
    Reference {
        forward: apply(x),
        transpose: export.transpose(x),
        minpoly: berlekamp_massey(&scalar[..2 * d]),
        scalar,
        block,
    }
}

impl<F: FiniteField> Reference<F> {
    /// The file, byte for byte. `conversion` says how the minimal polynomial compared with the
    /// library's own conversion: `agrees`, `differs`, `not-shape` or `skipped`.
    pub fn render(&self, operator_sha256: &str, modulus: &str, conversion: &str) -> String {
        let mut out = String::new();
        let list = |out: &mut String, name: &str, values: &[F]| {
            writeln!(out, "{name} {}", values.len()).unwrap();
            for value in values {
                writeln!(out, "{value}").unwrap();
            }
        };
        writeln!(out, "zeebra-fglm-reference v1").unwrap();
        writeln!(out, "operator_sha256 {operator_sha256}").unwrap();
        writeln!(out, "modulus {modulus}").unwrap();
        writeln!(out, "dimension {}", self.forward.len()).unwrap();
        list(&mut out, "forward", &self.forward);
        list(&mut out, "transpose", &self.transpose);
        list(&mut out, "scalar", &self.scalar);
        writeln!(out, "block {}", self.block.len()).unwrap();
        for (k, (w, term)) in self.block.iter().enumerate() {
            let values: Vec<String> = term.iter().map(ToString::to_string).collect();
            writeln!(out, "{k} {w} {}", values.join(" ")).unwrap();
        }
        list(&mut out, "minpoly", &self.minpoly);
        writeln!(out, "conversion {conversion}").unwrap();
        writeln!(out, "end").unwrap();
        out
    }
}

/// The univariate element of the lex basis the library's scalar route returns for `basis`, as
/// ascending monic coefficients, or `None` when the ideal is not in shape position for the last
/// variable or the route was not the scalar one.
pub fn conversion_minpoly<const N: usize, F: FiniteField>(
    basis: &[MultivariatePolynomial<N, F>],
    workers: usize,
) -> Option<Vec<F>> {
    let (lex, statistics) = fglm_to_lex_with_options(basis, ORDER, &options(workers)).ok()?;
    if statistics.conversion_route != ConversionRoute::Wiedemann {
        return None;
    }
    let d = statistics.quotient_dimension;
    let univariate = lex.iter().find(|p| {
        let leading = p.leading_monomial(MonomialOrder::Lexicographic);
        let exponents = leading.exponents();
        exponents[N - 1] as usize == d && exponents[..N - 1].iter().all(|e| *e == 0)
    })?;
    let mut coefficients = vec![F::zero(); d + 1];
    for (monomial, c) in univariate.terms() {
        coefficients[monomial.exponents()[N - 1] as usize] = *c;
    }
    let lead = coefficients[d];
    Some(coefficients.into_iter().map(|c| c / lead).collect())
}

/// One `corpus-instance-v1` record's fields, as `m34_matrix` reads them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    pub id: String,
    pub digest: String,
    pub characteristic: String,
    pub variables: Vec<String>,
    pub equations: Vec<Vec<(String, Vec<u32>)>>,
}

pub fn find_record(catalog: &str, id: &str) -> Result<Record, String> {
    let records = Json::parse(catalog).map_err(|e| format!("the catalog is not JSON: {e:?}"))?;
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .ok_or(format!("no record {id}"))?;
    let text = |j: Option<&Json>, what: &str| {
        j.and_then(Json::as_str)
            .map(str::to_string)
            .ok_or(format!("{id}: no {what}"))
    };
    if text(record.get("schema"), "schema")? != "corpus-instance-v1"
        || text(record.get("order"), "order")? != "grevlex"
    {
        return Err(format!("{id}: not a grevlex corpus-instance-v1 record"));
    }
    let field = record.get("field").ok_or(format!("{id}: no field"))?;
    if field.get("extension_degree").and_then(Json::as_int) != Some(1) {
        return Err(format!("{id}: only prime fields are exported"));
    }
    let variables = record
        .get("variables")
        .map_or(&[][..], Json::items)
        .iter()
        .map(|v| {
            v.as_str()
                .map(str::to_string)
                .ok_or("a variable is not a string")
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut equations = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let mut terms = Vec::new();
        for term in equation.items() {
            let coefficient = match term.get("coefficient").map(Json::items) {
                Some([c]) => text(Some(c), "coefficient")?,
                _ => return Err(format!("{id}: a prime-field coefficient is one integer")),
            };
            let exponents = term
                .get("exponents")
                .map_or(&[][..], Json::items)
                .iter()
                .map(|e| e.as_int().and_then(|e| u32::try_from(e).ok()))
                .collect::<Option<Vec<u32>>>()
                .filter(|e| e.len() == variables.len())
                .ok_or(format!("{id}: a bad exponent vector"))?;
            terms.push((coefficient, exponents));
        }
        equations.push(terms);
    }
    Ok(Record {
        id: id.to_string(),
        digest: text(
            record.get("normalized_input_digest"),
            "normalized_input_digest",
        )?,
        characteristic: text(field.get("characteristic"), "characteristic")?,
        variables,
        equations,
    })
}

fn polynomials<const N: usize, F: FiniteField>(
    record: &Record,
) -> Result<Vec<MultivariatePolynomial<N, F>>, String> {
    record
        .equations
        .iter()
        .map(|terms| {
            let terms = terms
                .iter()
                .map(|(c, e)| {
                    let c = F::from_str(c).map_err(|_| format!("not a residue: {c}"))?;
                    Ok((c, Monomial::new(e)))
                })
                .collect::<Result<Vec<(F, Monomial<N>)>, String>>()?;
            Ok(MultivariatePolynomial::new(&terms))
        })
        .collect()
}

struct Args {
    catalog: String,
    id: String,
    out: String,
    workers: usize,
    convert: bool,
}

fn run<const N: usize, F: FiniteField>(record: &Record, args: &Args) -> Result<String, String> {
    let basis = polynomials::<N, F>(record)?;
    let start = Instant::now();
    let (export, algebra) = export(
        &record.id,
        &record.digest,
        &record.characteristic,
        &record.variables,
        &basis,
        args.workers,
    )?;
    let construction = start.elapsed();
    let text = export.render();
    let operator_sha256 = sha256_hex(text.as_bytes());
    let write = |name: &str, body: &str| {
        let path = format!("{}/{name}", args.out);
        std::fs::write(&path, body).map_err(|e| format!("{path}: {e}"))
    };
    write("operator.zfo", &text)?;

    let operator = algebra.operator(N - 1);
    // One forward product, the median of 21, on the calling thread.
    let mut laps: Vec<u128> = (0..21)
        .map(|_| {
            let start = Instant::now();
            std::hint::black_box(operator.apply(&export.left[0]));
            start.elapsed().as_nanos()
        })
        .collect();
    laps.sort_unstable();

    let start = Instant::now();
    let reference = reference(&export, |v| operator.apply(v));
    let reference_time = start.elapsed();
    let conversion = if !args.convert {
        "skipped"
    } else {
        match conversion_minpoly(&basis, args.workers) {
            Some(p) if p == reference.minpoly => "agrees",
            Some(_) => "differs",
            None => "not-shape",
        }
    };
    let rendered = reference.render(&operator_sha256, &record.characteristic, conversion);
    write("reference.zfr", &rendered)?;

    let d = export.dimension();
    Ok(Json::object([
        ("instrument", Json::string("fglm_operator_export")),
        ("row", Json::string(record.id.clone())),
        ("input_digest", Json::string(record.digest.clone())),
        ("modulus", Json::string(record.characteristic.clone())),
        ("variables", Json::size(N)),
        ("dimension", Json::size(d)),
        ("entries", Json::size(export.entries())),
        ("unit_columns", Json::size(operator.standard_columns())),
        ("stored_cells", Json::size(operator.stored_cells())),
        ("workers", Json::size(args.workers)),
        ("construction_ns", Json::nanos(construction)),
        ("forward_apply_ns", Json::int(laps[laps.len() / 2] as i128)),
        ("reference_ns", Json::nanos(reference_time)),
        ("minpoly_degree", Json::size(reference.minpoly.len() - 1)),
        ("conversion", Json::string(conversion)),
        ("operator_sha256", Json::string(operator_sha256)),
        ("operator_bytes", Json::size(text.len())),
        (
            "reference_sha256",
            Json::string(sha256_hex(rendered.as_bytes())),
        ),
    ])
    .to_json())
}

fn usage() -> ExitCode {
    eprintln!(
        "usage: fglm_operator_export --catalog FILE --id ID --out DIR [--workers N] [--no-convert]"
    );
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let raw: Vec<String> = env::args().skip(1).collect();
    let value = |name: &str| {
        raw.iter()
            .position(|a| a == name)
            .and_then(|at| raw.get(at + 1))
            .cloned()
    };
    let (Some(catalog), Some(id), Some(out)) = (value("--catalog"), value("--id"), value("--out"))
    else {
        return usage();
    };
    let Ok(workers) = value("--workers").map_or(Ok(1), |w| w.parse::<usize>()) else {
        return usage();
    };
    let args = Args {
        catalog,
        id,
        out,
        workers: workers.max(1),
        convert: !raw.iter().any(|a| a == "--no-convert"),
    };
    let record = std::fs::read_to_string(&args.catalog)
        .map_err(|e| format!("{}: {e}", args.catalog))
        .and_then(|text| find_record(&text, &args.id));
    let reply = record.and_then(|record| {
        // The shapes of #1963's laptop rungs and of the D = 16,807 row. A shape is a whole copy
        // of the conversion, so only the rows this study exports are here.
        match (record.characteristic.as_str(), record.variables.len()) {
            ("2130706433", 21) => run::<21, KoalaBear>(&record, &args),
            ("18446744069414584321", 11) => run::<11, Goldilocks>(&record, &args),
            ("18446744069414584321", 12) => run::<12, Goldilocks>(&record, &args),
            ("18446744073709551557", 7) => run::<7, Wide59>(&record, &args),
            (p, n) => Err(format!(
                "no instantiation for p = {p} with {n} variables; add the shape to `main`"
            )),
        }
    });
    match reply {
        Ok(line) => {
            println!("{line}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("fglm_operator_export: {error}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zeebra::{
        fields::Zp32003,
        grobner::{benchmark_systems::katsura, f4_with_options, F4Options},
        One, Zero,
    };

    fn names(n: usize) -> Vec<String> {
        (0..n).map(|i| format!("x{i}")).collect()
    }

    /// `I = <y^2 - x, x^2 - y - 1>` in `GF(32003)[x, y]`: the leading monomials are coprime, so
    /// the two generators are a grevlex Gröbner basis; the staircase is `1 < y < x < xy`.
    fn tiny() -> Vec<MultivariatePolynomial<2, Zp32003>> {
        ["y^2 - x", "x^2 - y - 1"]
            .iter()
            .map(|p| MultivariatePolynomial::parse(p, ["x", "y"]).unwrap())
            .collect()
    }

    fn tiny_export() -> Export<Zp32003> {
        export("tiny", "none", "32003", &names(2), &tiny(), 1)
            .unwrap()
            .0
    }

    /// Multiplication by `y` on `1, y, x, xy`: `1 -> y`, `y -> y^2 = x`, `x -> xy`, and
    /// `xy -> x y^2 = x^2 = y + 1`. Checked by hand.
    #[test]
    fn the_export_of_a_tiny_system_is_the_matrix_worked_by_hand() {
        let e = tiny_export();
        let one = Zp32003::one();
        assert_eq!(
            e.staircase,
            vec![vec![0, 0], vec![0, 1], vec![1, 0], vec![1, 1]]
        );
        assert_eq!(
            e.columns,
            vec![
                vec![(1, one)],
                vec![(2, one)],
                vec![(3, one)],
                vec![(0, one), (1, one)],
            ]
        );
        // The class of 1 is the first basis vector, and the first left column is the scalar
        // route's projection: four draws of its seed.
        assert_eq!(
            e.right[0],
            vec![one, Zp32003::zero(), Zp32003::zero(), Zp32003::zero()]
        );
        let mut rng = StdRng::seed_from_u64(SCALAR_SEED);
        let projection: Vec<Zp32003> = (0..4).map(|_| Zp32003::random(&mut rng)).collect();
        assert_eq!(e.left[0], projection);
        assert_eq!((e.left.len(), e.right.len()), (BLOCK, BLOCK));

        let text = e.render();
        assert!(text.starts_with(
            "zeebra-fglm-operator v1\nrow tiny\ninput_digest none\nmodulus 32003\n\
             variables 2 x0 x1\nvariable 1 x1\ndimension 4\norientation column\n\
             order grevlex ascending\nblock 8\n"
        ));
        assert!(text.contains("\nstaircase 4\n0 0\n0 1\n1 0\n1 1\nentries 5\n1 0 1\n2 1 1\n3 2 1\n0 3 1\n1 3 1\nleft 4 8\n"));
        assert!(text.ends_with("\nend\n"));
        assert_eq!(Export::<Zp32003>::parse(&text).unwrap(), e);
    }

    /// The minimal polynomial of `y` on the tiny quotient is `y^4 - y - 1`, which is the lex
    /// basis' univariate element: the ideal is in shape position.
    #[test]
    fn the_tiny_reference_is_the_sequence_and_polynomial_worked_by_hand() {
        let e = tiny_export();
        let r = reference(&e, |v| e.apply(v));
        let u = &e.left[0];
        // u^t T^k e_0: T e_0 = e_1, T^2 e_0 = e_2, T^3 e_0 = e_3, T^4 e_0 = e_0 + e_1.
        assert_eq!(r.scalar.len(), 2 * 4 + 2);
        assert_eq!(&r.scalar[..5], &[u[0], u[1], u[2], u[3], u[0] + u[1]]);
        let (zero, one) = (Zp32003::zero(), Zp32003::one());
        assert_eq!(r.minpoly, vec![-one, -one, zero, zero, one]);
        assert_eq!(conversion_minpoly(&tiny(), 1), Some(r.minpoly.clone()));

        // Each block term's leading entry is the scalar term, at every width it is stored at.
        assert_eq!(r.block.len(), reference_terms(4, 1));
        for (k, (w, term)) in r.block.iter().enumerate() {
            let widest = WIDTHS
                .iter()
                .rev()
                .find(|w| k < reference_terms(4, **w))
                .unwrap();
            assert_eq!((w, term.len()), (widest, widest * widest));
            if k < r.scalar.len() {
                assert_eq!(term[0], r.scalar[k]);
            }
        }
        // Term 1 at width 8, entry (2, 3): left_2 . T right_3.
        let image = e.apply(&e.right[3]);
        let dot = e.left[2]
            .iter()
            .zip(&image)
            .fold(zero, |a, (x, y)| a + *x * *y);
        assert_eq!(r.block[1].1[2 * 8 + 3], dot);

        let text = r.render("abc", "32003", "agrees");
        assert!(text.starts_with(
            "zeebra-fglm-reference v1\noperator_sha256 abc\nmodulus 32003\ndimension 4\nforward 4\n"
        ));
        assert!(text.contains("\nminpoly 5\n32002\n32002\n0\n0\n1\nconversion agrees\nend\n"));
    }

    fn katsura_basis() -> Vec<MultivariatePolynomial<6, Goldilocks>> {
        f4_with_options(
            &katsura::<6, Goldilocks>(),
            ORDER,
            &F4Options::conventional(),
        )
        .expect("basis")
        .0
    }

    /// The exported triples, read back from the file, give the library's own products; the
    /// transpose obeys `y . (T x) = (T^t y) . x`; and the sequence's minimal polynomial is the
    /// one the library's scalar route puts in the lex basis.
    #[test]
    fn exported_products_are_the_librarys_products() {
        let basis = katsura_basis();
        let (e, algebra) = export(
            "katsura-5",
            "none",
            "18446744069414584321",
            &names(6),
            &basis,
            1,
        )
        .unwrap();
        let read = Export::<Goldilocks>::parse(&e.render()).unwrap();
        assert_eq!(read, e);
        let operator = algebra.operator(5);
        let d = e.dimension();
        assert_eq!(d, 32);
        let dot = |a: &[Goldilocks], b: &[Goldilocks]| {
            a.iter()
                .zip(b)
                .fold(Goldilocks::zero(), |s, (x, y)| s + *x * *y)
        };
        for c in 0..BLOCK {
            let (x, y) = (&e.left[c], &e.right[(c + 3) % BLOCK]);
            assert_eq!(read.apply(x), operator.apply(x));
            assert_eq!(dot(y, &read.apply(x)), dot(&read.transpose(y), x));
        }
        assert_eq!(e.right[0], algebra.one());

        let r = reference(&e, |v| operator.apply(v));
        assert_eq!(r.forward, operator.apply(&e.left[1]));
        assert_eq!(
            dot(&e.right[2], &r.transpose),
            dot(&operator.apply(&e.right[2]), &e.left[1])
        );
        assert_eq!(r.minpoly.len(), d + 1);
        assert_eq!(conversion_minpoly(&basis, 1), Some(r.minpoly.clone()));
        // The transposed walk the scalar route takes gives the same sequence.
        let mut u = e.left[0].clone();
        for term in &r.scalar {
            assert_eq!(*term, dot(&u, &e.right[0]));
            u = e.transpose(&u);
        }
    }

    /// Two runs, and two worker counts, write the same bytes.
    #[test]
    fn the_digest_is_stable_across_runs_and_worker_counts() {
        let basis = katsura_basis();
        let digests: Vec<(String, String)> = [1, 1, 4]
            .iter()
            .map(|workers| {
                let (e, algebra) = export(
                    "k",
                    "none",
                    "18446744069414584321",
                    &names(6),
                    &basis,
                    *workers,
                )
                .unwrap();
                let text = e.render();
                let digest = sha256_hex(text.as_bytes());
                let r = reference(&e, |v| algebra.operator(5).apply(v));
                (
                    digest.clone(),
                    sha256_hex(r.render(&digest, &e.modulus, "skipped").as_bytes()),
                )
            })
            .collect();
        assert_eq!(digests[0], digests[1]);
        assert_eq!(digests[0], digests[2]);
        assert_eq!(digests[0].0.len(), 64);
    }

    /// A damaged file is refused, not read as another operator.
    #[test]
    fn a_damaged_export_is_refused() {
        let text = tiny_export().render();
        assert!(Export::<Zp32003>::parse(&text.replace("entries 5", "entries 4")).is_err());
        assert!(Export::<Zp32003>::parse(&text.replace("3 2 1\n", "9 2 1\n")).is_err());
        assert!(Export::<Zp32003>::parse(&text.replace("v1", "v2")).is_err());
        assert!(Export::<Zp32003>::parse(text.trim_end_matches("end\n")).is_err());
    }

    #[test]
    fn a_record_is_read_as_m34_matrix_reads_it() {
        let catalog = r#"[{"schema":"corpus-instance-v1","id":"t@p","order":"grevlex",
            "field":{"characteristic":"32003","extension_degree":1,"defining_polynomial":[]},
            "variables":["x","y"],"normalized_input_digest":"d1",
            "equations":[[{"exponents":[0,2],"coefficient":["1"]},{"exponents":[1,0],"coefficient":["32002"]}],
                         [{"exponents":[2,0],"coefficient":["1"]},{"exponents":[0,1],"coefficient":["32002"]},
                          {"exponents":[0,0],"coefficient":["32002"]}]]}]"#;
        let record = find_record(catalog, "t@p").unwrap();
        assert_eq!(
            (record.digest.as_str(), record.characteristic.as_str()),
            ("d1", "32003")
        );
        assert_eq!(polynomials::<2, Zp32003>(&record).unwrap(), tiny());
        assert!(find_record(catalog, "other").is_err());
        assert!(find_record(&catalog.replace("grevlex", "lex"), "t@p").is_err());
    }
}
