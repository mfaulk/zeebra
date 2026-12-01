//! #1421's count: per corpus row, the linear generators, the variables they lead after row
//! reduction, the generators that row-reduce to zero, and the change in total terms if the led
//! variables were substituted under grobx's keep-if-shorter rule. Counts only, no clock.
//!
//! cargo run --release --example linear_generator_count -- [--builtin]
//!     [--catalog COHORT=PATH]... [--wide-cases COHORT=PATH]... [--markdown]
//! cargo run --release --example linear_generator_count -- --substitute IN OUT
//!
//! `--builtin` counts the cross-library ladder (`external::corpus::ladder`) and the public corpus
//! (`external::public_corpus`). `--catalog` reads `corpus-instance-v1` records and `--wide-cases`
//! `research/wide-corpus/cases.json`. The output is one JSON record per row, or with `--markdown`
//! the summary and per-system tables. A row over an extension field or a modulus past 64 bits is
//! reported as skipped.
//!
//! `--substitute` writes the records of the catalog `IN` in which a substitute is taken, with those
//! generators replaced, so `m34_matrix` can solve the input with and without the substitution.

#[path = "support/linear_generators.rs"]
mod linear_generators;

use linear_generators::{parse, poly, substitute, LinearCount, Poly};
use std::collections::BTreeMap;
use zeebra::{
    grobner::external::{corpus, public_corpus, Instance},
    util::Json,
    MonomialOrder,
};

struct Row {
    cohort: String,
    id: String,
    system: String,
    modulus: String,
    /// `Err` holds why the row was not counted.
    count: Result<LinearCount, String>,
}

fn counted(generators: &[Poly], n: usize, p: u64) -> LinearCount {
    substitute(generators, n, p).1
}

fn instance_row(cohort: &str, instance: &Instance) -> Row {
    let p = instance.field.characteristic;
    let count = if instance.field.extension_degree != 1 {
        Err("extension field".to_string())
    } else {
        instance
            .system
            .iter()
            .map(|g| parse(g, &instance.variables, p))
            .collect::<Result<Vec<_>, _>>()
            .map(|g| counted(&g, instance.variables.len(), p))
    };
    Row {
        cohort: cohort.to_string(),
        id: format!("{}@{}", instance.name, p),
        system: instance.name.clone(),
        modulus: p.to_string(),
        count,
    }
}

fn builtin() -> Vec<Row> {
    let order = MonomialOrder::GradedReverseLexicographic;
    let mut rows = Vec::new();
    for entry in corpus::ladder() {
        for (p, _) in entry.digests {
            if let Some(instance) = corpus::instance(entry.name, *p, order) {
                rows.push(instance_row("ladder", &instance));
            }
        }
    }
    for entry in public_corpus::entries() {
        for (p, _) in entry.digests {
            if let Some(instance) = public_corpus::instance(entry.name, *p, order) {
                rows.push(instance_row("public-679", &instance));
            }
        }
    }
    rows
}

fn text(j: Option<&Json>) -> Result<String, String> {
    j.and_then(Json::as_str)
        .map(str::to_string)
        .ok_or("missing string field".to_string())
}

fn strings(j: Option<&Json>) -> Result<Vec<String>, String> {
    j.map_or(&[][..], Json::items)
        .iter()
        .map(|v| text(Some(v)))
        .collect()
}

fn catalog_generators(record: &Json, n: usize) -> Result<(Vec<Poly>, u64), String> {
    let field = record.get("field").ok_or("missing field")?;
    if field.get("extension_degree").and_then(Json::as_int) != Some(1) {
        return Err("extension field".to_string());
    }
    let p = text(field.get("characteristic"))?
        .parse::<u64>()
        .map_err(|_| "modulus past 64 bits".to_string())?;
    let mut generators = Vec::new();
    for equation in record.get("equations").map_or(&[][..], Json::items) {
        let mut terms = Vec::new();
        for term in equation.items() {
            let coefficient = match term.get("coefficient").map(Json::items) {
                Some([c]) => text(Some(c))?
                    .parse::<u64>()
                    .map_err(|e| format!("coefficient: {e}"))?,
                _ => return Err("a prime-field coefficient is one integer".to_string()),
            };
            let exponents = term
                .get("exponents")
                .map_or(&[][..], Json::items)
                .iter()
                .map(|e| e.as_int().and_then(|e| u32::try_from(e).ok()))
                .collect::<Option<Vec<u32>>>()
                .filter(|e| e.len() == n)
                .ok_or("bad exponent vector")?;
            terms.push((coefficient, exponents));
        }
        generators.push(poly(&terms, p));
    }
    Ok((generators, p))
}

/// The catalog's records in which a substitute is taken, each with those generators replaced by
/// their substitutes. Ids are kept, so a solve of either catalog is compared by id; a record's
/// `normalized_input_digest` is still that of the input as read.
fn substituted_catalog(source: &str) -> Result<Json, String> {
    let records = Json::parse(source).map_err(|e| format!("catalog is not JSON: {e:?}"))?;
    let mut out = Vec::new();
    for record in records.items() {
        let n = strings(record.get("variables"))?.len();
        let Ok((generators, p)) = catalog_generators(record, n) else {
            continue;
        };
        let (substituted, count) = substitute(&generators, n, p);
        if count.adopted == 0 {
            continue;
        }
        let equations = record.get("equations").map_or(&[][..], Json::items);
        let replaced: Vec<Json> = equations
            .iter()
            .zip(generators.iter().zip(&substituted))
            .map(|(as_read, (before, after))| {
                if before == after {
                    return as_read.clone();
                }
                Json::Array(
                    after
                        .iter()
                        .map(|(exponents, coefficient)| {
                            let exponents = exponents.iter().map(|e| Json::int(*e)).collect();
                            Json::object([
                                (
                                    "coefficient",
                                    Json::Array(vec![Json::string(coefficient.to_string())]),
                                ),
                                ("exponents", Json::Array(exponents)),
                            ])
                        })
                        .collect(),
                )
            })
            .collect();
        let Json::Object(fields) = record else {
            return Err("a record is an object".to_string());
        };
        out.push(Json::Object(
            fields
                .iter()
                .map(|(key, value)| match key.as_str() {
                    "equations" => (key.clone(), Json::Array(replaced.clone())),
                    _ => (key.clone(), value.clone()),
                })
                .collect(),
        ));
    }
    Ok(Json::Array(out))
}

/// The rows of a `corpus-instance-v1` catalog.
fn catalog(cohort: &str, source: &str) -> Result<Vec<Row>, String> {
    let records = Json::parse(source).map_err(|e| format!("catalog is not JSON: {e:?}"))?;
    let mut rows = Vec::new();
    for record in records.items() {
        let id = text(record.get("id"))?;
        if text(record.get("schema"))? != "corpus-instance-v1" {
            return Err(format!("{id}: not a corpus-instance-v1 record"));
        }
        let variables = strings(record.get("variables"))?;
        rows.push(Row {
            cohort: cohort.to_string(),
            system: id.split('@').next().unwrap_or(&id).to_string(),
            modulus: record
                .get("field")
                .and_then(|f| text(f.get("characteristic")).ok())
                .unwrap_or_default(),
            count: catalog_generators(record, variables.len())
                .map(|(g, p)| counted(&g, variables.len(), p)),
            id,
        });
    }
    Ok(rows)
}

/// The rows of `research/wide-corpus/cases.json`, whose generators are text.
fn wide_cases(cohort: &str, source: &str) -> Result<Vec<Row>, String> {
    let cases = Json::parse(source).map_err(|e| format!("cases are not JSON: {e:?}"))?;
    let mut rows = Vec::new();
    for case in cases.items() {
        let name = text(case.get("name"))?;
        let modulus = text(case.get("modulus"))?;
        let variables = strings(case.get("variables"))?;
        let generators = strings(case.get("generators"))?;
        let count = match modulus.parse::<u64>() {
            Err(_) => Err("modulus past 64 bits".to_string()),
            Ok(p) => generators
                .iter()
                .map(|g| parse(g, &variables, p))
                .collect::<Result<Vec<_>, _>>()
                .map(|g| counted(&g, variables.len(), p)),
        };
        rows.push(Row {
            cohort: cohort.to_string(),
            id: format!("{name}@{}", text(case.get("field"))?),
            system: name,
            modulus,
            count,
        });
    }
    Ok(rows)
}

fn row_json(row: &Row) -> Json {
    let mut fields = vec![
        ("cohort", Json::string(&row.cohort)),
        ("id", Json::string(&row.id)),
        ("modulus", Json::string(&row.modulus)),
    ];
    match &row.count {
        Err(why) => fields.push(("skipped", Json::string(why))),
        Ok(c) => fields.extend([
            ("variables", Json::size(c.variables)),
            ("generators", Json::size(c.generators)),
            ("linear", Json::size(c.linear)),
            ("led", Json::size(c.led.len())),
            ("inconsistent", Json::size(usize::from(c.inconsistent))),
            ("reduce_to_zero", Json::size(c.reduce_to_zero)),
            ("holders", Json::size(c.holders)),
            ("adopted", Json::size(c.adopted)),
            ("capped", Json::size(c.capped)),
            ("terms_before", Json::size(c.terms_before)),
            ("terms_after", Json::size(c.terms_after)),
        ]),
    }
    Json::object(fields)
}

#[derive(Default)]
struct Totals {
    rows: usize,
    skipped: usize,
    with_linear: usize,
    with_led: usize,
    with_adopted: usize,
    with_zero: usize,
    terms_before: usize,
    terms_after: usize,
}

impl Totals {
    fn add(&mut self, row: &Row) {
        match &row.count {
            Err(_) => self.skipped += 1,
            Ok(c) => {
                self.rows += 1;
                self.with_linear += usize::from(c.linear > 0);
                self.with_led += usize::from(!c.led.is_empty());
                self.with_adopted += usize::from(c.adopted > 0);
                self.with_zero += usize::from(c.reduce_to_zero > 0);
                self.terms_before += c.terms_before;
                self.terms_after += c.terms_after;
            }
        }
    }

    fn line(&self, name: &str) -> String {
        format!(
            "| {name} | {} | {} | {} | {} | {} | {} | {} | {} | {} |",
            self.rows,
            self.skipped,
            self.with_linear,
            self.with_led,
            self.with_adopted,
            self.with_zero,
            self.terms_before,
            self.terms_after,
            self.terms_after as i64 - self.terms_before as i64,
        )
    }
}

/// The summary by cohort, then one line per system and distinct count, its fields joined.
fn markdown(rows: &[Row]) -> String {
    let mut out = String::from(
        "| Cohort | Rows counted | Skipped | With a linear generator | With a led variable | \
         With a substitute taken | With a generator reducing to zero | Terms before | Terms after | Change |\n\
         |---|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n",
    );
    let mut cohorts: Vec<&str> = Vec::new();
    let mut all = Totals::default();
    for row in rows {
        if !cohorts.contains(&row.cohort.as_str()) {
            cohorts.push(&row.cohort);
        }
        all.add(row);
    }
    for cohort in &cohorts {
        let mut totals = Totals::default();
        rows.iter()
            .filter(|r| r.cohort == *cohort)
            .for_each(|r| totals.add(r));
        out.push_str(&totals.line(cohort));
        out.push('\n');
    }
    out.push_str(&all.line("**all**"));
    out.push_str(
        "\n\n| Cohort | System | Fields | Variables | Generators | Linear | Led | Reduce to zero | \
         Holders | Substitutes taken | Terms before | Terms after |\n\
         |---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|\n",
    );
    let mut groups: BTreeMap<(usize, &str, String), usize> = BTreeMap::new();
    for row in rows {
        let cohort = cohorts.iter().position(|c| *c == row.cohort).unwrap();
        let cells = match &row.count {
            Err(why) => format!("skipped: {why} | | | | | | | | "),
            Ok(c) => format!(
                "{} | {} | {} | {} | {} | {} | {} | {} | {}",
                c.variables,
                c.generators,
                c.linear,
                c.led.len(),
                c.reduce_to_zero,
                c.holders,
                c.adopted,
                c.terms_before,
                c.terms_after
            ),
        };
        *groups.entry((cohort, &row.system, cells)).or_default() += 1;
    }
    for ((cohort, system, cells), fields) in groups {
        out.push_str(&format!(
            "| {} | {system} | {fields} | {cells} |\n",
            cohorts[cohort]
        ));
    }
    out
}

fn run(args: &[String]) -> Result<String, String> {
    let mut rows = Vec::new();
    let mut as_markdown = false;
    let mut i = 0;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--builtin" => rows.extend(builtin()),
            "--markdown" => as_markdown = true,
            "--catalog" | "--wide-cases" => {
                i += 1;
                let (cohort, path) = args
                    .get(i)
                    .and_then(|a| a.split_once('='))
                    .ok_or(format!("{flag} takes COHORT=PATH"))?;
                let source = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
                rows.extend(if flag == "--catalog" {
                    catalog(cohort, &source)?
                } else {
                    wide_cases(cohort, &source)?
                });
            }
            "--substitute" => {
                let (from, to) = (args.get(i + 1), args.get(i + 2));
                let (Some(from), Some(to)) = (from, to) else {
                    return Err("--substitute takes IN OUT".to_string());
                };
                let source = std::fs::read_to_string(from).map_err(|e| format!("{from}: {e}"))?;
                let catalog = substituted_catalog(&source)?;
                let records = catalog.items().len();
                std::fs::write(to, catalog.to_json() + "\n").map_err(|e| format!("{to}: {e}"))?;
                return Ok(format!("{records} records with a substitute taken\n"));
            }
            other => return Err(format!("unexpected argument {other}")),
        }
        i += 1;
    }
    if rows.is_empty() {
        return Err("no rows: pass --builtin, --catalog or --wide-cases".to_string());
    }
    Ok(if as_markdown {
        markdown(&rows)
    } else {
        rows.iter()
            .map(|r| row_json(r).to_json().replace('\n', "") + "\n")
            .collect()
    })
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(out) => print!("{out}"),
        Err(why) => {
            eprintln!("linear_generator_count: {why}");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const RECORD: &str = r#"[{"schema":"corpus-instance-v1","id":"toy@p101",
        "field":{"characteristic":"101","extension_degree":1},"variables":["x","y"],
        "equations":[[{"coefficient":["1"],"exponents":[1,0]},{"coefficient":["1"],"exponents":[0,1]}],
                     [{"coefficient":["1"],"exponents":[1,1]},{"coefficient":["1"],"exponents":[0,2]},
                      {"coefficient":["100"],"exponents":[0,0]}]]}]"#;

    // A catalog record is counted from its exponent vectors: x+y leads x, and xy+y^2-1 shortens to -1.
    #[test]
    fn counts_a_catalog_record() {
        let rows = catalog("toy", RECORD).unwrap();
        let count = rows[0].count.clone().unwrap();
        assert_eq!(
            (rows[0].system.as_str(), count.linear, count.led),
            ("toy", 1, vec![0])
        );
        assert_eq!(
            (count.adopted, count.terms_before, count.terms_after),
            (1, 5, 3)
        );
    }

    // A wide-corpus case is counted from its text, and a modulus past 64 bits is skipped, not miscounted.
    #[test]
    fn counts_wide_cases_and_skips_a_256_bit_modulus() {
        let cases = r#"[{"name":"a","field":"f","modulus":"101","variables":["x","y"],"generators":["x+y","x*y+y^2-1"]},
            {"name":"a","field":"big","modulus":"21888242871839275222246405745257275088548364400416034343698204186575808495617",
             "variables":["x"],"generators":["x"]}]"#;
        let rows = wide_cases("wide", cases).unwrap();
        assert_eq!(rows[0].count.clone().unwrap().adopted, 1);
        assert_eq!(rows[1].count, Err("modulus past 64 bits".to_string()));
    }

    // Katsura's one linear generator leads a variable at every ladder rung, and no substitute is shorter.
    #[test]
    fn the_ladder_katsura_rows_lead_one_variable() {
        let rows = builtin();
        let katsura: Vec<&Row> = rows
            .iter()
            .filter(|r| r.system.starts_with("katsura"))
            .collect();
        assert!(!katsura.is_empty());
        for row in katsura {
            let count = row.count.clone().unwrap();
            assert_eq!(
                (count.linear, count.led.len(), count.adopted),
                (1, 1, 0),
                "{}",
                row.id
            );
        }
    }

    // The substituted catalog keeps a record's id, replaces only the generator that shortened, and reads back to nothing left to take.
    #[test]
    fn the_substituted_catalog_replaces_only_what_shortened() {
        let out = substituted_catalog(RECORD).unwrap();
        let [record] = out.items() else {
            panic!("one record")
        };
        assert_eq!(record.get("id").and_then(Json::as_str), Some("toy@p101"));
        let (after, p) = catalog_generators(record, 2).unwrap();
        let (before, _) = catalog_generators(&Json::parse(RECORD).unwrap().items()[0], 2).unwrap();
        assert_eq!(after[0], before[0]);
        assert_eq!(after[1], poly(&[(100, vec![0, 0])], p));
        assert_eq!(
            substituted_catalog(&out.to_json()).unwrap().items().len(),
            0
        );
    }

    // The markdown summary totals its rows and reports a skipped row as skipped.
    #[test]
    fn the_summary_totals_rows_and_skips() {
        let mut rows = catalog("toy", RECORD).unwrap();
        rows.push(Row {
            cohort: "toy".into(),
            id: "big@x".into(),
            system: "big".into(),
            modulus: String::new(),
            count: Err("extension field".into()),
        });
        let table = markdown(&rows);
        assert!(
            table.contains("| toy | 1 | 1 | 1 | 1 | 1 | 0 | 5 | 3 | -2 |"),
            "{table}"
        );
        assert!(
            table.contains("| toy | big | 1 | skipped: extension field |"),
            "{table}"
        );
    }

    // An unknown flag and an empty selection are refused.
    #[test]
    fn refuses_bad_arguments() {
        assert!(run(&["--nope".to_string()]).is_err());
        assert!(run(&[]).is_err());
    }
}
