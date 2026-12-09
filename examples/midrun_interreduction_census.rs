//! #1422: what reducer rows carry after a degree-1 element joins the basis, counted.
//!
//! cargo run --release --features external-runners --example midrun_interreduction_census -- --target eco12-m31
//!
//! Runs exact conventional F4 once (default options, one worker, grevlex) and reads every batch
//! from the observer hook. A reducer row is `t·g` for a basis element `g`; its entries are `g`'s
//! terms shifted. An entry is **removable** when it comes from a *tail* term of `g` that a
//! degree-1 leading monomial in the basis divides: the term an inter-reduction of `g` against
//! the degree-1 elements would remove (grobx `MANUAL.md`, **The basis inter-reduced where an
//! element of degree 1 joins it**). A reducer row whose element's *leading* monomial a degree-1
//! lead of another element divides is counted apart: an inter-reduction of the minimal basis drops
//! that element, and its rows would come from the degree-1 element instead.
//!
//! "Later" batches are those reduced after the run has appended its first element of degree 1.
//! An input generator of degree 1 (Katsura's) is counted as a degree-1 lead from the first batch,
//! but does not open the later window: the run does not need to inter-reduce for it.
//!
//! Products are counted by replaying each batch's default elimination (`Structured` +
//! `BatchOrder::Forward`, as `exact_promotion_census` does); the replay's row operations and
//! candidate products are asserted equal to the run's own counters. A product is one coefficient
//! multiplication. "Products on removable entries" is the first-order saving: one product per
//! removable entry each time its row is subtracted, ignoring the fill-in it would also have
//! spared. Counts are deterministic and independent of the machine.
//!
//! `--per-batch` adds one line per batch.
use zeebra::{
    fields::{PrimeFieldElement64, Zp2147483647},
    grobner::{
        benchmark_systems::{eco, katsura},
        external::corpus,
        f4::{macaulay::MacaulayMatrix, symbolic::MonicBasis, symbolic::RowKind},
        f4_observed,
        pairs::CriticalPair,
        BatchObserver, F4Options, F4Parallel, ParallelForward, ParallelSymbolic,
    },
    util::{sha256_hex, Json},
    FiniteField, Monomial, MonomialOrder, MultivariatePolynomial,
};

type Goldilocks = PrimeFieldElement64<18446744069414584321>;
const ORDER: MonomialOrder = MonomialOrder::GradedReverseLexicographic;
const WIDE_CATALOG: &str = include_str!("../research/wide-corpus/cases.json");
const M34_CATALOG: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/research/m34-public-corpus/catalog.json"
);
const NONE: usize = usize::MAX;

type Row<F> = Vec<(usize, F)>;

/// What one basis element contributes to a reducer row, under the degree-1 leads of its batch.
#[derive(Clone, Copy, Default)]
struct ElementCount {
    terms: u64,
    /// Tail terms a degree-1 lead divides.
    removable: u64,
    /// Its leading monomial is divisible by another element's degree-1 lead.
    non_minimal: bool,
    /// Terms after its tail is reduced by the degree-1 elements alone (`terms` when nothing is
    /// removable). Reduction substitutes, so this can be larger than `terms - removable`.
    substituted: u64,
}

/// Per-batch counts.
#[derive(Clone, Copy, Default)]
struct Batch {
    degree: u64,
    later: bool,
    linear: u64,
    reducer_rows: u64,
    reducer_entries: u64,
    removable: u64,
    non_minimal_rows: u64,
    non_minimal_entries: u64,
    /// Reducer entries after each removable row's element is replaced by its substituted form.
    substituted_entries: u64,
    pair_entries: u64,
    pair_removable: u64,
    products: u64,
    reducer_products: u64,
    removable_products: u64,
    non_minimal_products: u64,
}

impl Batch {
    fn add(&mut self, o: &Self) {
        self.reducer_rows += o.reducer_rows;
        self.reducer_entries += o.reducer_entries;
        self.removable += o.removable;
        self.non_minimal_rows += o.non_minimal_rows;
        self.non_minimal_entries += o.non_minimal_entries;
        self.substituted_entries += o.substituted_entries;
        self.pair_entries += o.pair_entries;
        self.pair_removable += o.pair_removable;
        self.products += o.products;
        self.reducer_products += o.reducer_products;
        self.removable_products += o.removable_products;
        self.non_minimal_products += o.non_minimal_products;
    }
}

#[derive(Default)]
struct Census {
    inputs: Option<usize>,
    first_joined: Option<usize>,
    /// The elements' counts under the current batch's degree-1 leads.
    elements: Vec<ElementCount>,
    /// The substituted size of an element, by (element, degree-1 elements at the time).
    substituted: std::collections::HashMap<(usize, usize), u64>,
    current: Batch,
    batches: Vec<Batch>,
    finish_products: u64,
    operations: u64,
}

fn polynomial<const N: usize, F: FiniteField>(
    terms: &[(Monomial<N>, F)],
) -> MultivariatePolynomial<N, F> {
    MultivariatePolynomial::new(terms)
}

impl<const N: usize, F: FiniteField> BatchObserver<N, F> for Census {
    fn batch(&mut self, basis: &MonicBasis<N, F>, pairs: &[CriticalPair<N>]) {
        let inputs = *self.inputs.get_or_insert(basis.len());
        let mut divides = [false; N];
        let mut lead_of = [NONE; N];
        let mut linear: Vec<usize> = Vec::new();
        for i in 0..basis.len() {
            let lead = basis.element(i).leading_monomial;
            if lead.degree() == 1 {
                let j = lead.exponents().iter().position(|&e| e == 1).unwrap();
                divides[j] = true;
                lead_of[j] = i;
                linear.push(i);
                if i >= inputs && self.first_joined.is_none() {
                    self.first_joined = Some(self.batches.len());
                }
            }
        }
        let linear_polynomials: Vec<MultivariatePolynomial<N, F>> = linear
            .iter()
            .map(|&i| polynomial(&basis.element(i).terms))
            .collect();
        let hit = |m: &Monomial<N>| {
            m.exponents()
                .iter()
                .zip(divides.iter())
                .any(|(&e, &d)| d && e > 0)
        };
        self.elements = (0..basis.len())
            .map(|i| {
                let element = basis.element(i);
                let lead = element.leading_monomial;
                let removable = element.terms[1..].iter().filter(|(m, _)| hit(m)).count() as u64;
                let non_minimal = lead.degree() > 1
                    && lead
                        .exponents()
                        .iter()
                        .enumerate()
                        .any(|(j, &e)| e > 0 && lead_of[j] != NONE && lead_of[j] != i);
                let terms = element.terms.len() as u64;
                let substituted = if removable == 0 {
                    terms
                } else {
                    *self
                        .substituted
                        .entry((i, linear.len()))
                        .or_insert_with(|| {
                            let tail = polynomial(&element.terms[1..]);
                            1 + tail.normal_form(&linear_polynomials, ORDER).terms().len() as u64
                        })
                };
                ElementCount {
                    terms,
                    removable,
                    non_minimal,
                    substituted,
                }
            })
            .collect();
        self.current = Batch {
            degree: pairs.first().map_or(0, |p| p.degree),
            later: self.first_joined.is_some(),
            linear: linear.len() as u64,
            ..Batch::default()
        };
    }

    fn matrix(&mut self, matrix: &MacaulayMatrix<N, F>) {
        let columns = matrix.num_columns();
        let mut batch = self.current;
        // Reducer rows with their element's counts, pair rows in arrival order.
        let mut reducers: Vec<(Row<F>, ElementCount)> = Vec::new();
        let mut pairs: Vec<Row<F>> = Vec::new();
        let mut original_leads = vec![false; columns];
        for (r, origin) in matrix.row_origins().iter().enumerate() {
            let row = matrix.matrix().row(r);
            let Some(lead) = row.leading_column() else {
                continue;
            };
            original_leads[lead] = true;
            let count = self.elements[origin.basis_index];
            assert_eq!(row.entries().len() as u64, count.terms);
            match origin.kind {
                RowKind::Reducer => {
                    batch.reducer_rows += 1;
                    batch.reducer_entries += count.terms;
                    batch.removable += count.removable;
                    batch.substituted_entries += count.substituted;
                    if count.non_minimal {
                        batch.non_minimal_rows += 1;
                        batch.non_minimal_entries += count.terms;
                    }
                    reducers.push((row.entries().to_vec(), count));
                }
                RowKind::PairComponent { .. } => {
                    batch.pair_entries += count.terms;
                    batch.pair_removable += count.removable;
                    pairs.push(row.entries().to_vec());
                }
            }
        }
        // `partition_reducers_first`: reducers ascending by lead, pair rows in arrival order.
        reducers.sort_by_key(|(row, _)| row[0].0);
        self.replay(&reducers, &pairs, &original_leads, columns, &mut batch);
        self.batches.push(batch);
    }
}

impl Census {
    /// The shipped elimination (`exact_promotion_census`'s *shipped* arm): head-reduce each pair
    /// row in arrival order, then clear every candidate of pivot columns in increasing lead.
    fn replay<F: FiniteField>(
        &mut self,
        reducers: &[(Row<F>, ElementCount)],
        pairs: &[Row<F>],
        original_leads: &[bool],
        columns: usize,
        batch: &mut Batch,
    ) {
        let mut rows: Vec<Row<F>> = reducers.iter().map(|(r, _)| r.clone()).collect();
        let mut counts: Vec<Option<ElementCount>> =
            reducers.iter().map(|(_, c)| Some(*c)).collect();
        let mut pivot = vec![NONE; columns];
        for (i, row) in rows.iter().enumerate() {
            pivot[row[0].0] = i;
        }
        let mut cells = vec![F::ZERO; columns];
        let charge = |batch: &mut Batch, source: usize, rows: &[Row<F>], counts: &[_]| {
            let len = rows[source].len() as u64;
            batch.products += len;
            if let Some(c) = counts[source] {
                let c: ElementCount = c;
                batch.reducer_products += len;
                batch.removable_products += c.removable;
                if c.non_minimal {
                    batch.non_minimal_products += len;
                }
            }
        };
        for row in pairs {
            for &(c, v) in row {
                cells[c] = v;
            }
            let mut lead = row[0].0;
            loop {
                while lead < columns && cells[lead].is_zero() {
                    lead += 1;
                }
                if lead == columns {
                    break;
                }
                match pivot[lead] {
                    NONE => break,
                    source => {
                        let factor = cells[lead];
                        charge(batch, source, &rows, &counts);
                        subtract(&mut cells, &rows[source], factor);
                        self.operations += 1;
                    }
                }
            }
            if lead == columns {
                continue;
            }
            let finished = take(&mut cells, lead);
            pivot[lead] = rows.len();
            rows.push(finished);
            counts.push(None);
        }
        for lead in 0..columns {
            let target = pivot[lead];
            if target == NONE || original_leads[lead] {
                continue;
            }
            for &(c, v) in &rows[target] {
                cells[c] = v;
            }
            for column in lead + 1..columns {
                let factor = cells[column];
                if factor.is_zero() || pivot[column] == NONE {
                    continue;
                }
                let source = pivot[column];
                charge(batch, source, &rows, &counts);
                self.finish_products += rows[source].len() as u64;
                self.operations += 1;
                subtract(&mut cells, &rows[source], factor);
            }
            take(&mut cells, lead);
        }
    }
}

/// Subtract `factor` times `row` from `cells`.
fn subtract<F: FiniteField>(cells: &mut [F], row: &Row<F>, factor: F) {
    for &(c, v) in row {
        cells[c] -= factor * v;
    }
}

/// The nonzero entries of `cells` from `from` on, scaled monic, with `cells` cleared.
fn take<F: FiniteField>(cells: &mut [F], from: usize) -> Row<F> {
    let mut row: Row<F> = Vec::new();
    for (column, cell) in cells.iter_mut().enumerate().skip(from) {
        if !cell.is_zero() {
            row.push((column, *cell));
            *cell = F::ZERO;
        }
    }
    if let Some(&(_, lead)) = row.first() {
        if lead != F::ONE {
            let inverse = lead.inverse();
            row.iter_mut().for_each(|(_, v)| *v *= inverse);
        }
    }
    row
}

fn wide(field: &str, name: &str) -> (Vec<String>, Vec<String>) {
    let cases = Json::parse(WIDE_CATALOG).unwrap();
    let case = cases
        .items()
        .iter()
        .find(|c| {
            c.get("field").and_then(Json::as_str) == Some(field)
                && c.get("name").and_then(Json::as_str) == Some(name)
        })
        .expect("frozen wide row");
    let text = |key| case.get(key).and_then(Json::as_str).unwrap().to_string();
    assert_eq!(sha256_hex(text("canonical").as_bytes()), text("digest"));
    let strings = |key| -> Vec<String> {
        case.get(key)
            .unwrap()
            .items()
            .iter()
            .map(|s| s.as_str().unwrap().to_string())
            .collect()
    };
    (strings("variables"), strings("generators"))
}

/// A `corpus-instance-v1` record of M34's public catalog, in the generator syntax.
fn m34(id: &str, characteristic: &str) -> (Vec<String>, Vec<String>) {
    let catalog = std::fs::read_to_string(M34_CATALOG).expect("M34 catalog");
    let records = Json::parse(&catalog).unwrap();
    let record = records
        .items()
        .iter()
        .find(|r| r.get("id").and_then(Json::as_str) == Some(id))
        .expect("M34 record");
    let text = |j: Option<&Json>| j.and_then(Json::as_str).unwrap_or("").to_string();
    assert_eq!(text(record.get("order")), "grevlex");
    assert_eq!(
        text(record.get("field").and_then(|f| f.get("characteristic"))),
        characteristic
    );
    let variables: Vec<String> = record
        .get("variables")
        .unwrap()
        .items()
        .iter()
        .map(|v| v.as_str().unwrap().to_string())
        .collect();
    let generators = record
        .get("equations")
        .unwrap()
        .items()
        .iter()
        .map(|equation| {
            let terms: Vec<String> = equation
                .items()
                .iter()
                .map(|term| {
                    let coefficient = text(term.get("coefficient").and_then(|c| c.items().first()));
                    let mut factors: Vec<String> = term
                        .get("exponents")
                        .unwrap()
                        .items()
                        .iter()
                        .zip(&variables)
                        .filter_map(|(e, v)| match e.as_int().unwrap() {
                            0 => None,
                            1 => Some(v.clone()),
                            k => Some(format!("{v}^{k}")),
                        })
                        .collect();
                    factors.insert(0, coefficient);
                    factors.join("*")
                })
                .collect();
            terms.join(" + ")
        })
        .collect();
    (variables, generators)
}

fn parse<const N: usize, F: FiniteField>(
    variables: &[String],
    generators: &[String],
) -> Vec<MultivariatePolynomial<N, F>> {
    let names: [&str; N] = std::array::from_fn(|i| variables[i].as_str());
    generators
        .iter()
        .map(|s| MultivariatePolynomial::parse(s, names).unwrap())
        .collect()
}

fn share(part: u64, whole: u64) -> Json {
    Json::string(format!("{:.4}", part as f64 / whole.max(1) as f64))
}

fn run<const N: usize, F: FiniteField>(target: &str, system: &[MultivariatePolynomial<N, F>]) {
    let options = (F4Options::conventional()).configured(|options| {
        options.parallel = F4Parallel {
            forward: ParallelForward::Serial,
            symbolic: ParallelSymbolic::Serial,
        };
    });
    let mut census = Census::default();
    let (basis, statistics) = f4_observed(system, ORDER, &options, &mut census).expect("exact F4");
    assert_eq!(
        census.finish_products, statistics.candidate_reduction.coefficient_products as u64,
        "the replay's candidate products differ from the run's"
    );
    assert_eq!(
        census.operations, statistics.row_operations as u64,
        "the replay's row operations differ from the run's"
    );
    let per_batch = std::env::args().any(|a| a == "--per-batch");
    let (mut all, mut later) = (Batch::default(), Batch::default());
    for (k, b) in census.batches.iter().enumerate() {
        all.add(b);
        if b.later {
            later.add(b);
        }
        if per_batch {
            let line = Json::object([
                ("target", Json::string(target)),
                ("batch", Json::size(k)),
                ("degree", Json::int(b.degree)),
                ("later", Json::Bool(b.later)),
                ("linear", Json::int(b.linear)),
                ("reducer_rows", Json::int(b.reducer_rows)),
                ("reducer_entries", Json::int(b.reducer_entries)),
                ("removable", Json::int(b.removable)),
                ("non_minimal_entries", Json::int(b.non_minimal_entries)),
                ("substituted_entries", Json::int(b.substituted_entries)),
                ("products", Json::int(b.products)),
                ("removable_products", Json::int(b.removable_products)),
                ("non_minimal_products", Json::int(b.non_minimal_products)),
            ]);
            println!("{}", line.to_json().replace('\n', ""));
        }
    }
    let later_batches = census.batches.iter().filter(|b| b.later).count();
    let summary = |b: &Batch| {
        Json::object([
            ("reducer_rows", Json::int(b.reducer_rows)),
            ("reducer_entries", Json::int(b.reducer_entries)),
            ("removable_entries", Json::int(b.removable)),
            ("removable_share", share(b.removable, b.reducer_entries)),
            ("non_minimal_rows", Json::int(b.non_minimal_rows)),
            ("non_minimal_entries", Json::int(b.non_minimal_entries)),
            ("substituted_entries", Json::int(b.substituted_entries)),
            ("pair_entries", Json::int(b.pair_entries)),
            ("pair_removable", Json::int(b.pair_removable)),
            ("products", Json::int(b.products)),
            ("reducer_products", Json::int(b.reducer_products)),
            ("removable_products", Json::int(b.removable_products)),
            (
                "removable_product_share",
                share(b.removable_products, b.products),
            ),
            ("non_minimal_products", Json::int(b.non_minimal_products)),
        ])
    };
    let line = Json::object([
        ("target", Json::string(target)),
        ("batches", Json::size(census.batches.len())),
        ("inputs", Json::size(census.inputs.unwrap_or(0))),
        (
            "input_linear",
            Json::int(census.batches.first().map_or(0, |b| b.linear)),
        ),
        (
            "first_joined_batch",
            census.first_joined.map_or(Json::Null, Json::size),
        ),
        ("later_batches", Json::size(later_batches)),
        (
            "final_linear",
            Json::int(census.batches.last().map_or(0, |b| b.linear)),
        ),
        ("basis_elements", Json::size(basis.len())),
        ("later_product_share", share(later.products, all.products)),
        ("all", summary(&all)),
        ("later", summary(&later)),
    ]);
    println!("{}", line.to_json().replace('\n', ""));
}

fn main() {
    let target = std::env::args()
        .skip_while(|a| a != "--target")
        .nth(1)
        .expect("--target eco12-m31 | katsura12-m31 | mq11-goldilocks | chandra11-m31");
    match target.as_str() {
        "eco12-m31" => run::<12, Zp2147483647>(&target, &eco::<12, Zp2147483647>()),
        "katsura12-m31" => run::<12, Zp2147483647>(&target, &katsura::<12, Zp2147483647>()),
        "mq11-goldilocks" => {
            let (v, g) = wide("goldilocks", "mq-random-11");
            run::<11, Goldilocks>(&target, &parse(&v, &g));
        }
        "chandra11-m31" => {
            let (v, g) = m34("gen-chandrasekhar-h-11@p31", "2147483647");
            run::<11, Zp2147483647>(&target, &parse(&v, &g));
        }
        // #945's planted dense family, m = 2n, seed = n: one solution, so the basis is linear.
        "mqdense12-m31" => {
            let i = corpus::dense_mq_instance(12, 12, 2147483647, ORDER, true);
            run::<12, Zp2147483647>(&target, &parse(&i.variables, &i.system));
        }
        "mqdense14-m31" => {
            let i = corpus::dense_mq_instance(14, 14, 2147483647, ORDER, true);
            run::<14, Zp2147483647>(&target, &parse(&i.variables, &i.system));
        }
        "katsura8-m31" => run::<8, Zp2147483647>(&target, &katsura::<8, Zp2147483647>()),
        "eco8-m31" => run::<8, Zp2147483647>(&target, &eco::<8, Zp2147483647>()),
        other => panic!("unknown target {other}"),
    }
}
