use crate::{
    poly::{MonomialMap, MonomialOrder, MonomialSet},
    FiniteField, Monomial, MultivariatePolynomial,
};

/// A Gröbner basis as sparse rows over one shared list of monomials (#1342).
///
/// The columns are distinct monomials in descending order. An element is its nonzero
/// `(column, coefficient)` entries by ascending column, so its terms read in descending order and
/// the first is its lead. A term costs `size_of::<(u32, F)>()` bytes, 16 over a 64-bit field and
/// 8 over a 32-bit one, where a [`MultivariatePolynomial`] spends a hash-map slot of 99-122 bytes
/// on it (`docs/research/m37-output-type.md`). A column need not occur in any element.
///
/// ```
/// use zeebra::{
///     fields::Zp32003,
///     grobner::{benchmark_systems::katsura, f4_columns_reported, f4_reported, F4Options},
///     MonomialOrder, One,
/// };
///
/// let system = katsura::<5, Zp32003>();
/// let order = MonomialOrder::GradedReverseLexicographic;
/// let options = F4Options::default();
/// let basis = f4_columns_reported(&system, order, &options).0.unwrap();
/// let (lead, coefficient) = basis.terms(0).next().unwrap();
/// assert_eq!(basis.polynomial(0).leading_monomial(order), *lead);
/// assert_eq!(*coefficient, Zp32003::one());
/// assert_eq!(basis.into_polynomials(), f4_reported(&system, order, &options).0.unwrap());
/// ```
#[derive(Clone, Debug)]
pub struct ColumnBasis<const N: usize, F> {
    order: MonomialOrder,
    columns: Vec<Monomial<N>>,
    rows: Vec<Vec<(u32, F)>>,
}

impl<const N: usize, F: FiniteField> ColumnBasis<N, F> {
    /// `columns` descending under `order`, each row ascending by column with no zero entry.
    pub(crate) fn from_rows(
        order: MonomialOrder,
        columns: Vec<Monomial<N>>,
        rows: Vec<Vec<(u32, F)>>,
    ) -> Self {
        debug_assert!(columns.windows(2).all(|w| order.cmp(&w[0], &w[1]).is_gt()));
        debug_assert!(rows.iter().all(|row| {
            row.windows(2).all(|w| w[0].0 < w[1].0)
                && row
                    .iter()
                    .all(|&(c, v)| (c as usize) < columns.len() && !v.is_zero())
        }));
        Self {
            order,
            columns,
            rows,
        }
    }

    /// The same polynomials in the same order, each dropped as its row is built.
    ///
    /// # Panics
    /// If the polynomials hold more than `u32::MAX` distinct monomials.
    pub fn from_polynomials(
        basis: Vec<MultivariatePolynomial<N, F>>,
        order: MonomialOrder,
    ) -> Self {
        let mut seen = MonomialSet::default();
        for p in &basis {
            seen.extend(
                p.terms()
                    .iter()
                    .filter(|(_, c)| !c.is_zero())
                    .map(|(m, _)| *m),
            );
        }
        let mut columns: Vec<Monomial<N>> = seen.into_iter().collect();
        crate::sorting::sort_monomials_descending(&mut columns, order);
        let mut position: MonomialMap<N, u32> =
            MonomialMap::with_capacity_and_hasher(columns.len(), Default::default());
        for (k, m) in columns.iter().enumerate() {
            position.insert(
                *m,
                u32::try_from(k).expect("at most u32::MAX distinct monomials"),
            );
        }
        let rows = basis
            .into_iter()
            .map(|p| {
                let mut row: Vec<(u32, F)> = p
                    .terms()
                    .iter()
                    .filter(|(_, c)| !c.is_zero())
                    .map(|(m, c)| (position[m], *c))
                    .collect();
                crate::sorting::sort_entries(&mut row);
                row
            })
            .collect();
        Self {
            order,
            columns,
            rows,
        }
    }

    /// The order the columns descend under.
    pub fn order(&self) -> MonomialOrder {
        self.order
    }

    /// The number of basis elements.
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// The shared monomials, descending.
    pub fn columns(&self) -> &[Monomial<N>] {
        &self.columns
    }

    /// Element `i` as `(column, coefficient)` entries by ascending column.
    ///
    /// # Panics
    /// If `i` is not below [`Self::len`], as [`Self::terms`] and [`Self::polynomial`] do.
    pub fn row(&self, i: usize) -> &[(u32, F)] {
        &self.rows[i]
    }

    /// Element `i`'s terms in descending order, the lead first.
    pub fn terms(&self, i: usize) -> impl ExactSizeIterator<Item = (&Monomial<N>, &F)> + '_ {
        self.rows[i]
            .iter()
            .map(|(c, v)| (&self.columns[*c as usize], v))
    }

    /// The terms of all elements together.
    pub fn term_count(&self) -> usize {
        self.rows.iter().map(Vec::len).sum()
    }

    /// Element `i` as a polynomial.
    pub fn polynomial(&self, i: usize) -> MultivariatePolynomial<N, F> {
        MultivariatePolynomial::from_distinct_terms(self.terms(i).map(|(m, c)| (*m, *c)))
    }

    /// Every element as a polynomial, in order, each row freed as its polynomial is built.
    pub fn into_polynomials(self) -> Vec<MultivariatePolynomial<N, F>> {
        let columns = self.columns;
        self.rows
            .into_iter()
            .map(|row| {
                MultivariatePolynomial::from_distinct_terms(
                    row.into_iter().map(|(c, v)| (columns[c as usize], v)),
                )
            })
            .collect()
    }
}

/// What an engine hands back before the entry point's return type is applied: the signature
/// engine's column-space interreduction can leave its rows as they are, and every other route
/// builds polynomials.
pub(crate) enum Output<const N: usize, F: FiniteField> {
    Polynomials(Vec<MultivariatePolynomial<N, F>>),
    Columns(ColumnBasis<N, F>),
}

impl<const N: usize, F: FiniteField> Output<N, F> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Output::Polynomials(basis) => basis.len(),
            Output::Columns(basis) => basis.len(),
        }
    }

    pub(crate) fn into_polynomials(self) -> Vec<MultivariatePolynomial<N, F>> {
        match self {
            Output::Polynomials(basis) => basis,
            Output::Columns(basis) => basis.into_polynomials(),
        }
    }

    pub(crate) fn into_columns(self, order: MonomialOrder) -> ColumnBasis<N, F> {
        match self {
            Output::Polynomials(basis) => ColumnBasis::from_polynomials(basis, order),
            Output::Columns(basis) => basis,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::ColumnBasis;
    use crate::{
        fields::Zp13, identities::One, poly::MonomialOrder, Monomial, MultivariatePolynomial,
    };

    type P = MultivariatePolynomial<2, Zp13>;

    fn parse(text: &str) -> P {
        P::parse(text, ["x", "y"]).unwrap()
    }

    /// Polynomials convert to rows over descending shared columns and back unchanged, in order.
    #[test]
    fn test_polynomials_round_trip_through_columns() {
        let order = MonomialOrder::GradedReverseLexicographic;
        let basis = vec![
            parse("y^2 + 3*x + 1"),
            P::zero(),
            parse("5*x*y + y^2 + 2*x"),
        ];
        let columns = ColumnBasis::from_polynomials(basis.clone(), order);
        let m = |e: [u32; 2]| Monomial::new(&e);
        assert_eq!(
            columns.columns(),
            [m([1, 1]), m([0, 2]), m([1, 0]), m([0, 0])]
        );
        assert_eq!(columns.len(), 3);
        assert_eq!(columns.term_count(), 6);
        assert_eq!(columns.order(), order);
        let one = Zp13::one();
        let three = one + one + one;
        assert_eq!(columns.row(0), [(1, one), (2, three), (3, one)]);
        assert!(columns.row(1).is_empty());
        for (i, p) in basis.iter().enumerate() {
            assert_eq!(&columns.polynomial(i), p);
        }
        assert_eq!(columns.into_polynomials(), basis);
    }

    /// An element's terms read in descending order under the basis' order, the lead first.
    #[test]
    fn test_terms_descend_under_the_order() {
        for order in [
            MonomialOrder::Lexicographic,
            MonomialOrder::GradedReverseLexicographic,
        ] {
            let p = parse("x*y^3 + 4*x^2 + 7*y + 2");
            let columns = ColumnBasis::from_polynomials(vec![p.clone()], order);
            let terms: Vec<_> = columns.terms(0).map(|(m, _)| *m).collect();
            assert_eq!(terms[0], p.leading_monomial(order));
            assert!(terms.windows(2).all(|w| order.cmp(&w[0], &w[1]).is_gt()));
        }
    }
}
