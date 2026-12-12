//! #1224's count of the serial pass (`Engine::eliminate`'s loop in signature order), per batch:
//! its rows by the bidegree of their signature under a two-block split, the multiply-accumulates
//! each row spends on reducer pivots and on earlier rows of its own batch, and the groups of rows
//! no pivot use or promotion connects. A row's signature is `t·lm(f_i)`, so its bidegree is the
//! bidegree the row has in a bihomogenized computation.
//!
//! It also counts the rows a promotion reaches: a promoted row, and any row that applies the final
//! row of one that a promotion reached. Every other row ends as the parallel cascade left it.
//!
//! `ZEEBRA_PASS_COUNT_X=k` turns it on with the first `k` variables as the `x` block; each batch
//! the serial pass reduces is then one `pass-count {json}` line on standard error.

use std::{
    collections::{BTreeMap, HashMap},
    sync::OnceLock,
};

use super::{claim::Kind, signature::Signature};

/// The `x` block's size from `ZEEBRA_PASS_COUNT_X`, read once; `None` leaves the count off.
pub(super) fn x_variables() -> Option<usize> {
    static X: OnceLock<Option<usize>> = OnceLock::new();
    *X.get_or_init(|| std::env::var("ZEEBRA_PASS_COUNT_X").ok()?.parse().ok())
}

type Class = (u32, u32);

#[derive(Clone, Debug)]
struct Row {
    class: Class,
    promoted: bool,
    kind: Kind,
    /// Products before the serial pass (the team's pass against the reducer block).
    earlier: u64,
    /// Products of the serial pass, as the engine counts them.
    later: u64,
    /// Of the serial pass's products, by pivot: a reducer row, an earlier row of the batch in this
    /// row's class, an earlier row in another class.
    reducer: u64,
    same: u64,
    cross: u64,
    /// A promoted row, or a row that applied the final row of a reached one.
    reached: bool,
}

/// One batch's serial pass, row by row in the order the pass reduces them.
#[derive(Debug)]
pub(super) struct Pass<const N: usize> {
    x: usize,
    rows: Vec<Row>,
    /// Union-find over rows: a pivot use of an earlier row, or a promotion, joins two rows.
    parent: Vec<u32>,
    /// The row whose element promoted the reducer row of this signature.
    triggers: HashMap<Signature<N>, u32>,
    cross_promotions: usize,
}

/// A group of rows nothing connects to the rest of the batch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Group {
    pub later: u64,
    pub rows: usize,
    pub promoted: usize,
    pub classes: usize,
}

/// A bidegree class's totals.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct ClassCount {
    pub rows: usize,
    pub promoted: usize,
    pub elements: usize,
    pub zeros: usize,
    pub singular: usize,
    pub earlier: u64,
    pub later: u64,
    pub reducer: u64,
    pub same: u64,
    pub cross: u64,
    /// Rows a promotion reaches, and their products in the pass.
    pub reached_rows: usize,
    pub reached: u64,
}

/// What [`Pass::finish`] reports.
#[derive(Debug, Default, PartialEq, Eq)]
pub(super) struct Summary {
    pub classes: BTreeMap<Class, ClassCount>,
    /// Rows joined by pivot uses and promotions, largest `later` first.
    pub components: Vec<Group>,
    /// Classes joined by a pivot use or a promotion that crosses them, largest `later` first.
    pub class_groups: Vec<Group>,
    pub cross_promotions: usize,
}

fn find(parent: &mut [u32], mut a: u32) -> u32 {
    while parent[a as usize] != a {
        parent[a as usize] = parent[parent[a as usize] as usize];
        a = parent[a as usize];
    }
    a
}

fn union(parent: &mut [u32], a: u32, b: u32) {
    let (a, b) = (find(parent, a), find(parent, b));
    if a != b {
        parent[a.max(b) as usize] = a.min(b);
    }
}

impl<const N: usize> Pass<N> {
    pub(super) fn new(x: usize) -> Self {
        Self {
            x,
            rows: Vec::new(),
            parent: Vec::new(),
            triggers: HashMap::new(),
            cross_promotions: 0,
        }
    }

    fn class(&self, sig: &Signature<N>) -> Class {
        let e = sig.mono.exponents();
        (e[..self.x].iter().sum(), e[self.x..].iter().sum())
    }

    /// The next row of the pass, before it is reduced.
    pub(super) fn start(&mut self, sig: &Signature<N>, promoted: bool) {
        let k = self.rows.len() as u32;
        let class = self.class(sig);
        self.rows.push(Row {
            class,
            promoted,
            kind: Kind::Zero,
            earlier: 0,
            later: 0,
            reducer: 0,
            same: 0,
            cross: 0,
            reached: promoted,
        });
        self.parent.push(k);
        if let Some(&by) = self.triggers.get(sig) {
            if self.rows[by as usize].class != class {
                self.cross_promotions += 1;
            }
            union(&mut self.parent, k, by);
        }
    }

    /// The row under reduction applied a reducer row.
    pub(super) fn reducer(&mut self, products: u64) {
        self.rows.last_mut().expect("a row is started").reducer += products;
    }

    /// The row under reduction applied the final row of row `j` of this batch.
    pub(super) fn earlier(&mut self, j: u32, products: u64) {
        let k = self.rows.len() - 1;
        if self.rows[j as usize].class == self.rows[k].class {
            self.rows[k].same += products;
        } else {
            self.rows[k].cross += products;
        }
        self.rows[k].reached |= self.rows[j as usize].reached;
        union(&mut self.parent, k as u32, j);
    }

    /// The row under reduction ended as an element and promoted the reducer row of signature `s`.
    pub(super) fn promote(&mut self, s: Signature<N>) {
        self.triggers.insert(s, self.rows.len() as u32 - 1);
    }

    /// The row under reduction is done.
    pub(super) fn end(&mut self, kind: Kind, earlier: u64, later: u64) {
        let row = self.rows.last_mut().expect("a row is started");
        row.kind = kind;
        row.earlier = earlier;
        row.later = later;
    }

    pub(super) fn finish(mut self) -> Summary {
        let mut classes: BTreeMap<Class, ClassCount> = BTreeMap::new();
        for row in &self.rows {
            let c = classes.entry(row.class).or_default();
            c.rows += 1;
            c.promoted += usize::from(row.promoted);
            match row.kind {
                Kind::Element => c.elements += 1,
                Kind::Zero => c.zeros += 1,
                Kind::Singular => c.singular += 1,
            }
            c.earlier += row.earlier;
            c.later += row.later;
            c.reducer += row.reducer;
            c.same += row.same;
            c.cross += row.cross;
            if row.reached {
                c.reached_rows += 1;
                c.reached += row.later;
            }
        }
        // Rows by component, and the classes each component holds.
        let mut by_root: BTreeMap<u32, (Group, Vec<Class>)> = BTreeMap::new();
        for k in 0..self.rows.len() {
            let root = find(&mut self.parent, k as u32);
            let row = &self.rows[k];
            let (group, held) = by_root.entry(root).or_default();
            group.later += row.later;
            group.rows += 1;
            group.promoted += usize::from(row.promoted);
            if !held.contains(&row.class) {
                held.push(row.class);
            }
        }
        // Classes joined wherever one component holds two of them.
        let ids: Vec<Class> = classes.keys().copied().collect();
        let at = |c: &Class| ids.binary_search(c).expect("a counted class") as u32;
        let mut class_parent: Vec<u32> = (0..ids.len() as u32).collect();
        let mut components = Vec::new();
        for (mut group, held) in by_root.into_values() {
            group.classes = held.len();
            for pair in held.windows(2) {
                union(&mut class_parent, at(&pair[0]), at(&pair[1]));
            }
            components.push(group);
        }
        let mut merged: BTreeMap<u32, Group> = BTreeMap::new();
        for (k, id) in ids.iter().enumerate() {
            let group = merged.entry(find(&mut class_parent, k as u32)).or_default();
            let c = &classes[id];
            group.later += c.later;
            group.rows += c.rows;
            group.promoted += c.promoted;
            group.classes += 1;
        }
        let mut class_groups: Vec<Group> = merged.into_values().collect();
        components.sort_by(|a, b| b.cmp(a));
        class_groups.sort_by(|a, b| b.cmp(a));
        Summary {
            classes,
            components,
            class_groups,
            cross_promotions: self.cross_promotions,
        }
    }
}

impl Summary {
    /// One line of JSON. Components with no promoted row are summed, since only their count,
    /// total and largest are read; the others are listed.
    pub(super) fn to_json(&self, head: &str) -> String {
        let group = |g: &Group| format!("[{},{},{},{}]", g.later, g.rows, g.promoted, g.classes);
        let classes: Vec<String> = self
            .classes
            .iter()
            .map(|((dx, dy), c)| {
                format!(
                    "[{dx},{dy},{},{},{},{},{},{},{},{},{},{},{},{}]",
                    c.rows,
                    c.promoted,
                    c.elements,
                    c.zeros,
                    c.singular,
                    c.earlier,
                    c.later,
                    c.reducer,
                    c.same,
                    c.cross,
                    c.reached_rows,
                    c.reached
                )
            })
            .collect();
        let (dirty, clean): (Vec<&Group>, Vec<&Group>) =
            self.components.iter().partition(|g| g.promoted > 0);
        let clean_later: u64 = clean.iter().map(|g| g.later).sum();
        let clean_rows: usize = clean.iter().map(|g| g.rows).sum();
        let clean_largest = clean.iter().map(|g| g.later).max().unwrap_or(0);
        let clean_mixed = clean.iter().filter(|g| g.classes > 1).count();
        format!(
            "{{{head},\"classes\":[{}],\"promoted_components\":[{}],\"clean_components\":{},\
             \"clean_rows\":{clean_rows},\"clean_later\":{clean_later},\
             \"clean_largest\":{clean_largest},\"clean_mixed\":{clean_mixed},\
             \"class_groups\":[{}],\"cross_promotions\":{}}}",
            classes.join(","),
            dirty.iter().map(|g| group(g)).collect::<Vec<_>>().join(","),
            clean.len(),
            self.class_groups
                .iter()
                .map(group)
                .collect::<Vec<_>>()
                .join(","),
            self.cross_promotions
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Monomial;

    fn sig(exponents: [u32; 4], index: u32) -> Signature<4> {
        Signature::new(Monomial::new(&exponents), index)
    }

    /// A pass's rows are grouped by signature bidegree, a pivot use of an earlier row or a
    /// promotion joins two rows, and classes are joined only where a component holds both.
    #[test]
    fn test_pass_groups_rows_by_bidegree_and_by_what_connects_them() {
        let mut pass = Pass::<4>::new(2);
        // Row 0, class (2, 1): an element that promotes a reducer of class (2, 1).
        pass.start(&sig([1, 1, 1, 0], 0), false);
        pass.reducer(5);
        pass.promote(sig([2, 0, 0, 1], 1));
        pass.end(Kind::Element, 7, 5);
        // Row 1, class (1, 2): alone.
        pass.start(&sig([1, 0, 1, 1], 0), false);
        pass.reducer(3);
        pass.end(Kind::Zero, 1, 3);
        // Row 2, class (2, 1): the promoted row, which uses row 0.
        pass.start(&sig([2, 0, 0, 1], 1), true);
        pass.earlier(0, 4);
        pass.end(Kind::Singular, 0, 4);
        // Row 3, class (1, 2): uses row 1.
        pass.start(&sig([0, 1, 2, 0], 2), false);
        pass.earlier(1, 2);
        pass.end(Kind::Element, 0, 2);
        let summary = pass.finish();

        assert_eq!(summary.classes.len(), 2);
        let c = summary.classes[&(2, 1)];
        assert_eq!((c.rows, c.promoted, c.elements, c.singular), (2, 1, 1, 1));
        assert_eq!(
            (c.earlier, c.later, c.reducer, c.same, c.cross),
            (7, 9, 5, 4, 0)
        );
        // The promoted row is reached; the row that promoted it is not.
        assert_eq!((c.reached_rows, c.reached), (1, 4));
        assert_eq!(summary.classes[&(1, 2)].reached_rows, 0);
        let dirty = Group {
            later: 9,
            rows: 2,
            promoted: 1,
            classes: 1,
        };
        let clean = Group {
            later: 5,
            rows: 2,
            promoted: 0,
            classes: 1,
        };
        assert_eq!(summary.components, vec![dirty, clean]);
        assert_eq!(summary.class_groups, vec![dirty, clean]);
        assert_eq!(summary.cross_promotions, 0);
        let json = summary.to_json("\"batch\":3");
        assert!(json.contains("\"promoted_components\":[[9,2,1,1]]"));
        assert!(json.contains("\"clean_components\":1,\"clean_rows\":2,\"clean_later\":5"));
    }

    /// A pivot use across two classes is counted as cross and joins the two classes into one group.
    #[test]
    fn test_a_cross_class_pivot_joins_its_classes() {
        let mut pass = Pass::<4>::new(2);
        pass.start(&sig([1, 1, 1, 0], 0), false);
        pass.end(Kind::Element, 0, 0);
        pass.start(&sig([1, 0, 1, 1], 0), false);
        pass.earlier(0, 6);
        pass.end(Kind::Element, 0, 6);
        let summary = pass.finish();
        assert_eq!(summary.classes[&(1, 2)].cross, 6);
        assert_eq!(summary.components.len(), 1);
        assert_eq!(summary.components[0].classes, 2);
        assert_eq!(summary.class_groups.len(), 1);
        assert_eq!(summary.class_groups[0].classes, 2);
    }

    /// A row that applies the final row of a promoted row is reached, and so is a row that
    /// applies that one; a row that applies only unreached rows is not.
    #[test]
    fn test_a_promotion_reaches_the_rows_that_apply_it() {
        let mut pass = Pass::<4>::new(2);
        pass.start(&sig([1, 1, 1, 0], 0), false);
        pass.promote(sig([2, 0, 1, 0], 1));
        pass.end(Kind::Element, 0, 1);
        pass.start(&sig([2, 0, 1, 0], 1), true);
        pass.end(Kind::Element, 0, 2);
        pass.start(&sig([2, 1, 0, 0], 0), false);
        pass.earlier(0, 4);
        pass.end(Kind::Element, 0, 4);
        pass.start(&sig([3, 0, 0, 0], 0), false);
        pass.earlier(1, 8);
        pass.end(Kind::Element, 0, 8);
        pass.start(&sig([3, 0, 0, 0], 1), false);
        pass.earlier(3, 16);
        pass.end(Kind::Zero, 0, 16);
        let c = pass.finish().classes[&(3, 0)];
        assert_eq!((c.rows, c.later), (3, 28));
        assert_eq!((c.reached_rows, c.reached), (2, 24));
    }
}
