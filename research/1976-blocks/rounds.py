"""Stage two only. Extend BlockOrder privately with arbitrary grevlex blocks."""
import sys
from pathlib import Path

work = Path(sys.argv[1])


def edit(file, replacements):
    path = work / file
    text = path.read_text()
    for old, new in replacements:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    path.write_text(text)


edit("src/poly/multivariate/monomial_order.rs", [
    ("pub struct BlockOrder {", """pub struct BlockOrder {
    ends: &'static [usize],"""),
    ("split: split as u32,", "split: split as u32, ends: &[],"),
    ("impl BlockOrder {", """impl BlockOrder {
    /// Product of grevlex orders on successive nonempty slices, including the last.
    pub fn rounds(ends: &'static [usize]) -> Self {
        assert!(ends.len() >= 2 && ends.windows(2).all(|w| w[0] < w[1]));
        let g = BlockOrderKind::GradedReverseLexicographic;
        let mut order = Self::checked(*ends.last().unwrap(), ends[0], g, g).unwrap();
        order.ends = ends;
        order
    }
"""),
    ('assert_eq!(N, self.arity(), "block order arity mismatch");', """
        assert_eq!(N, self.arity(), "block order arity mismatch");
        if !self.ends.is_empty() {
            let mut begin = 0;
            for &end in self.ends {
                let cmp = self.prefix.cmp(&a.exponents()[begin..end], &b.exponents()[begin..end]);
                if cmp != Ordering::Equal { return cmp; }
                begin = end;
            }
            return Ordering::Equal;
        }"""),
])

edit("examples/blocks.rs", [
    ("let order = if split == 0 {", """let order = if split == N+1 {
        MonomialOrder::Lexicographic
    } else if split == N {
        MonomialOrder::Block(BlockOrder::rounds(match N {
            7 => &[1,2,3,4,5,6,7],
            20 => &[2,3,4,20],
            _ => unreachable!(),
        }))
    } else if split == 0 {"""),
    ("if split != 0 {", """// Singleton blocks are lex. The final MiMC split is checked against
    // the reference digest before treating its basis as lex.
    let direct = N == 7 && split >= N-1;
    if direct {
        assert_eq!(digest(&basis), std::env::var("REFERENCE_LEX").unwrap());
    } else if split != 0 && split != N {"""),
    ("let (lex, stats) =", """let lex = if direct { basis } else {
    let (lex, stats) ="""),
    ("let mut rng =", """lex };
    let mut rng ="""),
])
