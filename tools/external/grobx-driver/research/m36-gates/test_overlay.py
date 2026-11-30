#!/usr/bin/env python3
"""#1332: the gate overlay's anchors, on excerpts of grobx 0.155.1 and of the driver."""
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import overlay  # noqa: E402

MATRIX = '''pub(crate) fn combines_rows(p: u64) -> bool {
    p >= COMBINES_FROM
}
pub(crate) fn tests_rows<F: Field>(p: u64) -> bool {
    F::LANES == 1 && zero_combinations(p).is_some()
}
fn sketches(matrix: &Matrix) -> bool {
    let takes = true;
}
impl Combine {
    fn coef(&mut self, p: u64) -> u64 {
        1
    }
    fn word(&mut self) -> u128 {
        2
    }
}
'''
F4 = '''pub(crate) fn learn_tests<F: Field, M: Format, C: Cofactors<F, M>, T: Trace, L: Learner>() -> bool {
    !T::LISTENS && L::LISTENS && !C::TRACKS
}
pub(crate) fn plain_sketches<F: Field, M: Format, C: Cofactors<F, M>, T: Trace, L: Learner>() -> bool
{
    combines::<F, M, C, T, L>() && F::PACKS
}
'''
ENTRY = '                ("rows", Some(by.unwrap_or("prime")))\n'
DRIVER = '''fn identity() -> Value {
    json!({"contract":1,"revision":REVISION,"version":grobx::VERSION})
}
    let outcome = grobx::groebner(&text, &params).map_err(|e| e.to_string())?;
    output["solve_ns"] = json!(solve_ns);
'''


class Overlay(unittest.TestCase):
    # Every random path is closed by the one gate; the deterministic cutoffs are untouched.
    def test_every_random_path_takes_the_gate(self):
        m = overlay.matrix(MATRIX)
        self.assertIn(f'{overlay.GATE} && p >= COMBINES_FROM', m)
        self.assertIn(f'{overlay.GATE} && F::LANES == 1 && zero_combinations(p).is_some()', m)
        self.assertIn(f'fn sketches(matrix: &Matrix) -> bool {{\n    if !{overlay.GATE} {{\n        return false;', m)
        self.assertEqual(m.count('crate::research_gates::drew();'), 2)
        f = overlay.f4(F4)
        self.assertIn(f'{overlay.GATE} && !T::LISTENS && L::LISTENS', f)
        self.assertIn(f'{overlay.GATE} && combines::<F, M, C, T, L>() && F::PACKS', f)
        self.assertIn('"research-gate"', overlay.entry(ENTRY))

    # The driver defaults to the closed gate, refuses a closed-gate draw, and says it is modified.
    def test_driver_defaults_closed_and_labels_itself(self):
        d = overlay.driver(DRIVER)
        self.assertIn('None => false,', d)
        self.assertIn('if !random && draws != 0 {', d)
        self.assertIn('"configuration":"modified"', d)
        self.assertIn('output["research_gates"]', d)
        self.assertIn('mod m36_gate_tests', d)

    # Missing and duplicated anchors fail closed rather than patching another solver path.
    def test_changed_anchors_are_refused(self):
        for patch, text in ((overlay.matrix, MATRIX), (overlay.f4, F4), (overlay.entry, ENTRY),
                            (overlay.driver, DRIVER)):
            for broken in ('', text + text):
                with self.subTest(patch=patch.__name__, doubled=bool(broken)), self.assertRaises(ValueError):
                    patch(broken)

    # A source file that is not the pin's is refused before anything is written.
    def test_a_different_source_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp, 'src')
            src.mkdir()
            for rel in overlay.SOURCES:
                Path(tmp, rel).write_text('not grobx\n')
            with self.assertRaises(ValueError):
                overlay.apply(tmp, tmp)
            self.assertFalse((src / 'research_gates.rs').exists())

    # The tree digest ignores git metadata and cargo's marker, and nothing else.
    def test_tree_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'src').mkdir()
            (root / 'src/lib.rs').write_text('x')
            base = overlay.tree_digest(root)
            (root / '.git').mkdir()
            (root / '.git/HEAD').write_text('ref')
            (root / '.cargo-ok').write_text('ok')
            self.assertEqual(overlay.tree_digest(root), base)
            (root / 'extra').write_text('y')
            self.assertNotEqual(overlay.tree_digest(root), base)


if __name__ == '__main__':
    unittest.main()
