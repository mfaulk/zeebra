#!/usr/bin/env python3
"""Tests for the lexical half of tools/migrate-f4-options.py."""

import importlib.util
import pathlib
import re
import unittest

PATH = pathlib.Path(__file__).resolve().parent.parent / "migrate-f4-options.py"
SPEC = importlib.util.spec_from_file_location("migrate_f4_options", PATH)
migrate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(migrate)


def flat(text):
    """`text` with every run of whitespace as one space, since rustfmt lays the output out."""
    return re.sub(r"\s+", " ", text).strip()


class Literals(unittest.TestCase):
    def check(self, before, after):
        result = migrate.literals(before)
        self.assertEqual(flat(result), flat(after))
        self.assertEqual(migrate.literals(result), result, "not idempotent")

    def test_fields_are_grouped_renamed_and_imported(self):
        self.check(
            "use zeebra::grobner::F4Options;\n"
            "fn f() -> F4Options { F4Options { max_batches: Some(g(1, 2)), reduction, "
            "parallel_forward: P::Auto { max_workers: 4 }, ..F4Options::baseline() } }",
            "use zeebra::grobner::{F4Options, F4Limits, F4Parallel, F4Reduction}; "
            "fn f() -> F4Options { F4Options { "
            "limits: F4Limits { max_batches: Some(g(1, 2)), ..F4Limits::baseline() }, "
            "reduction: F4Reduction { strategy: reduction, ..F4Reduction::baseline() }, "
            "parallel: F4Parallel { forward: P::Auto { max_workers: 4 }, "
            "..F4Parallel::baseline() }, ..F4Options::baseline() } }",
        )

    def test_a_value_base_lends_its_group(self):
        self.check(
            "let a = F4Options { certify: true, ..options.clone() };",
            "let a = F4Options { verification: F4Verification { certify: true, "
            "..options.verification }, ..options.clone() };",
        )

    def test_a_default_base_is_left_to_inference(self):
        self.check(
            "let a = F4Options { certify: true, ..Default::default() };",
            "let a = F4Options { verification: F4Verification { certify: true, "
            "..Default::default() }, ..Default::default() };",
        )

    def test_a_complete_group_takes_no_base(self):
        self.check(
            "let a = F4Options { parallel_forward: x, parallel_symbolic: y, ..b };",
            "let a = F4Options { parallel: F4Parallel { forward: x, symbolic: y, }, ..b };",
        )

    def test_comments_stay_with_their_field(self):
        self.check(
            "let a = F4Options {\n// a, {\ncertify: true, // why\nmax_batches: None // last\n};",
            "let a = F4Options { verification: F4Verification { // a, { certify: true, // why }, "
            "limits: F4Limits { max_batches: None, // last }, };",
        )

    def test_a_path_prefix_is_kept_and_other_structs_are_untouched(self):
        self.check(
            "let a = z::F4Options { certify: true, ..z::F4Options::default() };",
            "let a = z::F4Options { verification: z::F4Verification { certify: true, "
            "..z::F4Verification::default() }, ..z::F4Options::default() };",
        )
        for text in ("SigF4Options { certify: true, ..d }", 'let s = "F4Options { certify: x }";'):
            self.check(text, text)

    def test_a_struct_imported_by_an_inner_module_is_not_imported_again(self):
        text = (
            "use a::F4Options; mod tests { use super::*; use a::F4Limits; "
            "fn f() { F4Limits::default(); } }"
        )
        self.check(text, text)

    def test_a_borrowed_literal_is_rewritten_and_a_return_type_is_not(self):
        self.check(
            "fn f(&self) -> &'a F4Options { g(&F4Options { certify: true, ..b }) }",
            "fn f(&self) -> &'a F4Options { g(&F4Options { verification: F4Verification { "
            "certify: true, ..b.verification }, ..b }) }",
        )

    def test_each_module_imports_what_it_uses(self):
        self.check(
            "use a::F4Options; mod tests { use a::{F4Error, F4Options}; "
            "fn f() { F4Options { certify: true, ..b } } }",
            "use a::F4Options; mod tests { use a::{F4Error, F4Options, F4Verification}; "
            "fn f() { F4Options { verification: F4Verification { certify: true, "
            "..b.verification }, ..b } } }",
        )


class Mentions(unittest.TestCase):
    def test_paths_and_links(self):
        self.assertEqual(
            migrate.mentions("/// [`F4Options::certify`] [x](F4Options::reduction)"),
            "/// [`F4Verification::certify`](crate::grobner::F4Verification::certify) "
            "[x](crate::grobner::F4Reduction::strategy)",
        )
        for text in ("SigF4Options::certify", "F4Options::default()", "F4Options::certify_all"):
            self.assertEqual(migrate.mentions(text), text)


class Accesses(unittest.TestCase):
    def test_a_missing_field_is_grouped_and_another_type_is_not(self):
        span = {"is_primary": True}
        message = {
            "code": {"code": "E0609"},
            "message": "no field `parallel_forward` on type `&mut F4Options`",
            "spans": [span],
        }
        self.assertEqual(
            list(migrate.edits(message)), [(span, "parallel_forward", "parallel.forward")]
        )
        message["message"] = "no field `certify` on type `SigF4Options`"
        self.assertEqual(list(migrate.edits(message)), [])


if __name__ == "__main__":
    unittest.main()
