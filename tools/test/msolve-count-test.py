#!/usr/bin/env python3
"""The msolve counting recipe patches every pinned site and refuses a source it does not recognize."""
import importlib.util
import pathlib
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "msolve_count", pathlib.Path(__file__).resolve().parents[1] / "external/msolve-count.py"
)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

SITE = "\n        dts   = pivs[i];"
ENTRY = "static void exact_sparse_reduced_echelon_form_ff_{w}(\n        mat_t *mat,\n        md_t *st\n        )\n{{\n}}\n"
BLOCK = "\n        /* interreduce new pivots */"


def source(width, sites, entries=1, blocks=5):
    return SITE * sites + ENTRY.format(w=width) * entries + BLOCK * blocks + "\n"


def tree(root, sites16=2, sites32=9):
    neogb = pathlib.Path(root)
    (neogb / "gb.c").write_text('#include "la_ff_16.c"\n#include "la_ff_32.c"\n')
    (neogb / "la_ff_16.c").write_text(source(16, sites16))
    (neogb / "la_ff_32.c").write_text(source(32, sites32))
    (neogb / "sort_r.h").write_text("#ifndef SORT_R_H_\n#define SORT_R_H_\n#endif /* SORT_R_H_ */\n")
    return neogb


class PatchTests(unittest.TestCase):
    # Every reducer-row site gains a counter, and each phase marker lands once per pinned site.
    def test_pinned_shape_is_patched(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            module.patch(neogb)
            self.assertIn("uint64_t zb_cnt[3][2];", (neogb / "gb.c").read_text())
            for name, (sites, _, blocks) in module.EXPECTED.items():
                text = (neogb / name).read_text()
                self.assertEqual(text.count("ZB_COUNT(dts[LENGTH]);"), sites)
                self.assertEqual(text.count("zb_phase = 1;"), blocks)
                self.assertEqual(text.count("in_final_reduction_step == 1 ? 2 : 0"), 1)

    # #1352: every echelon call snapshots the running totals, so rounds are differences of lines.
    def test_each_echelon_call_snapshots_the_totals(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            module.patch(neogb)
            self.assertIn("static void zb_snapshot(", (neogb / "gb.c").read_text())
            for name in module.EXPECTED:
                text = (neogb / name).read_text()
                self.assertEqual(text.count("zb_snapshot(st->in_final_reduction_step);"), 1)
                # The snapshot precedes the phase reset, so it reports the previous call's totals.
                self.assertLess(
                    text.index("zb_snapshot(st->in_final_reduction_step);"),
                    text.index("zb_phase = st->in_final_reduction_step"),
                )

    # #1352: every sort is the stable merge sort, so the counts do not depend on the libc's qsort.
    def test_sorts_are_made_stable_inside_the_include_guard(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            module.patch(neogb)
            text = (neogb / "sort_r.h").read_text()
            self.assertIn("#define sort_r(b, n, w, c, a) zb_msort_r(", text)
            self.assertIn("#define qsort(b, n, w, c)", text)
            self.assertLess(text.index("zb_msort_r"), text.index("#endif /* SORT_R_H_ */"))

    # A source whose sort header moved is refused rather than counted on the platform's order.
    def test_missing_sort_guard_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            (neogb / "sort_r.h").write_text("/* no guard */\n")
            with self.assertRaises(SystemExit):
                module.patch(neogb)

    # Rounds are found mid-line: msolve's verbose round line has no newline before the snapshot.
    def test_snapshots_are_found_mid_line(self):
        log = (
            "  2   5   6   14 x 40   18.04%ZB_ROUND final 0 forward_apps 0 forward_products 0"
            " newpiv_apps 0 newpiv_products 0 final_apps 0 final_products 0\n"
            "ZB_COUNT forward_apps 1 forward_products 2 newpiv_apps 0 newpiv_products 0"
            " final_apps 0 final_products 0\n"
        )
        self.assertEqual(module.rounds(log)[0]["forward_products"], 2)

    # The rounds are recovered from the snapshot lines and the exit line, phase by phase.
    def test_rounds_are_differences_of_snapshots(self):
        log = "\n".join([
            "ZB_ROUND final 0 forward_apps 0 forward_products 0 newpiv_apps 0 newpiv_products 0"
            " final_apps 0 final_products 0",
            "ZB_ROUND final 0 forward_apps 3 forward_products 30 newpiv_apps 1 newpiv_products 5"
            " final_apps 0 final_products 0",
            "ZB_ROUND final 1 forward_apps 10 forward_products 70 newpiv_apps 1 newpiv_products 5"
            " final_apps 0 final_products 0",
            "ZB_COUNT forward_apps 10 forward_products 70 newpiv_apps 1 newpiv_products 5"
            " final_apps 2 final_products 9",
        ])
        rounds = module.rounds(log)
        self.assertEqual([r["final"] for r in rounds], [False, False, True])
        self.assertEqual([r["forward_products"] for r in rounds], [30, 40, 0])
        self.assertEqual([r["newpiv_apps"] for r in rounds], [1, 0, 0])
        self.assertEqual(rounds[2]["final_products"], 9)

    # A source whose kernel sites moved is refused rather than counted partially.
    def test_changed_source_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root, sites32=8)
            with self.assertRaises(SystemExit):
                module.patch(neogb)


if __name__ == "__main__":
    unittest.main()
