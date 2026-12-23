#!/usr/bin/env python3
"""The msolve counting recipe tells its two pinned trees apart, patches every pinned site of the
one it is given, and refuses a source it does not recognize without writing to it."""
import importlib.util
import pathlib
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "msolve_count", pathlib.Path(__file__).resolve().parents[1] / "external/msolve-count.py"
)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

# One line per pattern: the anchors the recipe looks for, not msolve's code around them.
SITE = "\n        dts   = pivs[i];"
ENTRY = "static void exact_sparse_reduced_echelon_form_ff_{w}(\n        mat_t *mat,\n        md_t *st\n        )\n{{\n}}\n"
BLOCK = "\n        /* interreduce new pivots */"
GUARD = "#ifndef SORT_R_H_\n#define SORT_R_H_\n#endif /* SORT_R_H_ */\n"
GROUPED = "\n        const hm_t * const piv  = pivs[i];"


def source(width, sites, entries=1, blocks=5):
    return SITE * sites + ENTRY.format(w=width) * entries + BLOCK * blocks + "\n"


def tree(root, sites16=2, sites32=9):
    """The shape of 0.11.0."""
    neogb = pathlib.Path(root)
    (neogb / "gb.c").write_text('#include "la_ff_16.c"\n#include "la_ff_32.c"\n')
    (neogb / "la_ff_16.c").write_text(source(16, sites16))
    (neogb / "la_ff_32.c").write_text(source(32, sites32))
    (neogb / "sort_r.h").write_text(GUARD)
    return neogb


def tree_0_12(root, grouped=1, sig_single=7):
    """The shape of 0.12.0: a template of the linear algebra, and the signature engine."""
    neogb = pathlib.Path(root)
    (neogb / "gb.c").write_text('#include "la_ff_8.c"\n#include "la_ff_16.c"\n')
    (neogb / "sort_r.h").write_text(GUARD)
    (neogb / "la_ff_8.c").write_text(SITE + "\n")
    (neogb / "la_ff_16.c").write_text(SITE + "\n")
    (neogb / "la_ff_32.c").write_text(
        SITE * 8 + "\n        const int64_t mul = (int64_t)dr[i];\n#if defined HAVE_AVX512_F\n"
        # the same line elsewhere is not the dense kernel
        "\n        const int64_t mul = (int64_t)dr[i];\n        other();\n")
    (neogb / "la_ff_64.c").write_text(
        "\n        const hm_t * const dts  = pivs[i];" + GROUPED * 2
        + "\n        ff64_submul_dense(dr+i, pivs[i], ncr-i, m, &f);"
        "\n        const cf64_t * const piv = dm[cl] - cl;\n")
    (neogb / "la_ff_small_prime.c").write_text(
        SITE + "\n        LA_SMALL(dense_submul)(ti+1, pivs[i]+1, n, m, q);"
        "\n        const len_t os    = (ncr - i) % UNROLL;\n")
    (neogb / "la_ff_common.c").write_text(
        GROUPED * grouped + "\n        const len_t plen = pivs[c][LENGTH];"
        "\n        const LA_CF_T * const piv = dm[c] - c;\n"
        "static void LA_FF(exact_sparse_linear_algebra)(\n        mat_t *mat,\n        md_t *st\n"
        "        )\n{\n}\n"
        "static LA_CF_T **LA_FF(interreduce_dense_matrix)(\n        LA_CF_T **dm\n        )\n{\n}\n"
        + BLOCK * 5 + "\n")
    single = ["*nsubs += pc[k][LENGTH];", "*nsubs += pl;", "*nsubs += pl;", "subs += pl;",
              "subs += pl;", "sg->nsubs += pl;", "sg->nsubs += pl;"][:sig_single]
    band = ["*nsubs += (uint64_t)pl * nz;", "*nsubs += (uint64_t)pc[k][LENGTH] * nz;",
            "*nsubs += (uint64_t)pl * nz;", "subs += (uint64_t)pl * nz;"]
    other = ["return pl;", "return (uint64_t)pl * nz;", "return pl;",
             "return (uint64_t)pl * nz;", "done += subs;", "sg->psubs = sg->nsubs;"]
    (neogb / "sigf4.c").write_text("".join(f"\n    {line}" for line in single + band + other) + "\n")
    return neogb


def snapshot(neogb):
    return {path.name: path.read_text() for path in sorted(neogb.iterdir())}


class PatchTests(unittest.TestCase):
    # Every reducer-row site gains a counter, and each phase marker lands once per pinned site.
    def test_pinned_shape_is_patched(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            self.assertEqual(module.patch(neogb), "0.11.0")
            gb = (neogb / "gb.c").read_text()
            # The counter block goes in verbatim, C escapes included, ahead of the kernels.
            self.assertIn(module.COUNTERS + '#include "la_ff_16.c"', gb)
            self.assertNotIn("zb_sig", gb)
            for name, sites in (("la_ff_16.c", 2), ("la_ff_32.c", 9)):
                text = (neogb / name).read_text()
                self.assertEqual(text.count("ZB_COUNT(dts[LENGTH]);"), sites)
                self.assertEqual(text.count("zb_phase = 1;"), 5)
                self.assertEqual(text.count("in_final_reduction_step == 1 ? 2 : 0"), 1)

    # #1352: every echelon call snapshots the running totals, so rounds are differences of lines.
    def test_each_echelon_call_snapshots_the_totals(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root)
            module.patch(neogb)
            self.assertIn("static void zb_snapshot(", (neogb / "gb.c").read_text())
            for name in ("la_ff_16.c", "la_ff_32.c"):
                text = (neogb / name).read_text()
                self.assertEqual(text.count("zb_snapshot(st->in_final_reduction_step);"), 1)
                # The snapshot precedes the phase reset, so it reports the previous call's totals.
                self.assertLess(
                    text.index("zb_snapshot(st->in_final_reduction_step);"),
                    text.index("zb_phase = st->in_final_reduction_step"),
                )

    # #1352: every sort is the stable merge sort, so the counts do not depend on the libc's qsort.
    def test_sorts_are_made_stable_inside_the_include_guard(self):
        for build in (tree, tree_0_12):
            with tempfile.TemporaryDirectory() as root:
                neogb = build(root)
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

    # A source whose kernel sites moved is refused rather than counted partially.
    def test_changed_source_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree(root, sites32=8)
            with self.assertRaises(SystemExit):
                module.patch(neogb)


class TreeTests(unittest.TestCase):
    # #2291: the template tree is recognized by its own match counts, and every kernel shape in
    # it gains the counter that matches 0.11.0's definition.
    def test_the_0_12_tree_is_recognized_and_patched(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_0_12(root)
            self.assertEqual(module.patch(neogb), "0.12.0")
            gb = (neogb / "gb.c").read_text()
            self.assertIn(module.COUNTERS + module.COUNTERS_0_12 + '#include "la_ff_8.c"', gb)
            read = lambda name: (neogb / name).read_text()
            for name, sites in (("la_ff_8.c", 1), ("la_ff_16.c", 1), ("la_ff_32.c", 8),
                                ("la_ff_64.c", 1), ("la_ff_small_prime.c", 1)):
                self.assertEqual(read(name).count("ZB_COUNT(dts[LENGTH]);"), sites, name)
            # A template site is one edit, whatever number of widths it is compiled for.
            common = read("la_ff_common.c")
            self.assertEqual(common.count("ZB_COUNT_LANES(d, LA_NR, piv[LENGTH]);"), 1)
            self.assertEqual(common.count("ZB_COUNT(plen);"), 1)
            self.assertEqual(common.count("ZB_COUNT_BLOCK(piv + c, ncr - c, mul, nr);"), 1)
            self.assertEqual(common.count("zb_snapshot(st->in_final_reduction_step);"), 1)
            self.assertEqual(read("la_ff_64.c").count("ZB_COUNT_LANES("), 2)
            self.assertEqual(read("la_ff_64.c").count("ZB_COUNT_BLOCK(piv + cl, ncr - cl,"), 1)
            dense = sum(read(name).count("ZB_COUNT_DENSE(pivs[i], ncr - i);")
                        for name in ("la_ff_32.c", "la_ff_64.c", "la_ff_small_prime.c"))
            self.assertEqual(dense, 4)

    # The final call's interreduction stays in the final phase; 0.11.0 has none to keep.
    def test_interreduction_in_0_12_does_not_leave_the_final_phase(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_0_12(root)
            module.patch(neogb)
            common = (neogb / "la_ff_common.c").read_text()
            self.assertEqual(common.count("if (zb_phase != 2) zb_phase = 1;"), 6)
            self.assertNotIn("\n        zb_phase = 1;", common)

    # A dense reducer is counted before the kernel call that applies it, not after a `return`.
    def test_counters_precede_the_statements_that_leave(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_0_12(root)
            module.patch(neogb)
            sig = (neogb / "sigf4.c").read_text()
            self.assertEqual(sig.count("ZB_SIG(1, pl);\n    return pl;"), 2)
            self.assertEqual(sig.count("ZB_SIG(nz, (uint64_t)pl * nz);\n    return (uint64_t)pl"), 2)
            self.assertIn("zb_sig_round(sg->nsubs);\n    sg->psubs = sg->nsubs;", sig)
            wide = (neogb / "la_ff_64.c").read_text()
            self.assertLess(wide.index("ZB_COUNT_DENSE("), wide.index("ff64_submul_dense("))

    # The signature engine's counters sit on each of msolve's own accounting statements once: a
    # band adds one application per row, a single row one, and a sum of sums is not counted again.
    def test_signature_accounting_is_counted_once(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_0_12(root)
            module.patch(neogb)
            sig = (neogb / "sigf4.c").read_text()
            self.assertEqual(sig.count("ZB_SIG("), 7 + 4 + 2 + 2)
            self.assertEqual(sig.count("ZB_SIG(nz, "), 4 + 2)
            self.assertIn("*nsubs += (uint64_t)pc[k][LENGTH] * nz;\n"
                          "    ZB_SIG(nz, (uint64_t)pc[k][LENGTH] * nz);", sig)
            self.assertIn("subs += pl;\n    ZB_SIG(1, pl);", sig)
            self.assertIn("done += subs;\n    sg->psubs", sig.replace("zb_sig_round(sg->nsubs);\n    ", ""))

    # Neither tree passes for the other, and a refusal leaves every file as it was.
    def test_an_unknown_tree_is_refused_and_left_untouched(self):
        for build, change in ((tree_0_12, dict(grouped=2)), (tree_0_12, dict(sig_single=6)),
                              (tree, dict(sites16=1))):
            with tempfile.TemporaryDirectory() as root:
                neogb = build(root, **change)
                before = snapshot(neogb)
                with self.assertRaises(SystemExit) as refused:
                    module.patch(neogb)
                self.assertEqual(refused.exception.code, 1)
                self.assertEqual(snapshot(neogb), before)

    def test_a_directory_that_is_no_tree_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            with self.assertRaises(SystemExit) as refused:
                module.identify(pathlib.Path(root))
            self.assertEqual(refused.exception.code, 1)

    # The tables themselves: a pattern pinned at zero matches would accept any tree.
    def test_every_pinned_count_is_positive_and_named_once(self):
        for version, edits in module.TREES.items():
            self.assertTrue(all(edit.expected > 0 for edit in edits), version)
            names = [(edit.file, edit.name) for edit in edits]
            self.assertEqual(len(names), len(set(names)), version)


class RoundTests(unittest.TestCase):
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

    # A 0.12.0 default run: signature rounds between the echelon calls do not disturb `rounds`,
    # and `sig_rounds` reads them as differences of their own totals.
    def test_signature_rounds_are_read_beside_the_echelon_calls(self):
        zero = " forward_apps 0 forward_products 0 newpiv_apps 0 newpiv_products 0"
        log = "\n".join([
            "input in echelon form  10 x 46  20.65%ZB_ROUND final 0" + zero
            + " final_apps 0 final_products 0",
            "  2  1  15  5 x 23  34.78%  1 new  0 zero",
            "ZB_SIGROUND sig_apps 4 sig_products 19 sig_native 19",
            "ZB_SIGROUND sig_apps 509 sig_products 6446 sig_native 6446",
            "ZB_ROUND final 1 forward_apps 14 forward_products 123 newpiv_apps 2"
            " newpiv_products 30 final_apps 0 final_products 0",
            "ZB_SIG sig_apps 509 sig_products 6446 sig_native 6446",
            "ZB_COUNT forward_apps 14 forward_products 123 newpiv_apps 2 newpiv_products 30"
            " final_apps 7 final_products 50",
        ])
        rounds = module.rounds(log)
        self.assertEqual([r["forward_apps"] for r in rounds], [14, 0])
        self.assertEqual(rounds[1]["final_products"], 50)
        self.assertEqual(module.sig_rounds(log), [
            dict(sig_apps=4, sig_products=19, sig_native=19),
            dict(sig_apps=505, sig_products=6427, sig_native=6427),
        ])

    # A conventional 0.12.0 run has no signature round; a 0.11.0 log has no signature line at all.
    def test_signature_rounds_of_other_runs(self):
        count = ("ZB_COUNT forward_apps 1 forward_products 2 newpiv_apps 0 newpiv_products 0"
                 " final_apps 0 final_products 0\n")
        self.assertEqual(
            module.sig_rounds("ZB_SIG sig_apps 0 sig_products 0 sig_native 0\n" + count), [])
        with self.assertRaises(ValueError):
            module.sig_rounds(count)

    # A run that died has no exit line, and its partial totals are not read as a result.
    def test_an_unfinished_run_is_not_read(self):
        with self.assertRaises(ValueError):
            module.rounds("ZB_ROUND final 0 forward_apps 0 forward_products 0 newpiv_apps 0"
                          " newpiv_products 0 final_apps 0 final_products 0\n")


if __name__ == "__main__":
    unittest.main()
