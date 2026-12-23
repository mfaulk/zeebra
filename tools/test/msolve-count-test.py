#!/usr/bin/env python3
"""The msolve counting recipe patches every pinned site and refuses a source it does not recognize."""
import importlib.util
import pathlib
import shutil
import subprocess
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


GROUP = "\n        const len_t len         = piv[LENGTH];\n        const hm_t * const ds   = piv + OFFSET;"
DENSE_31 = ("static cf32_t *reduce_dense_row_by_dense_new_pivots_31_bit(\n        int64_t *dr\n"
            "        )\n{\n        const int64_t mul = (int64_t)dr[i];\n}\n")
# Each file of a 0.12.0 tree with every site the recipe edits, as often as the release has it.
TREE_012 = {
    "gb.c": '#include "la_ff_8.c"\n#include "la_ff_16.c"\n',
    "sort_r.h": "#ifndef SORT_R_H_\n#define SORT_R_H_\n#endif /* SORT_R_H_ */\n",
    "la_ff_8.c": SITE + "\n",
    "la_ff_16.c": SITE + "\n",
    # A second `mul` line outside the 31-bit dense kernel must stay uncounted.
    "la_ff_32.c": "\n        const int64_t mul = (int64_t)dr[i];" + SITE * 8 + "\n" + DENSE_31,
    "la_ff_small_prime.c": SITE + "\n        /* the pivot starts with 1 in column i */"
                           "\n        const len_t os    = (ncr - i) % UNROLL;\n",
    "la_ff_common.c": "\n        const len_t plen = pivs[c][LENGTH];" + GROUP
                      + "\n    const len_t len = piv[LENGTH];\n    const len_t sc  = piv[OFFSET];"
                      + "\n            nz      |= mul[r];\n        }"
                      + "\nstatic void LA_FF(exact_sparse_linear_algebra)(\n        md_t *st\n"
                        "        )\n{\n}"
                      + BLOCK * 5
                      + "\n        dm  = LA_FF(interreduce_dense_matrix)(dm, ncr, fc, 1);" * 5
                      + "\n",
    "sigf4.c": "\n    sg->nsubs = 0;\n    sg->nzero = 0;\n    sg->psubs = sg->nsubs;\n",
    "f4.c": "static void substitute_linear_generators_p(\n        bs_t *bs\n        );"
            "\n        substitute_linear_generators_p(bs, md);"
            "\n            reduce_tails_by_linear_elements_p(bs, md, 0);"
            "\n                reduce_tails_by_linear_elements_p(bs, md,\n    nold);"
            "\n            const len_t nln = (len_t)nr;\n        changed = 1;\n",
    "meta_data.c": "    rc_t *rc = md->rc;\n    if (rc == NULL) {\n        return;\n    }\n",
}


def tree_012(root, **replaced):
    neogb = pathlib.Path(root)
    for name, text in {**TREE_012, **replaced}.items():
        (neogb / name).write_text(text)
    return neogb


class Patch012Tests(unittest.TestCase):
    # #2257: every elimination of 0.12.0 gains its counter, once per site of the release.
    def test_release_shape_is_patched(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_012(root)
            module.patch_012(neogb)
            read = lambda name: (neogb / name).read_text()
            self.assertEqual(read("la_ff_32.c").count("ZB_COUNT(dts[LENGTH]);"), 8)
            self.assertEqual(read("la_ff_32.c").count("ZB_DENSE_N(1, ncr - i);"), 1)
            self.assertEqual(read("la_ff_small_prime.c").count("ZB_DENSE_N(1, ncr - i);"), 2)
            common = read("la_ff_common.c")
            self.assertEqual(common.count("ZB_COUNT(plen);"), 1)
            self.assertEqual(common.count("ZB_COUNT_N(zn_, len);"), 1)
            self.assertEqual(common.count("ZB_DENSE_N(zn_, ncr - c);"), 1)
            self.assertEqual(common.count("zb_snapshot(st->in_final_reduction_step);"), 1)
            self.assertEqual(common.count(module.INTERREDUCE), 10)
            self.assertIn("zb_snapshot(2);", read("sigf4.c"))
            self.assertIn("zb_sig += sg->nsubs;", read("sigf4.c"))
            self.assertIn("ZB_RC tries", read("meta_data.c"))

    # The dense 31-bit count lands inside the dense kernel, not at an earlier line of that text.
    def test_dense_31_bit_count_is_inside_its_kernel(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_012(root)
            module.patch_012(neogb)
            text = (neogb / "la_ff_32.c").read_text()
            self.assertGreater(text.index("ZB_DENSE_N"), text.index("dense_new_pivots_31_bit"))

    # ZB_NO_LINEAR guards the three calls and leaves the declaration alone.
    def test_linear_mechanisms_get_a_switch(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_012(root)
            module.patch_012(neogb)
            text = (neogb / "f4.c").read_text()
            self.assertEqual(text.count('if (getenv("ZB_NO_LINEAR") == NULL) '), 3)
            self.assertIn("static void substitute_linear_generators_p(\n", text)
            self.assertEqual(text.count("zb_lin[0]++;"), 1)
            self.assertEqual(text.count("zb_lin[1]++;"), 1)

    # A 0.12.0 tree whose grouped kernel moved is refused rather than counted without it.
    def test_changed_release_is_refused(self):
        with tempfile.TemporaryDirectory() as root:
            neogb = tree_012(root, **{"la_ff_common.c": TREE_012["la_ff_common.c"].replace(GROUP, "")})
            with self.assertRaises(SystemExit):
                module.patch_012(neogb)

    # A signature round is its own record, and a 0.11.0 log reads the 0.12.0 fields as zero.
    def test_signature_rounds_and_dense_work_are_recovered(self):
        line = ("{head} forward_apps {f} forward_products {fp} newpiv_apps 0 newpiv_products 0"
                " final_apps 0 final_products 0 dense_apps {d} dense_products {dp}"
                " sig_products {s} linear_substitutes 0 linear_tails 0")
        log = "\n".join([
            line.format(head="ZB_ROUND final 2", f=0, fp=0, d=0, dp=0, s=0),
            line.format(head="ZB_ROUND final 0", f=0, fp=0, d=0, dp=0, s=40),
            line.format(head="ZB_COUNT", f=5, fp=50, d=2, dp=20, s=40),
        ])
        rounds = module.rounds(log)
        self.assertEqual([r["signature"] for r in rounds], [True, False])
        self.assertEqual([r["sig_products"] for r in rounds], [40, 0])
        self.assertEqual((rounds[1]["forward_products"], rounds[1]["dense_products"]), (50, 20))
        old = ("ZB_ROUND final 0 forward_apps 0 forward_products 0 newpiv_apps 0 newpiv_products 0"
               " final_apps 0 final_products 0\nZB_COUNT forward_apps 1 forward_products 2"
               " newpiv_apps 0 newpiv_products 0 final_apps 0 final_products 0\n")
        self.assertEqual(module.rounds(old)[0]["dense_products"], 0)

    # The counting macros compile and count when an argument has the name of a caller's local:
    # a macro local named like its argument once made the grouped kernel count nothing.
    @unittest.skipUnless(shutil.which("cc"), "needs a C compiler")
    def test_counters_count_through_any_argument_name(self):
        program = module.COUNTERS + """
int main(void) {
    int zn_ = 3, zp_ = 7, zd_ = 2;
    ZB_COUNT_N(zn_, 10);
    ZB_COUNT(zp_);
    ZB_DENSE_N(zd_, 5);
    return !(zb_cnt[0][0] == 6 && zb_cnt[0][1] == 47 && zb_dense[0] == 2 && zb_dense[1] == 10);
}
"""
        with tempfile.TemporaryDirectory() as root:
            source = pathlib.Path(root) / "counters.c"
            source.write_text(program)
            binary = pathlib.Path(root) / "counters"
            subprocess.run(["cc", "-o", str(binary), str(source)], check=True)
            self.assertEqual(subprocess.run([str(binary)], capture_output=True).returncode, 0)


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
