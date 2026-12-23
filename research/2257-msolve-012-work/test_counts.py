#!/usr/bin/env python3
"""#2257: a 0.12.0 counting log splits into signature rounds, F4 rounds, the input's echelon
form and the final reduction, and the committed tables come from the committed records."""
import importlib.util
import pathlib
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("counts", HERE / "counts.py")
counts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(counts)

SIGNATURE = (HERE / "fixtures" / "msolve-0.12.0-katsura-9@gf32003.log").read_text()
HANDOVER = (HERE / "fixtures" / "msolve-0.12.0-cyclic-7@gf32003.log").read_text()


class Parse(unittest.TestCase):
    # A run the signature engine finishes has only signature rounds, each with msolve's own count.
    def test_signature_run_is_all_signature_rounds(self):
        arm = counts.parse(SIGNATURE)
        self.assertEqual({r["kind"] for r in arm["rounds"]}, {"signature"})
        self.assertEqual(len(arm["rounds"]), 9)
        self.assertEqual(sum(r["sig_products"] for r in arm["rounds"]), 4979618)
        self.assertEqual(counts.route(arm), "S")
        self.assertIsNone(arm["handover"])

    # The input's echelon form and the final reduction are their own calls, outside the rounds.
    def test_echelon_and_final_are_separate(self):
        arm = counts.parse(SIGNATURE)
        self.assertEqual((arm["input_echelon"]["rows"], arm["input_echelon"]["columns"]), (9, 54))
        self.assertEqual(arm["input_echelon"]["forward_products"], 55)
        self.assertEqual((arm["final"]["rows"], arm["final"]["new"]), (149, 143))
        self.assertEqual(counts.products(arm["final"]), 97171)
        self.assertEqual(counts.run_products(arm), 4979618 + 55)

    # A hand-over is recorded with msolve's reason and the rounds done before it.
    def test_handover_reason_and_position(self):
        arm = counts.parse(HANDOVER)
        self.assertEqual(arm["handover"], dict(reason="early round", after_rounds=10))
        kinds = [r["kind"] for r in arm["rounds"]]
        self.assertEqual(kinds[:10], ["signature"] * 10)
        self.assertEqual(set(kinds[10:]), {"f4"})
        self.assertEqual(counts.route(arm), "S→F4 (early round, after 10)")

    # Dense pivot work is inside the phase totals, never beside them.
    def test_dense_products_are_a_share(self):
        arm = counts.parse(HANDOVER)
        for r in arm["rounds"]:
            self.assertLessEqual(r["dense_products"],
                                 r["forward_products"] + r["newpiv_products"])

    # The signature run's cache prints twice; the record keeps one line per cache.
    def test_row_caches_are_listed_once(self):
        caches = counts.parse(HANDOVER)["row_caches"]
        self.assertEqual([c["tries"] for c in caches], [759, 4683])
        self.assertEqual(caches[1]["hits"], 779)

    # A log with a matrix line removed is refused instead of pairing work with the wrong round.
    def test_mismatched_log_is_refused(self):
        lines = SIGNATURE.split("\n")
        broken = "\n".join(line for line in lines if "new       2 zero" not in line)
        with self.assertRaises(ValueError):
            counts.parse(broken)


if __name__ == "__main__":
    unittest.main()
