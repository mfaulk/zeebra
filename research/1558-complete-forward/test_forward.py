#!/usr/bin/env python3
"""#1558: the control is checked batch by batch, and the table reads the records alone."""
import importlib.util
import pathlib
import unittest

HERE = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("forward", HERE / "forward.py")
forward = importlib.util.module_from_spec(spec)
spec.loader.exec_module(forward)


def batch(apps, products, rank=5):
    return dict(degree=3, rows=10, columns=12, rank=rank, zero_rows=10 - rank,
                forward=dict(apps=apps, products=products, rows_zero=0),
                backward=dict(apps=1, products=4, rows_zero=0))


class Control(unittest.TestCase):
    def test_identical_work_is_accepted(self):
        default = dict(basis=7, batches=[batch(3, 30), batch(4, 41)])
        self.assertIsNone(forward.control_mismatch(default, dict(default)))

    # One product's difference anywhere is a different pass, and the row is refused.
    def test_any_counted_difference_is_named(self):
        default = dict(basis=7, batches=[batch(3, 30), batch(4, 41)])
        control = dict(basis=7, batches=[batch(3, 30), batch(4, 42)])
        self.assertIn("batch 1", forward.control_mismatch(default, control))

    def test_a_missing_batch_is_named(self):
        default = dict(basis=7, batches=[batch(3, 30), batch(4, 41)])
        control = dict(basis=7, batches=[batch(3, 30)])
        self.assertIn("1 batches", forward.control_mismatch(default, control))

    def test_rank_is_part_of_the_work(self):
        default = dict(basis=7, batches=[batch(3, 30)])
        control = dict(basis=7, batches=[batch(3, 30, rank=6)])
        self.assertIsNotNone(forward.control_mismatch(default, control))


class Arm(unittest.TestCase):
    # A binary that predates a flag ignores it; the record must say it ran the arm.
    def test_a_record_without_the_arm_is_refused(self):
        stale = dict(batch_order="forward")
        self.assertIsNotNone(forward.arm_refusal(["--promote-first"], stale))
        self.assertIsNotNone(forward.arm_refusal(["--complete-forward"], stale))

    def test_a_record_of_the_arm_is_accepted(self):
        record = dict(batch_order="complete forward", promote_first=True)
        self.assertIsNone(forward.arm_refusal(["--promote-first", "--complete-forward"], record))
        record = dict(batch_order="forward (harness control)", promote_first=False)
        self.assertIsNone(forward.arm_refusal(["--head-control"], record))


class Records(unittest.TestCase):
    # Every row has every arm, its control, and a #1352 record to read msolve from.
    def test_every_row_has_every_arm_and_its_base(self):
        for field in forward.FIELDS:
            for name in forward.rows(field):
                for arm in forward.ARMS:
                    self.assertTrue((forward.RECORDS / arm / name).exists(), (arm, name))
                self.assertTrue((forward.BASE / "records" / name).exists(), name)


if __name__ == "__main__":
    unittest.main()
