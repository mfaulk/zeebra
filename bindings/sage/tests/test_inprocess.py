"""The Sage-free half of the in-process transport, against a stand-in `zeebra` package."""

import sys
import types
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sage_zeebra import cli, inprocess  # noqa: E402

SYSTEM = [[(3, (1, 2)), (1, (0, 0))], [(6, (0, 1))]]


def stand_in(answer=None, error=None):
    """A package with `zeebra`'s exception tree, whose tasks record their arguments."""
    package = types.ModuleType("zeebra")
    package.ZeebraError = type("ZeebraError", (Exception,), {})
    for name, parent in (
        ("InputError", "ZeebraError"),
        ("UnsupportedError", "ZeebraError"),
        ("PositiveDimensionalError", "UnsupportedError"),
        ("BudgetExceeded", "ZeebraError"),
        ("InternalError", "ZeebraError"),
    ):
        setattr(package, name, type(name, (getattr(package, parent),), {}))
    package.calls = []

    def task(name):
        def call(*arguments, **budgets):
            package.calls.append((name, arguments, budgets))
            if error is not None:
                raise getattr(package, error)("why")
            return answer

        return call

    for name in inprocess.TASKS.values():
        setattr(package, name, task(name))
    return package


class InProcess(unittest.TestCase):
    def run_with(self, package, task="gb", **options):
        with mock.patch.dict(sys.modules, zeebra=package):
            return inprocess.run(task, 2, 7, SYSTEM, **options)

    def test_the_system_and_the_budgets_reach_the_package(self):
        package = stand_in(answer=[[(1, (0, 0))]])
        self.assertEqual(self.run_with(package, time_limit=5, threads=2), [[(1, (0, 0))]])
        self.assertEqual(
            package.calls,
            [
                (
                    "groebner_basis",
                    (["x1", "x2"], 7, ["3*x1^1*x2^2+1", "6*x2^1"]),
                    {"time_limit": 5, "threads": 2},
                )
            ],
        )

    def test_the_eliminant_is_one_polynomial_in_a_list(self):
        package = stand_in(answer=[(1, (0, 1))])
        self.assertEqual(self.run_with(package, task="eliminant"), [[(1, (0, 1))]])

    def test_each_exception_maps_to_the_subprocess_one(self):
        for theirs, ours in (
            ("InputError", cli.ZeebraBadInput),
            ("UnsupportedError", cli.ZeebraUnsupported),
            ("PositiveDimensionalError", cli.ZeebraUnsupported),
            ("BudgetExceeded", cli.ZeebraBudgetExceeded),
            ("InternalError", cli.ZeebraInternalError),
        ):
            with self.subTest(theirs), self.assertRaises(ours) as caught:
                self.run_with(stand_in(error=theirs))
            self.assertIs(type(caught.exception), ours)
            self.assertIn("why", str(caught.exception))

    def test_a_missing_package_is_named(self):
        for package in (None, types.ModuleType("zeebra")):
            with self.assertRaises(cli.ZeebraNotFound):
                self.run_with(package)

    def test_a_binary_is_refused(self):
        with self.assertRaises(TypeError):
            self.run_with(stand_in(answer=[]), binary="zeebra")


if __name__ == "__main__":
    unittest.main()
