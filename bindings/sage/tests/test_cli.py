"""The Sage-free half: formats, parsing and exit statuses. Runs on any Python 3.9+."""

import os
import stat
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from sage_zeebra import cli  # noqa: E402

HEADER = "#Reduced Groebner basis data\n#---\n#field characteristic: 7\n#---\n"


class Formats(unittest.TestCase):
    def test_input_names_variables_by_position(self):
        text = cli.format_input(2, 7, [[(3, (1, 2)), (1, (0, 0))], [(6, (0, 1))]])
        self.assertEqual(text, "x1,x2\n7\n3*x1^1*x2^2+1,\n6*x2^1\n")

    def test_polynomials_round_trip(self):
        output = HEADER + "[1*x1^1*x2^1+2*x2^1,\n1*x2^3+6]:\n"
        self.assertEqual(
            cli.parse_polynomials(output, 2),
            [[(1, (1, 1)), (2, (0, 1))], [(1, (0, 3)), (6, (0, 0))]],
        )
        self.assertEqual(cli.parse_polynomials(HEADER + "[1]:\n", 2), [[(1, (0, 0))]])

    def test_points(self):
        self.assertEqual(cli.parse_points(HEADER + "[[1, 2],\n[3, 4]]:\n", 2), [(1, 2), (3, 4)])
        self.assertEqual(cli.parse_points(HEADER + "[[5]]:\n", 1), [(5,)])
        self.assertEqual(cli.parse_points(HEADER + "[]:\n", 2), [])

    def test_unrecognized_output_is_an_error(self):
        for text in ("", "[1]:\n", HEADER + "[1*x1^1", HEADER + "[1*x3^1]:\n", HEADER + "[y]:\n"):
            with self.subTest(text), self.assertRaises(cli.ZeebraInternalError):
                cli.parse_polynomials(text, 2)


class Statuses(unittest.TestCase):
    def run_script(self, body):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory, "zeebra")
            script.write_text(f"#!/bin/sh\ncat > /dev/null\n{body}\n")
            script.chmod(script.stat().st_mode | stat.S_IXUSR)
            return cli.run("gb", 1, 7, [[(1, (1,))]], binary=os.fspath(script))

    def test_each_status_is_its_own_exception(self):
        for status, expected in (
            (1, cli.ZeebraBadInput),
            (2, cli.ZeebraUnsupported),
            (3, cli.ZeebraBudgetExceeded),
            (4, cli.ZeebraInternalError),
        ):
            with self.subTest(status), self.assertRaises(expected) as caught:
                self.run_script(f"echo why >&2; exit {status}")
            self.assertIs(type(caught.exception), expected)
            self.assertIn("why", str(caught.exception))

    def test_a_signal_is_an_internal_error(self):
        with self.assertRaises(cli.ZeebraInternalError):
            self.run_script("kill -9 $$")

    def test_a_missing_binary_is_named(self):
        with self.assertRaises(cli.ZeebraNotFound):
            cli.find_binary("/no/such/zeebra")


if __name__ == "__main__":
    unittest.main()
