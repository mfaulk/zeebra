import importlib.util
import json
from pathlib import Path

import pytest


HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parent / "benchmarks" / "compare_galois.py"


def _module():
    spec = importlib.util.spec_from_file_location("compare_galois", SCRIPT)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_report_fixture_keeps_unsupported_case_out_of_timings():
    rows = json.loads((HERE / "bench_report_cases.json").read_text())
    report = _module().render_report(rows)
    assert "| construction | zeebra | measured | field-array | 10, 11 |" in report
    assert "| transform | zeebra | unsupported | — | — |" in report


def test_result_validation_runs_before_timing():
    with pytest.raises(AssertionError, match="independent integer oracle"):
        _module()._measure(lambda: [2], lambda _: False, 2)
