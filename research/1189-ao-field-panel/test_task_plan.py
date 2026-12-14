"""Exercise the runner's own expansion and validation without launching any jobs."""
import argparse
import json
import runpy
import tempfile
import unittest
from pathlib import Path

from unittest.mock import patch

import catalog
import task_plan as tasks

BENCH = runpy.run_path(str(tasks.HERE.parents[1] / 'tools' / 'bench-job'))


class PlanTest(unittest.TestCase):
    def test_catalog_drift_preserves_pins_and_output(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(catalog, 'HERE', Path(tmp)):
            pins = Path(tmp) / 'catalog-digests.json'
            pins.write_text('{}')
            (Path(tmp) / 'panel.json').write_text('{"families":[]}')
            out = Path(tmp) / 'catalog.json'
            out.write_text('previous catalog')
            with self.assertRaisesRegex(SystemExit, 'frozen'):
                catalog.build(argparse.Namespace(out=out))
            self.assertEqual(pins.read_text(), '{}')
            self.assertEqual(out.read_text(), 'previous catalog')

    def test_requests_and_prices(self):
        record = dict(id='tiny@m31', variables=['x', 'y'], field=dict(characteristic='2147483647'),
                      equations=[[dict(coefficient=['1'], exponents=[1, 0])]])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            binary = root / 'fixture'
            binary.write_text('zeebra-build-profile: profile=release; opt-level=3; lto=thin; codegen-units=16')
            binary.chmod(0o700)
            for task in ('gb', 'lex', 'point'):
                with self.subTest(task=task):
                    m = tasks.plan(task, [record], root, binary, binary, 'test', 3)
                    BENCH['validate'](m)
                    attempts = BENCH['expand'](m)
                    self.assertEqual(len(attempts), 6 if task == 'point' else 18)
                    self.assertEqual(BENCH['attempt_seconds'](m), 360)
                    files = m['instances'][0]['inputs']
                    self.assertEqual(len(files), 1 if task == 'point' else 5)
                    self.assertEqual(m['arms'][0]['argv'][-2:], ['--task', task])
                    for arm in m['arms'][1:]:
                        name = arm['name']
                        req = json.loads(Path(files[name]['path']).read_text())
                        self.assertEqual(req['generators'], ['x'])
                        self.assertEqual(req['order'], 'grevlex' if task == 'gb' else 'lex')
                        self.assertEqual(req.get('exact_reduction', False), 'exact' in name)
                        self.assertEqual([req['workers']], arm['workers'])
                        self.assertEqual({a['workers'] for a in attempts if a['arm'] == name},
                                         {req['workers']})


if __name__ == '__main__':
    unittest.main()
