#!/usr/bin/env python3
import importlib.util
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent

def module():
    spec = importlib.util.spec_from_file_location('instrument', HERE / 'instrument.py')
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


class InstrumentTests(unittest.TestCase):
    # Missing or moved anchors must refuse instrumentation rather than patching another kernel.
    def test_mismatched_pin_is_refused(self):
        instrument = module()
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory)
            (source / 'src').mkdir()
            (source / 'src/lib.rs').write_text('changed source')
            with self.assertRaisesRegex(ValueError, 'pinned'):
                instrument.instrument(source)

    # Duplicate source anchors are refused rather than instrumenting two unintended kernels.
    def test_duplicate_anchor_is_refused(self):
        with self.assertRaisesRegex(ValueError, 'anchor changed'):
            module().replace('kernel kernel', 'kernel', 'counter kernel')

    # #1549: the driver at grobx 0.202.1 is contract 2, which the instrumented pin cannot build, so
    # retargeting it is refused, names the commit holding the contract 1 driver, and changes nothing.
    def test_the_contract_2_driver_is_refused_by_name(self):
        sys.path.insert(0, str(HERE))
        import provision
        with tempfile.TemporaryDirectory() as directory:
            driver = Path(directory) / 'driver'
            shutil.copytree(HERE.parent, driver, ignore=shutil.ignore_patterns('research', 'target'))
            before = (driver / 'Cargo.toml').read_text()
            with self.assertRaisesRegex(ValueError, 'contract 1 driver.*02487dce'):
                provision.retarget(driver)
            self.assertEqual((driver / 'Cargo.toml').read_text(), before)

    # A contract 1 driver at a newer pin is retargeted to the instrumented source, its REVISION and its lock.
    def test_a_contract_1_driver_at_a_newer_pin_is_retargeted(self):
        sys.path.insert(0, str(HERE))
        import provision
        newer = '8005a2a1670a7264617a6f49eeb2618d7fa21701'
        dependency = '{ git = "https://github.com/code1-de/grobx", rev = "' + newer + '" }'
        with tempfile.TemporaryDirectory() as directory:
            driver = Path(directory) / 'driver'
            (driver / 'src').mkdir(parents=True)
            (driver / 'Cargo.toml').write_text(f'grobx = {dependency}\ngrobx-checker = {dependency}\n')
            (driver / 'src/main.rs').write_text(
                f'const REVISION: &str = "{newer}";\njson!({{"contract":1,"revision":REVISION}})\n')
            provision.retarget(driver)
            cargo = (driver / 'Cargo.toml').read_text()
            self.assertIn('grobx = { path = "../source" }', cargo)
            self.assertIn('grobx-checker = { path = "../source/checker" }', cargo)
            self.assertNotIn('code1-de', cargo)
            self.assertIn(f'const REVISION: &str = "{provision.PIN}";', (driver / 'src/main.rs').read_text())
            self.assertEqual((driver / 'Cargo.lock').read_bytes(),
                             (HERE / f'grobx-{provision.PIN[:8]}.Cargo.lock').read_bytes())
            with self.assertRaisesRegex(ValueError, 'REVISION'):
                provision.retarget(driver)


if __name__ == '__main__':
    unittest.main()
