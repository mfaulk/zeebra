#!/usr/bin/env python3
"""Tests for tools/ci-harness-part.py over a synthetic tree, and over this one without editing it."""
import importlib.util
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
SCRIPT = ROOT / 'tools' / 'ci-harness-part.py'
OFF = '#[cfg(any())]'

TREE = {
    'lib.rs': '#[cfg(test)]\npub(crate) mod test_support;\n',
    'fields/gf.rs': '#[cfg(test)]\n// A comment.\n#[path = "x.rs"]\nmod tests;\n',
    'grobner/external/mod.rs': '#[cfg(all(test, feature = "external-runners"))]\nmod coprime_tests;\n',
    'grobner/resultant.rs': '#[cfg(test)]\nuse a::b;\n\n#[cfg(test)]\nmod tests {\n}\n',
    'grobner/fglm/mod.rs': '#[cfg(test)]\nmod reference_bases;\n#[cfg(test)]\nmod tests;\n',
    'grobner/mod.rs': '#[cfg(test)]\nmod weighted_reference_bases;\n',
    'grobner/weighted_reference_bases.rs': '#[cfg(test)]\nmod tests {\n}\n',
    'poly/gcd.rs': '#[cfg(test)]\npub(crate) mod tests {\n}\n',
    'grobner/sigf4/mod.rs': '#[cfg(test)]\nmod equality_corpus;\n#[cfg(test)]\nmod cascade_tests;\n',
}
OWNER = {'fields/gf.rs': 'base', 'grobner/external/mod.rs': 'base', 'grobner/resultant.rs': 'solve',
         # The declaration goes with the file it names, or each part would turn one of them off.
         'grobner/mod.rs': 'solve', 'grobner/weighted_reference_bases.rs': 'solve',
         'grobner/fglm/mod.rs': 'poly', 'poly/gcd.rs': 'poly', 'grobner/sigf4/mod.rs': 'f4'}


def parts():
    return subprocess.check_output([sys.executable, SCRIPT, '--parts'], text=True).split()


class CiHarnessPartTest(unittest.TestCase):
    def split(self, part, tree=TREE, actions='true'):
        with tempfile.TemporaryDirectory() as scratch:
            for name, text in tree.items():
                path = Path(scratch, 'src', name)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text)
            run = subprocess.run([sys.executable, SCRIPT, part], cwd=scratch, text=True,
                                 env=dict(os.environ, GITHUB_ACTIONS=actions), capture_output=True)
            return run, {name: Path(scratch, 'src', name).read_text() for name in tree}

    def test_each_module_is_kept_by_its_own_part_alone(self):
        for part in parts():
            run, after = self.split(part)
            self.assertEqual(run.returncode, 0, run.stderr)
            for name, owner in OWNER.items():
                self.assertEqual(after[name] == TREE[name], part == owner, (part, name))

    def test_a_module_and_those_inside_its_file_are_in_one_part_in_this_tree(self):
        spec = importlib.util.spec_from_file_location('ci_harness_part', SCRIPT)
        tool = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(tool)
        src, files = ROOT / 'src', 0
        for path in src.rglob('*.rs'):
            for match in tool.MODULE.finditer(path.read_text(encoding='utf-8')):
                part, child = tool.owner(match, path, src), tool.child_file(match, path)
                if child is None:
                    self.assertEqual(part, tool.part_of(path.relative_to(src).as_posix()))
                    continue
                files += 1
                self.assertTrue(child.is_file(), child)
                inside = [child, *child.parent.joinpath(child.stem).rglob('*.rs')]
                if child.name == 'mod.rs':
                    inside = child.parent.rglob('*.rs')
                for file in inside:
                    self.assertEqual(tool.part_of(file.relative_to(src).as_posix()), part, file)
        self.assertGreater(files, 10)

    def test_helpers_and_imports_stay_in_every_part(self):
        _, after = self.split('base')
        self.assertEqual(after['lib.rs'], TREE['lib.rs'])
        self.assertEqual(after['grobner/fglm/mod.rs'],
                         f'#[cfg(test)]\nmod reference_bases;\n{OFF}\nmod tests;\n')
        self.assertEqual(after['grobner/resultant.rs'],
                         f'#[cfg(test)]\nuse a::b;\n\n{OFF}\nmod tests {{\n}}\n')

    def test_an_edit_keeps_every_line_number(self):
        _, after = self.split('f4')
        for name, text in TREE.items():
            self.assertEqual(after[name].count('\n'), text.count('\n'), name)

    def test_refuses_off_a_runner_and_edits_nothing(self):
        run, after = self.split('base', actions='')
        self.assertEqual((run.returncode, after), (2, TREE))

    def test_an_unknown_part_or_a_tree_without_modules_is_status_two(self):
        self.assertEqual(self.split('f5')[0].returncode, 2)
        self.assertEqual(self.split('base', tree={'lib.rs': ''})[0].returncode, 2)

    def test_the_workflow_builds_every_part_in_both_profiles(self):
        workflow = (ROOT / '.github/workflows/rust.yml').read_text()
        matrices = re.findall(r'^ +part: \[(.*)\]$', workflow, re.M)
        self.assertEqual([m.split(', ') for m in matrices], [parts()] * 2)


if __name__ == '__main__':
    unittest.main()
