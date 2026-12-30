#!/usr/bin/env python3
"""Fail when a Python script a research set runs imports a module the repository no longer has (#2621).

    tools/check-research-imports.py [--root DIR] [--script FILE]

The research sets of `tools/ci-research.sh` run nightly, so a pull request that deletes a module
one of their scripts imports merges green and the set fails that night. This reads the same
scripts without running them: every `python3 <path>.py` and `unittest discover` the set script
names, then every repository file those reach, by a module-level `import` or by naming a `.py`
path. A module-level import must resolve to a file on the script's own directory, `tools/`,
`tools/external/` or a directory the script puts on `sys.path`, or to the standard library or an
installed package.

An import inside a function is deferred by its author and is not read, and neither is one under
`try`. Paths are evaluated from `__file__`, `pathlib` and `os.path` expressions only; a
`sys.path` entry computed another way is not seen, and the import it serves is then a finding.

Exit 0: every import resolves. 1: findings, one line each on stderr. 2: the check could not run
(no set script, or it names no Python script), which is not a pass.
"""
import argparse
import ast
import glob
import importlib.util
import os
import re
import shlex
import sys
from pathlib import Path

DEFAULT_PATH = ('tools', 'tools/external')


class CannotRun(Exception):
    pass


def entries(script, root):
    """The Python files the set script runs: `python3 X.py` and `python3 -m unittest discover`."""
    try:
        text = script.read_text()
    except OSError as error:
        raise CannotRun(f'{script}: {error}') from None
    found = []
    for line in text.splitlines():
        try:
            words = shlex.split(line, comments=True)
        except ValueError:
            continue
        for i, word in enumerate(words):
            if word != 'python3':
                continue
            rest = words[i + 1:]
            while rest and rest[0] in ('-B', '-u', '-I'):
                rest = rest[1:]
            if rest[:3] == ['-m', 'unittest', 'discover']:
                start = rest[rest.index('-s') + 1] if '-s' in rest else '.'
                pattern = rest[rest.index('-p') + 1] if '-p' in rest else 'test*.py'
                found += [Path(p) for p in sorted(glob.glob(str(root / start / pattern)))]
            elif rest and rest[0].endswith('.py'):
                found.append(root / rest[0])
    if not found:
        raise CannotRun(f'{script}: names no Python script')
    return list(dict.fromkeys(found))


class Paths(ast.NodeVisitor):
    """Evaluate the path expressions of one file: its `sys.path` entries and the `.py` files it names."""

    def __init__(self, path, tree):
        self.file = path
        self.names = {}
        self.search = []
        self.named = []
        for node in tree.body:
            if isinstance(node, ast.Assign) and len(node.targets) == 1 \
                    and isinstance(node.targets[0], ast.Name):
                value = self.value(node.value)
                if value is not None:
                    self.names[node.targets[0].id] = value
        self.visit(tree)

    def value(self, node):
        """The path a node evaluates to, or None when it is not a path this reads."""
        if isinstance(node, ast.Constant) and isinstance(node.value, str):
            return Path(node.value)
        if isinstance(node, ast.Name):
            return Path(self.file) if node.id == '__file__' else self.names.get(node.id)
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            left, right = self.value(node.left), self.value(node.right)
            return left / right if left is not None and right is not None else None
        if isinstance(node, ast.Attribute) and node.attr == 'parent':
            base = self.value(node.value)
            return base.parent if base is not None else None
        if isinstance(node, ast.Subscript) and isinstance(node.value, ast.Attribute) \
                and node.value.attr == 'parents' and isinstance(node.slice, ast.Constant) \
                and isinstance(node.slice.value, int):
            base = self.value(node.value.value)
            return base.parents[node.slice.value] if base is not None else None
        if isinstance(node, ast.Call):
            name = node.func.attr if isinstance(node.func, ast.Attribute) else getattr(node.func, 'id', '')
            args = [self.value(arg) for arg in node.args]
            if name in ('resolve', 'absolute') and isinstance(node.func, ast.Attribute):
                return self.value(node.func.value)
            if None in args or not args:
                return None
            if name in ('Path', 'str', 'abspath', 'realpath', 'fspath'):
                return args[0].joinpath(*args[1:])
            if name == 'dirname':
                return args[0].parent
            if name == 'join':
                return args[0].joinpath(*args[1:])
        return None

    def visit_Call(self, node):
        func = node.func
        if isinstance(func, ast.Attribute) and func.attr in ('insert', 'append') \
                and isinstance(func.value, ast.Attribute) and func.value.attr == 'path' \
                and node.args:
            entry = self.value(node.args[-1])
            if entry is not None:
                self.search.append(entry)
        self.note(node)
        self.generic_visit(node)

    def visit_BinOp(self, node):
        self.note(node)
        self.generic_visit(node)

    def note(self, node):
        value = self.value(node)
        if value is not None and value.suffix == '.py' and value.is_absolute():
            self.named.append(value)


def module_imports(tree):
    """`(line, module)` for each absolute import at module level, outside `try`."""
    found = []
    stack = list(tree.body)
    while stack:
        node = stack.pop()
        if isinstance(node, ast.Import):
            found += [(node.lineno, alias.name) for alias in node.names]
        elif isinstance(node, ast.ImportFrom) and node.level == 0 and node.module:
            found.append((node.lineno, node.module))
        elif isinstance(node, (ast.If, ast.With)):
            stack += node.body + getattr(node, 'orelse', [])
    return sorted(found)


def locate(module, directories):
    """The repository file a top-level module name resolves to on these directories, or None."""
    top = module.split('.')[0]
    for directory in directories:
        for candidate in (directory / f'{top}.py', directory / top / '__init__.py'):
            if candidate.is_file():
                return candidate
        if (directory / top).is_dir():  # a namespace package
            return directory / top
    return None


def installed(module):
    top = module.split('.')[0]
    if top in sys.stdlib_module_names:
        return True
    try:
        return importlib.util.find_spec(top) is not None
    except (ImportError, ValueError):
        return False


def check(root, script):
    """Findings over every file the set script reaches, as `path:line: message` strings."""
    root = root.resolve()
    queue = entries(script, root)
    seen, findings = set(), []
    while queue:
        path = queue.pop()
        key = os.path.normpath(path)
        if key in seen:
            continue
        seen.add(key)
        path = Path(key)
        shown = os.path.relpath(key, root)
        if not path.is_file():
            findings.append(f'{shown}: {script.name} runs it and it does not exist')
            continue
        try:
            tree = ast.parse(path.read_text(), filename=str(path))
        except (SyntaxError, UnicodeDecodeError) as error:
            findings.append(f'{shown}: does not parse: {error}')
            continue
        paths = Paths(path, tree)
        directories = [path.parent, *paths.search, *(root / d for d in DEFAULT_PATH)]
        for line, module in module_imports(tree):
            target = locate(module, directories)
            if target is not None:
                if target.suffix == '.py':
                    queue.append(target)
            elif not installed(module):
                findings.append(f'{shown}:{line}: imports {module}, which is not in the repository '
                                'on the paths the script searches, nor installed')
        queue += [p for p in paths.named if p.is_file() and root in p.resolve().parents]
    return sorted(findings), len(seen)


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parent.parent)
    parser.add_argument('--script', type=Path, help='the set script (default: tools/ci-research.sh)')
    args = parser.parse_args()
    try:
        findings, files = check(args.root, args.script or args.root / 'tools/ci-research.sh')
    except CannotRun as error:
        print(f'check-research-imports: {error}', file=sys.stderr)
        return 2
    for finding in findings:
        print(f'check-research-imports: {finding}', file=sys.stderr)
    if findings:
        return 1
    print(f'check-research-imports: {files} files, every module-level import resolves')
    return 0


if __name__ == '__main__':
    sys.exit(main())
