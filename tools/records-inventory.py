#!/usr/bin/env python3
"""Who reads what under `research/`, and how many bytes a move to a records repository would take (#1301).

    tools/records-inventory.py table [--trace LOG]...   per-directory Markdown table
    tools/records-inventory.py summary [--trace LOG]... totals only
    tools/records-inventory.py files [--trace LOG]...   every tracked file: disposition, bytes, path
    tools/records-inventory.py preview MIRROR COMMIT [--directory NAME] [--trace LOG]...  offline v1 check
    tools/records-inventory.py readers                  every reference: directory, class, file:line
    tools/records-inventory.py trace LOG -- CMD...      run CMD, append what its Python opens to LOG

Sizes are blob sizes at HEAD (`git ls-tree -l`). Readers come from two sources, because either alone
misses some: a scan of HEAD text for `research/<dir>`, including paths split over string pieces
(`"research" / "x"`), and a trace of the files Python processes actually open. Rust and shell readers
are found by the scan only. `docs/research/records-repository.md` says what each column means.

Exit status: 0 done; 2 read or preview failure; `trace` passes on CMD's.
"""

import argparse
import collections
import contextlib
import hashlib
import os
import re
import subprocess
import sys
import tempfile

# Raw measurement output by extension; everything else is a script, a document or a summary.
RAW = {".gz", ".jsonl", ".log", ".stdout", ".stderr", ".time", ".usage", ".line"}
# A .json, .csv, .tsv or .txt this large is output, unless its name says summary: CI regenerates
# those and runs `git diff --exit-code` on them, which passes on anything untracked.
LARGE = 256 * 1024
LARGE_KINDS = {".json", ".csv", ".tsv", ".txt"}
# A raw file CI opens stays as a fixture while its directory's opened raw files total at most this.
FIXTURE_LIMIT = 4 * 1024 * 1024

TEXT = (".rs", ".py", ".sh", ".toml", ".yml", ".yaml", ".md", ".jl", ".sing", ".json", ".c", ".h")
# Directory names are captured after `research`, across `/`, quotes, commas and spaces.
REFERENCE = re.compile(r"""(?<![\w.-])research(?:/|["']\s*[/,]\s*f?["'])([\w.-]+)""")
# A whole file path, as Rust names one for `include_str!` or a runtime read.
NAMED = re.compile(r"research/[\w.@+/-]+\.\w+")
COMMENT = {".rs": ("//",), ".py": ("#",), ".sh": ("#",), ".yml": ("#",), ".toml": ("#",), ".jl": ("#",)}

HOOK = r'''
import os, sys, threading
def _install(log, root):
    # Opening the log re-enters this hook. Other threads can still be reading records.
    state = threading.local()
    def note(kind, path):
        path = os.path.realpath(os.path.join(os.getcwd(), os.fsdecode(path)))
        if path.startswith(root + os.sep + "research" + os.sep):
            line = "%s\t%s\n" % (kind, os.path.relpath(path, root))
            fd = os.open(log, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
            try:
                os.write(fd, line.encode())
            finally:
                os.close(fd)
    def hook(event, args):
        if event not in ("open", "os.listdir", "os.scandir", "subprocess.Popen"):
            return
        if getattr(state, "busy", False):
            return
        state.busy = True
        try:
            if event == "open" and isinstance(args[0], (str, bytes)):
                # os.open passes no mode, so the flags decide.
                flags = args[2] if isinstance(args[2], int) else os.O_RDONLY
                access = flags & (os.O_WRONLY | os.O_RDWR)
                # An update can consume existing bytes unless it truncates on open.
                if access == os.O_RDONLY or (access == os.O_RDWR and not flags & os.O_TRUNC):
                    note("read", args[0])
                if access in (os.O_WRONLY, os.O_RDWR):
                    note("write", args[0])
            elif event in ("os.listdir", "os.scandir") and isinstance(args[0], (str, bytes)):
                note("list", args[0])
            elif event == "subprocess.Popen" and not isinstance(args[1], (str, bytes)):
                for arg in args[1]:
                    if "research/" in os.fsdecode(arg):
                        note("argv", arg)
        except (OSError, ValueError, TypeError):
            pass
        finally:
            state.busy = False
    sys.addaudithook(hook)
_install(os.environ["ZB_TRACE_LOG"], os.environ["ZB_TRACE_ROOT"])
'''


def repo_root():
    return os.path.realpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))


def tracked(root):
    """(path, blob id, bytes) of every blob at HEAD."""
    result = subprocess.run(["git", "-C", root, "ls-tree", "-r", "-l", "-z", "HEAD"], capture_output=True)
    if result.returncode:
        raise SystemExit("READ FAILED: " + result.stderr.decode().strip())
    for entry in result.stdout.decode().split("\0"):
        if entry:
            meta, path = entry.split("\t", 1)
            _, kind, blob, size = meta.split()
            if kind == "blob":
                yield path, blob, int(size)


def is_raw(path, size):
    extension = os.path.splitext(path)[1]
    summary = os.path.basename(path).startswith("summary")
    return extension in RAW or (extension in LARGE_KINDS and size > LARGE and not summary)


def reader_class(path):
    """The column a reference from `path` goes in."""
    if path.startswith((".github/", ".githooks/")) or path == "tools/ci-research.sh":
        return "CI"
    if path.endswith(".md"):
        return "docs"
    if path.startswith(("src/", "tests/", "examples/", "benches/", "bindings/")) or path == "build.rs":
        return "Rust"
    return "scripts"


def references(path, text):
    """(directory, line number, is comment) for each `research/<dir>` in `text`."""
    markers = COMMENT.get(os.path.splitext(path)[1], ())
    for number, line in enumerate(text.splitlines(), 1):
        comment = line.lstrip().startswith(markers) if markers else False
        for match in REFERENCE.finditer(line):
            before = line[: match.start()]
            if before.endswith(("docs/", 'docs" / "', "grobner/", "grobx-driver/")):
                continue
            yield match.group(1), number, comment


def read_traces(paths):
    """{path: set of kinds} over the trace logs."""
    opened = collections.defaultdict(set)
    for path in paths:
        with open(path, encoding="utf-8") as log:
            for line in log:
                kind, _, name = line.rstrip("\n").partition("\t")
                opened[name].add(kind)
    return opened


def dispositions(files, opened, named):
    """{path: stay|fixture|move} for the research files in `files`.

    Not raw: stay. Raw and named by Rust or Julia code: a fixture, since the build needs it. Raw and
    opened by the trace: a fixture if the directory's opened raw files are small enough together,
    else move, and its CI step with it. Any other raw file: move.
    """
    weight = collections.Counter()
    for path, _, size in files:
        if is_raw(path, size) and "read" in opened.get(path, ()):
            weight[path.split("/")[1]] += size
    result = {}
    for path, _, size in files:
        if not is_raw(path, size):
            result[path] = "stay"
        elif path in named:
            result[path] = "fixture"
        elif "read" in opened.get(path, ()) and weight[path.split("/")[1]] <= FIXTURE_LIMIT:
            result[path] = "fixture"
        else:
            result[path] = "move"
    return result


def megabytes(size):
    return f"{size / 1e6:.2f}"


def inventory(root, traces):
    everything = list(tracked(root))
    files = [f for f in everything if f[0].startswith("research/") and f[0].count("/") > 1]
    if not files:
        raise SystemExit("READ FAILED: no tracked files under research/")
    opened = read_traces(traces)
    names = {path.split("/")[1] for path, _, _ in files}
    readers = collections.defaultdict(lambda: collections.defaultdict(list))
    named = set()
    # Use the blob IDs from the same ls-tree as the records, even in sparse checkouts.
    with blob_reader(["git", "-C", root]) as batch:
        scan_readers(batch, everything, names, readers, named)
    return everything, files, opened, readers, named


def scan_readers(batch, everything, names, readers, named):
    for path, blob, size in everything:
        if not path.endswith(TEXT) and os.path.splitext(path)[1]:
            continue
        # Records quote paths in their provenance fields; that is not a reader.
        if path.startswith("research/") and not path.endswith((".py", ".sh", ".md", ".rs")):
            continue
        if path.endswith(".json") and size > LARGE:
            continue
        try:
            text = b"".join(blob_chunks(batch, blob, size)).decode()
        except UnicodeDecodeError:
            continue
        if reader_class(path) == "Rust":
            code = [line for line in text.splitlines() if not line.lstrip().startswith(("//", "#"))]
            named.update(NAMED.findall("\n".join(code)))
        for name, number, comment in references(path, text):
            own = path.startswith(f"research/{name}/")
            if name in names and not own:
                kind = "comment" if comment else reader_class(path)
                readers[name][kind].append(f"{path}:{number}")


def cell(entries):
    """The first reference and how many more there are."""
    if not entries:
        return ""
    first = min(entries, key=lambda e: (e.startswith("research/"), e))
    more = len(entries) - 1
    return f"`{first}`" + (f" +{more}" if more else "")


def print_table(files, opened, readers, fate):
    groups = collections.defaultdict(list)
    for entry in files:
        groups[entry[0].split("/")[1]].append(entry)
    print("| Directory | Files | MB | Raw | Disposition (MB moved) | CI opens | Rust | CI | Scripts | Docs |")
    print("|---|--:|--:|---|---|--:|---|---|---|--:|")
    for name, entries in sorted(groups.items(), key=lambda kv: (-sum(e[2] for e in kv[1]), kv[0])):
        raw = [e for e in entries if is_raw(e[0], e[2])]
        kinds = collections.Counter(os.path.splitext(e[0])[1].lstrip(".") for e in raw)
        fates = collections.Counter(fate[e[0]] for e in entries)
        moved = sum(e[2] for e in entries if fate[e[0]] == "move")
        label = "+".join(k for k in ("move", "fixture", "stay") if fates[k])
        read = sum(1 for e in raw if "read" in opened.get(e[0], ()))
        by = readers[name]
        print(
            f"| {name} | {len(entries)} | {megabytes(sum(e[2] for e in entries))} "
            f"| {' '.join(f'{n} {k}' for k, n in kinds.most_common())} "
            f"| {label}{f' ({megabytes(moved)})' if moved else ''} | {read or ''} "
            f"| {cell(by['Rust'])} | {cell(by['CI'])} | {cell(by['scripts'])} | {len(by['docs']) or ''} |"
        )


def print_summary(everything, files, fate):
    total = sum(size for _, _, size in everything)
    print("| | Files | MB |\n|---|--:|--:|")
    print(f"| Tree at HEAD | {len(everything)} | {megabytes(total)} |")
    print(f"| `research/` | {len(files)} | {megabytes(sum(f[2] for f in files))} |")
    for kind in ("move", "fixture", "stay"):
        chosen = [f for f in files if fate[f[0]] == kind]
        print(f"| {kind} | {len(chosen)} | {megabytes(sum(f[2] for f in chosen))} |")
    moved = [f for f in files if fate[f[0]] == "move"]
    print(f"| move, distinct blobs | {len({f[1] for f in moved})} | {megabytes(sum({f[1]: f[2] for f in moved}.values()))} |")
    print(f"| Tree after the move | {len(everything) - len(moved)} | {megabytes(total - sum(f[2] for f in moved))} |")


def trace(root, log, command):
    with tempfile.TemporaryDirectory() as directory:
        with open(os.path.join(directory, "sitecustomize.py"), "w", encoding="utf-8") as handle:
            handle.write(HOOK)
        env = dict(os.environ, ZB_TRACE_LOG=os.path.abspath(log), ZB_TRACE_ROOT=root)
        env["PYTHONPATH"] = os.pathsep.join(filter(None, [directory, env.get("PYTHONPATH")]))
        return subprocess.run(command, env=env).returncode


@contextlib.contextmanager
def blob_reader(git):
    with subprocess.Popen(git + ["cat-file", "--batch"], stdin=subprocess.PIPE,
                          stdout=subprocess.PIPE) as batch:
        yield batch
        batch.stdin.close()
        if batch.wait():
            raise ValueError("git cat-file failed")


def blob_chunks(batch, blob, size):
    """Read stored bytes in bounded chunks. Git adds a newline after each payload."""
    batch.stdin.write(f"{blob}\n".encode())
    batch.stdin.flush()
    if batch.stdout.readline() != f"{blob} blob {size}\n".encode():
        raise ValueError(f"missing or unexpected blob {blob}")
    while size:
        chunk = batch.stdout.read(min(size, 1024 * 1024))
        if not chunk:
            raise ValueError(f"truncated blob {blob}")
        yield chunk
        size -= len(chunk)
    if batch.stdout.read(1) != b"\n":
        raise ValueError(f"bad blob terminator for {blob}")


def hash_blob(batch, blob, size):
    digest = hashlib.sha256()
    for chunk in blob_chunks(batch, blob, size):
        digest.update(chunk)
    return digest.hexdigest()


def preview(files, fate, mirror, commit, directory):
    """Compare candidate paths with a local mirror before emitting any manifest."""
    if not re.fullmatch("[0-9a-f]{40}", commit):
        raise ValueError("expected a full lowercase commit ID")
    git = ["git", "-C", mirror]
    if subprocess.check_output(git + ["cat-file", "-t", commit]) != b"commit\n":
        raise ValueError(f"{commit} is not a commit")
    tree = subprocess.check_output(git + ["ls-tree", "-rz", commit, "--", "research/"])
    regular = {}
    for entry in tree.decode().split("\0"):
        if entry:
            meta, path = entry.split("\t", 1)
            mode, kind, blob = meta.split()
            if mode in ("100644", "100755") and kind == "blob":
                regular[path] = blob

    groups = collections.defaultdict(list)
    for path, blob, size in files:
        _, name, relative = path.split("/", 2)
        if fate[path] != "move" or (directory is not None and directory != name):
            continue
        if any(c.isspace() or not c.isprintable() for c in path):
            raise ValueError(f"path cannot be represented in v1: {path!r}")
        if regular.get(path) != blob:
            raise ValueError(f"missing, nonregular or changed record at {commit}: {path}")
        groups[name].append((relative, blob, size))
    if not groups:
        raise ValueError("no matching move candidates")

    header = f"# zeebra-records v1\n# commit {commit}\n"
    digests = {}
    manifests = {}
    with blob_reader(git) as batch:
        for name, rows in sorted(groups.items()):
            lines = [header]
            for relative, blob, size in sorted(rows):
                if blob not in digests:
                    digests[blob] = hash_blob(batch, blob, size)
                lines.append(f"{digests[blob]}\t{size}\t{relative}\n")
            manifests[name] = "".join(lines).encode()
    if directory is not None:
        sys.stdout.buffer.write(manifests[directory])
    else:
        print(f"{len(groups)} manifests, {sum(map(len, groups.values()))} records, "
              f"{len(digests)} distinct blobs, {sum(map(len, manifests.values()))} manifest bytes")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("table", "summary", "files", "readers"):
        commands.add_parser(name).add_argument("--trace", action="append", default=[])
    check = commands.add_parser("preview")
    check.add_argument("mirror", help="local Git repository with mirrored research/ paths")
    check.add_argument("commit", help="full records commit ID")
    check.add_argument("--directory", help="emit just this directory's manifest instead of totals")
    check.add_argument("--trace", action="append", default=[])
    tracer = commands.add_parser("trace")
    tracer.add_argument("log")
    tracer.add_argument("argv", nargs=argparse.REMAINDER)
    options = parser.parse_args()
    root = repo_root()
    if options.command == "trace":
        argv = options.argv[1:] if options.argv[:1] == ["--"] else options.argv
        if not argv:
            parser.error("trace needs a command")
        return trace(root, options.log, argv)
    try:
        os.environ["GIT_ALLOW_PROTOCOL"] = ""
        os.environ["GIT_NO_LAZY_FETCH"] = "1"
        os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
        everything, files, opened, readers, named = inventory(root, options.trace)
    except (ValueError, OSError) as error:
        parser.error(f"READ FAILED: {error}")
    fate = dispositions(files, opened, named)
    if options.command == "preview":
        try:
            preview(files, fate, options.mirror, options.commit, options.directory)
        except (ValueError, OSError, subprocess.CalledProcessError) as error:
            parser.error(str(error))
    elif options.command == "table":
        print_table(files, opened, readers, fate)
    elif options.command == "summary":
        print_summary(everything, files, fate)
    elif options.command == "readers":
        for name in sorted(readers):
            for kind, entries in sorted(readers[name].items()):
                for entry in entries:
                    print(f"{name}\t{kind}\t{entry}")
    else:
        for path, _, size in files:
            print(f"{fate[path]}\t{size}\t{path}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except SystemExit as stop:
        if isinstance(stop.code, str):
            print(stop.code, file=sys.stderr)
            sys.exit(2)
        raise
