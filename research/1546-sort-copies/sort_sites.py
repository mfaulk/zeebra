#!/usr/bin/env python3
"""sort_sites.py <binary>: the standard-library sort copies of a Rust binary, by call site.

Reads `nm -n` (a symbol's size is the gap to the next one, which Mach-O needs) and `c++filt`, which
must know Rust's v0 mangling. The site is the function enclosing the comparator closure, or the
element type when the comparator is the type's own `Ord`. Copies are distinct sort instantiations,
counted by the driver or quicksort symbol that each has; bytes cover every `core::slice::sort`
function of the site.
"""
import collections
import re
import subprocess
import sys


def demangled(binary):
    rows = [l.split() for l in subprocess.run(["nm", "-n", binary], capture_output=True, text=True, check=True).stdout.splitlines()]
    rows = [(int(r[0], 16), r[2]) for r in rows if len(r) == 3 and r[1] in "tT"]
    names = subprocess.run(["c++filt"], input="\n".join(r[1] for r in rows), capture_output=True, text=True, check=True).stdout.split("\n")
    for i, (addr, _) in enumerate(rows[:-1]):
        yield rows[i + 1][0] - addr, re.sub(r"\[[0-9a-f]{8,}\]", "", names[i])


def split_args(s):
    """Top-level comma-separated parts of the `<...>` group that starts s."""
    depth, part, out = 0, "", []
    for i, ch in enumerate(s):
        if ch in "<([{":
            depth += 1
            if depth == 1:
                continue
        elif ch in ")]}" or (ch == ">" and s[i - 1] != "-"):
            depth -= 1
            if depth == 0:
                out.append(part)
                return out
        if ch == "," and depth == 1:
            out.append(part)
            part = ""
        else:
            part += ch
    return out


def erase(s):
    """Field types and constants replaced by F and N."""
    s = re.sub(r"zeebra::fields::[\w:]+(<[^<>]*(<[^<>]*>)?[^<>]*>)?", "F", s)
    s = re.sub(r"\b(zeebra|core|alloc)::([\w]+::)*", "", s)
    return re.sub(r"<\d+(, F)?", lambda m: "<N" + (m.group(1) or ""), s)


def site(comparator):
    closures = re.findall(r"((?:\w+::)+(?:<[^{}]*?>::)?\w+)(?=(?:::)?<[^{}]*>::\{closure|::\{closure)", comparator)
    closures = [c for c in closures if c.startswith("zeebra") or c.startswith("<zeebra") or "m34" in c]
    m = re.search(r"sort\w*<(.*)", comparator)
    body = m.group(1) if m else comparator
    body = erase(body)
    depth, out = 0, ""
    for i, ch in enumerate(body):
        if ch == "<":
            depth += 1
        elif ch == ">" and body[i - 1] != "-":
            depth -= 1
        elif depth <= 0:
            out += ch
    return (out.strip(":, ") or body)[:110], bool(closures)


def main():
    kinds_of, bytes_of = collections.defaultdict(collections.Counter), collections.Counter()
    total = sort_bytes = sort_copies = 0
    for size, name in demangled(sys.argv[1]):
        total += size
        m = re.match(r"<?core::slice::sort::([\w:]+?)(?:::)?(<.*)", name)
        if not m:
            continue
        sort_bytes += size
        sort_copies += 1
        args = split_args(m.group(2))
        element = erase(args[0].strip())
        where = site(args[1].strip())[0] if len(args) > 1 else "(no comparator)"
        kinds_of[(element, where)][m.group(1)] += 1
        bytes_of[(element, where)] += size
    print(f"text {total / 1e6:.1f} MB; core::slice::sort {sort_bytes / 1e6:.1f} MB in {sort_copies} functions")
    print("   MB  copies  element  |  site")
    for (element, where), size in bytes_of.most_common():
        print(f"{size / 1e6:6.2f} {max(kinds_of[(element, where)].values()):6d}  {element[:70]}  |  {where}")


main()
