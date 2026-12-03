#!/usr/bin/env python3
"""edit.py <tree>: a one-line edit inside the body of the generic `f4_reported` (src/grobner/f4/mod.rs)."""
import re, sys, time
p = sys.argv[1] + "/src/grobner/f4/mod.rs"
n = time.time_ns() % 10**9
s = open(p).read()
if "let _edit_1462" in s:
    s = re.sub(r"let _edit_1462 = \d+u64;", f"let _edit_1462 = {n}u64;", s)
else:
    anchor = ("    F4Statistics,\n) {\n    if let Some((basis, statistics)) = graded_engine(generators, order, options, false) {\n"
              "        return (basis.map(Output::into_polynomials), statistics);")
    assert s.count(anchor) == 1, s.count(anchor)
    s = s.replace(anchor, anchor.replace(") {\n", ") {\n    let _edit_1462 = %du64;\n" % n, 1))
open(p, "w").write(s)
