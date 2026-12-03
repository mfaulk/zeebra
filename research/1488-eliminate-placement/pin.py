"""Scratch patch for `src/grobner/sigf4/engine.rs` at `02487dce`: start `subtract_shared` and
`subtract_field` on a 64-byte line, then move them PIN bytes further (0, 16, 32 or 48) with 8-byte
no-ops, so one source gives each of the four positions a 16-byte-aligned function can land on.

Run in the tree, PIN in the environment. Not in `src/`.
"""
import os
from pathlib import Path

pin = int(os.environ["PIN"])
assert pin in (0, 16, 32, 48)
nops = "".join(', ".byte 0x0f, 0x1f, 0x84, 0x00, 0x00, 0x00, 0x00, 0x00"' for _ in range(pin // 8))
helper = f'''
#[inline(always)]
fn pin_placement() {{
    #[cfg(target_arch = "x86_64")]
    // SAFETY: padding and no-ops only.
    unsafe {{
        core::arch::asm!(".p2align 6"{nops}, options(nomem, nostack, preserves_flags));
    }}
}}
'''
path = Path("src/grobner/sigf4/engine.rs")
source = path.read_text()
for old in (
    "    debug_assert_eq!(columns.len(), values.len(), \"a coefficient per column\");\n    prefetch_ahead(columns);\n",
    ") {\n    let row = &row[1..];\n    let mut subtract = |cc: u32, v: &F| {\n",
):
    assert source.count(old) == 1, old
    head, tail = old.split("\n", 1)
    source = source.replace(old, f"{head}\n    pin_placement();\n{tail}")
anchor = "/// How many cells [`Workspace::reduce_scanning`] tests at once"
assert source.count(anchor) == 1
path.write_text(source.replace(anchor, helper.lstrip("\n") + "\n" + anchor))
