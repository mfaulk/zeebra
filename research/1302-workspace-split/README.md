# #1302: module graph and build times

Inputs of [`docs/research/workspace-split.md`](../../docs/research/workspace-split.md), taken at
`4ab03cca`.

| File | Use |
|---|---|
| `module_graph.py <checkout>` | Lines per module and the references between them, outside tests. Add two module names to list one edge's references |
| `private_names.py <checkout>` | Crate-private names of one layer that appear in another, by text match |
| `build_times.sh <checkout>` | The rebuild times. It appends a comment to three source files and restores them, so run it on a clean checkout with nothing else editing it |
| `build_times.txt` | Its output. The run kept its target directory beside the script; the committed script uses a temporary one |

`module_graph.py` reads `use` trees and `crate::`/`super::` paths by regular expression and follows
re-exports. It is not a Rust parser: it can miss a reference made through a macro or a glob import.
