# #1574: the narrow shape set's build time and runtime

The data behind [`docs/research/narrow-shape-set.md`](../../docs/research/narrow-shape-set.md).

**Measured at:** `e3819a81`, 2026-12-03, on the development laptop (Apple M4 Pro, 14 cores, 48 GiB,
macOS, rustc 1.95.0). Three other agents built beside every row; each row of `builds.tsv` carries
the 1-minute load before and after it.

| File | What it is |
|---|---|
| `build-pairs.sh` | One cold `cargo build --release --example m34_matrix` per argument (`full` or `narrow`), each into an emptied private target directory, timed with `/usr/bin/time -l` |
| `builds.tsv` | Every timed build, in the order taken: label, wall s, user s, sys s, peak RSS bytes, load before, load after, binary bytes, commit |
| `ab.py` | The runtime check: the two binaries interleaved, order rotating by round, unpinned, ratio paired per round |
| `runtime.json` | Every attempt of that check |

```sh
bash research/1574-narrow-shapes/build-pairs.sh "$PWD" builds.tsv full narrow narrow full full narrow
python3 research/1574-narrow-shapes/ab.py --rounds 15 --out runtime.json \
  --arm full=<full>/release/examples/m34_matrix --arm narrow=<narrow>/release/examples/m34_matrix \
  --cell "chandrasekhar-h-12@p31::$PWD/research/m34-public-corpus/catalog.json::gen-chandrasekhar-h-12@p31::--engine sig --wall-s 120" \
  --cell "chandrasekhar-h-12@p64::$PWD/research/m34-public-corpus/catalog.json::gen-chandrasekhar-h-12@p64::--engine sig --wall-s 120"
```
