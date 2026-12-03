#!/usr/bin/env bash
# `ab.sh` over builds made by `build.sh`, named as `build.sh` named them.
# usage: read.sh OUT.jsonl CPU ROUNDS "ROW..." NAME...     (FLAGS="..." is passed to every arm)
set -eu
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root=${ROOT:-/buildcache/cargo-target/zeebra-1488}
out=$1 cpu=$2 rounds=$3 rows=$4
shift 4
arms=()
for name in "$@"; do
  arms+=("$name $root/t/$name/release/examples/m34_matrix ${FLAGS:-}")
done
"$here/ab.sh" "$out" "$cpu" "$rounds" "${ENGINE:-adaptive}" "$rows" "${arms[@]}"
