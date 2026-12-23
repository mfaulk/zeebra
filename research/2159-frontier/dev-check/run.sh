#!/usr/bin/env bash
# Dev check: does --ranked-cascade take effect? BabyBear 4x12, 16 workers, CPUs 40-55.
# usage: run.sh NAME BINARY [flags...]
set -u
D=/buildcache/cargo-target/zeebra-2159/dev
mkdir -p "$D"
REC=/buildcache/bench-jobs/da08934d1936/inputs/babybear__bilinear-4x12-s1/record/record.json
name=$1; bin=$2; shift 2
taskset -c 40-55 "$bin" --catalog "$REC" --id bilinear-4x12-s1@babybear --workers 16 --task gb --engine adaptive \
  --wall-s 1800 --stages --heartbeat "$D/$name.hb.json" "$@" > "$D/$name.json" 2> "$D/$name.err"
echo "$name rc=$?"
