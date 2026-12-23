#!/usr/bin/env bash
# Dev probe: how far BabyBear 9x9 gets in a bounded wall, 24 workers on CPUs 40-63.
# usage: run9.sh NAME BINARY WALL_S [flags...]
set -u
D=/buildcache/cargo-target/zeebra-2159/dev
REC=/buildcache/bench-jobs/e6af6e268f73/inputs/babybear__bilinear-9x9-s1/record/record.json
name=$1; bin=$2; wall=$3; shift 3
taskset -c 40-63 "$bin" --catalog "$REC" --id bilinear-9x9-s1@babybear --workers 24 --task gb --engine adaptive \
  --wall-s "$wall" --memory-ceiling 120G --stages --heartbeat "$D/$name.hb.json" "$@" > "$D/$name.json" 2> "$D/$name.err"
echo "$name rc=$?"
