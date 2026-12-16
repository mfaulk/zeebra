#!/usr/bin/env bash
# usage: run.sh <id> <digest-mode> <tag>
set -u
W=/buildcache/cargo-target/zeebra-2133/work
BIN=$W/m34_matrix
id=$1; mode=$2; tag=$3
out=$W/$tag.json; err=$W/$tag.err
start=$(date +%s)
timeout -s INT 5400 taskset -c 32-63 "$BIN" --catalog $W/catalog.json --id "$id" --workers 32 --task gb \
  --engine adaptive --wall-s 13920 --live-budget-mb 274878 --matrix-side 100000000 \
  --conversion-mb 274878 --conversion-dimension 40000 --stages --heartbeat $W/$tag.heartbeat \
  --memory-ceiling 274877906944 --digest "$mode" > "$out" 2> "$err" &
pid=$!
sleep 3; /home/mfaulk/projects/zeebra/.claude/worktrees/agent-a6b55d4409193ed86/tools/rss-guard.sh m34_matrix "$id" 209715200 --kill-pid $pid > $W/$tag.guard 2>&1 &
gpid=$!
wait $pid; rc=$?
wait $gpid; grc=$?
echo "rc=$rc guard_rc=$grc wall_s=$(( $(date +%s) - start ))" >> $W/$tag.guard
