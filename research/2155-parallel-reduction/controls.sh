#!/usr/bin/env bash
# Interleaved control arms for #2155: one process per call, rounds outermost.
set -u
cd "$(dirname "$0")"
cpus=${CPUS:-32-47}
rounds=${ROUNDS:-3}
out=${OUT:-runs/controls.jsonl}
: > "$out"
problems=${PROBLEMS:-"cyclic-7:32003 cyclic-7:2147483647 mq-planted-14:32003 mq-planted-wide-14:0"}
arms=${ARMS:-"forward/serial forward/auto:16 forward+fit/auto:16 fl/auto:16 fl+fit/auto:16 forward/auto:8 fl+fit/auto:8"}
for round in $(seq 1 "$rounds"); do
  for pm in $problems; do
    problem=${pm%%:*}
    modulus=${pm##*:}
    for arm in $arms; do
      extra=()
      [ "$modulus" != 0 ] && extra=(--modulus="$modulus")
      line=$(timeout 1200 taskset -c "$cpus" ./bin/batch_order_study --problem="$problem" "${extra[@]}" --arm="$arm")
      rc=$?
      echo "{\"round\":$round,\"rc\":$rc,\"record\":${line:-null}}" >> "$out"
    done
  done
done
