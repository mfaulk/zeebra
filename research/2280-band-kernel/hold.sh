#!/usr/bin/env bash
# Holds the exclusive benchlock and runs command files dropped into q/, oldest first.
# Ends on q/stop or after IDLE seconds without a command.
Q=/buildcache/cargo-target/zeebra-2280/k-ae220/q
IDLE=${IDLE:-600}
{ date -u +%FT%TZ; taskset -cp $$; } > "$Q/granted" 2>&1
idle=0
while [ ! -e "$Q/stop" ]; do
  f=$(ls "$Q"/*.cmd 2>/dev/null | sort | head -1)
  if [ -n "$f" ]; then
    n=$(basename "$f" .cmd)
    start=$(date +%s)
    bash "$f" > "$Q/done/$n.out" 2>&1
    echo "$? $(( $(date +%s) - start ))" > "$Q/done/$n.rc"
    mv "$f" "$Q/done/"
    idle=0
  else
    sleep 2; idle=$((idle + 2))
    [ "$idle" -ge "$IDLE" ] && break
  fi
done
date -u +%FT%TZ > "$Q/released"
