#!/usr/bin/env bash
# Arguments are the normal probe and the allocator probe. stdout is the record.
set -eu
capture() { python3 "$(dirname "$0")/collect.py" "$@"; }
for row in mq12 k13 mq14; do
    capture "$1" "$row/8/check"
    capture "$2" "$row/8/alloc"
    capture "$1" "$row/8/base" "$row/8/team" "$row/8/team" "$row/8/base"
    capture "$1" "$row/1/base" "$row/1/team"
done
