#!/bin/bash
# RUSTC_WRAPPER: time the rustc that builds zeebra's lib test harness; pass everything else through.
rustc="$1"; shift
case " $* " in
  *" --crate-name zeebra "*" --test "*)
    if [ -n "$HARNESS_EXTRA" ]; then set -- "$@" $HARNESS_EXTRA; fi
    if [ -n "$HARNESS_STDOUT" ]; then exec /usr/bin/time -l -o "$HARNESS_TIME" "$rustc" "$@" > "$HARNESS_STDOUT"; fi
    exec /usr/bin/time -l -o "$HARNESS_TIME" "$rustc" "$@" ;;
esac
exec "$rustc" "$@"
