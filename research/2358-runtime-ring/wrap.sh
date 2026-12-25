#!/bin/bash
# RUSTC_WRAPPER after research/2167-harness-memory/wrap.sh: time one rustc, chosen by
# WRAP_MATCH (a substring of its argument list), and pass it WRAP_EXTRA.
rustc="$1"; shift
case " $* " in
  *"$WRAP_MATCH"*)
    if [ -n "$WRAP_EXTRA" ]; then set -- "$@" $WRAP_EXTRA; fi
    exec /usr/bin/time -l -o "$WRAP_TIME" "$rustc" "$@" ;;
esac
exec "$rustc" "$@"
