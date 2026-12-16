#!/usr/bin/env bash
# grobx-driver with `signatures: false` added to the request: grobx's public plain-F4 route.
# comparand_arm runs `<binary> <work-dir>/request.json`; this edits that file, then execs the driver.
set -euo pipefail
driver="${GROBX_DRIVER:-/buildcache/cargo-target/zeebra-2151/comparands/grobx-driver}"
request="$1"
python3 -I - "$request" <<'PY'
import json, sys
path = sys.argv[1]
with open(path) as f:
    request = json.load(f)
request["signatures"] = False
with open(path, "w") as f:
    json.dump(request, f)
PY
exec "$driver" "$@"
